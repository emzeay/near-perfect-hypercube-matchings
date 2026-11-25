import X1362.ClockHax2
import X1362.ClockOpen

/-!
# Opening closed components: one option per component (Haxell)

`clock-opening.md` l. 99–135. Haxell's theorem picks one option for every
closed component of `P ∪ S`, no two in conflict. Cutting the chosen `S`-edges
and attaching their ends to the chosen reserve ends gives the opening data
`OpenData`; the resulting `J = (S \ C) ∪ Att` is a matching, and every
reserve row receives at most one attachment.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {Rr : Type} [Fintype Rr] [DecidableEq Rr] {L : ℕ}
  [NeZero L] {W : Finset V} {P S : SimpleGraph V} {ω : V → Fin L × Bool} {rowR : V → Rr}
  {nb : V → Finset V} {g dm dn Rsz : ℕ}

open Classical in
/-- **Opening every closed component.** -/
theorem open_haxell (hHax : HaxellIT) (h : OpenHyp W P S ω rowR nb g dm dn Rsz)
    (hnum : 2 * (4 * (Rsz * (dm * dn)) + 8 * (dm * dn) + 1) ≤ L * (g * (g - 3))) :
    ∃ C Att : SimpleGraph V, OpenData W P S C Att ∧ IsMatchingGraph ((S \ C) ⊔ Att) ∧
      (∀ x y, Att.Adj x y → ((∃ b, C.Adj x b) ∧ y ∈ nb x) ∨ ((∃ b, C.Adj y b) ∧ x ∈ nb y)) ∧
      (∀ r r', rowR r = rowR r' → (∃ y, Att.Adj r y) → (∃ y, Att.Adj r' y) → (¬ ∃ y, S.Adj r y) →
        (¬ ∃ y, S.Adj r' y) → r = r') := by
  set G := P ⊔ S
  set O := opts P S ω rowR nb
  have hmk : ∀ u v, G.connectedComponentMk u = G.connectedComponentMk v ↔ G.Reachable u v :=
    fun u v => ConnectedComponent.eq
  let K := {c : G.ConnectedComponent // ∀ u, G.connectedComponentMk u = c → ∃ y, S.Adj u y}
  have hcl_of : ∀ a, ClosedV P S a → ∀ u, G.connectedComponentMk u = G.connectedComponentMk a →
      ∃ y, S.Adj u y := fun a ha u hu => ha u ((hmk u a).mp hu).symm
  have hO : ∀ t ∈ O, ClosedV P S t.1 ∧ exitF P ω t.1 = true ∧ S.Adj t.1 t.2.1 ∧ t.2.2.1 ∈ nb t.1 ∧
      t.2.2.2 ∈ nb t.2.1 ∧ rowR t.2.2.1 ≠ rowR t.2.2.2 ∧ ¬ G.Reachable t.2.2.1 t.2.2.2 :=
    fun t ht => (mem_filter.mp ht).2
  let e := Fintype.equivFin K
  let VH := {t // t ∈ O}
  let comp : VH → K := fun t => ⟨G.connectedComponentMk t.1.1, hcl_of _ (hO _ t.2).1⟩
  let part : VH → Fin (Fintype.card K) := fun t => e (comp t)
  let share : V × V × V × V → V × V × V × V → Prop := fun t t' =>
    rowR t.2.2.1 = rowR t'.2.2.1 ∨ rowR t.2.2.1 = rowR t'.2.2.2 ∨ rowR t.2.2.2 = rowR t'.2.2.1 ∨
    rowR t.2.2.2 = rowR t'.2.2.2 ∨ G.Reachable t.2.2.1 t'.2.2.1 ∨ G.Reachable t.2.2.1 t'.2.2.2 ∨
    G.Reachable t.2.2.2 t'.2.2.1 ∨ G.Reachable t.2.2.2 t'.2.2.2
  have hshare_symm : ∀ t t', share t t' → share t' t := by
    intro t t' hs
    rcases hs with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr (Or.inl h1.symm))
    · exact Or.inr (Or.inl h1.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl h1.symm)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1.symm))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1.symm))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1.symm)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1.symm))))))
  let Gc : SimpleGraph VH :=
    { Adj := fun u v => part u ≠ part v ∧ share u.1 v.1
      symm := ⟨fun u v huv => ⟨huv.1.symm, hshare_symm _ _ huv.2⟩⟩
      loopless := ⟨fun u huu => huu.1 rfl⟩ }
  set Δ := 4 * (Rsz * (dm * dn)) + 8 * (dm * dn) + 1
  -- degree bound
  have hdeg : ∀ u, Gc.degree u ≤ Δ := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    obtain ⟨-, -, -, h1, h2, -, -⟩ := hO _ u.2
    have hW1 := (h.nbW _ _ h1).1
    have hW2 := (h.nbW _ _ h2).1
    set Row := fun ρ => O.filter fun t => rowR t.2.2.1 = ρ ∨ rowR t.2.2.2 = ρ
    set Rch := fun r => O.filter fun t => G.Reachable r t.2.2.1 ∨ G.Reachable r t.2.2.2
    have hsub : (Gc.neighborFinset u).map (Function.Embedding.subtype _) ⊆
        (Row (rowR u.1.2.2.1) ∪ Row (rowR u.1.2.2.2)) ∪ (Rch u.1.2.2.1 ∪ Rch u.1.2.2.2) := by
      intro t ht
      obtain ⟨w, hw, rfl⟩ := mem_map.mp ht
      have hs := ((Gc.mem_neighborFinset _ _).mp hw).2
      have hwO := w.2
      simp only [Function.Embedding.coe_subtype]
      rcases hs with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hwO, Or.inl h1.symm⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hwO, Or.inr h1.symm⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hwO, Or.inl h1.symm⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hwO, Or.inr h1.symm⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hwO, Or.inl h1⟩))
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hwO, Or.inr h1⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hwO, Or.inl h1⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hwO, Or.inr h1⟩))
    have := card_le_card hsub
    rw [card_map] at this
    have e1 := card_union_le (Row (rowR u.1.2.2.1) ∪ Row (rowR u.1.2.2.2)) (Rch u.1.2.2.1 ∪ Rch u.1.2.2.2)
    have e2 := card_union_le (Row (rowR u.1.2.2.1)) (Row (rowR u.1.2.2.2))
    have e3 := card_union_le (Rch u.1.2.2.1) (Rch u.1.2.2.2)
    have f1 : (Row (rowR u.1.2.2.1)).card ≤ 2 * (Rsz * (dm * dn)) := card_row_le h _
    have f2 : (Row (rowR u.1.2.2.2)).card ≤ 2 * (Rsz * (dm * dn)) := card_row_le h _
    have f3 : (Rch u.1.2.2.1).card ≤ 2 * (2 * (dm * dn)) := card_reach_le h hW1
    have f4 : (Rch u.1.2.2.2).card ≤ 2 * (2 * (dm * dn)) := card_reach_le h hW2
    omega
  -- class sizes
  have hcls : ∀ i, 2 * Δ ≤ (univ.filter fun v : VH => part v = i).card := by
    intro i
    set c := e.symm i
    obtain ⟨v, hv⟩ := c.1.exists_rep
    have hvc : G.connectedComponentMk v = c.1 := hv
    have hvS := c.2 v hvc
    have hvW : v ∈ W := h.sW _ _ hvS.choose_spec
    have hvcl : ClosedV P S v := fun w hw => c.2 w (((hmk w v).mpr hw.symm).trans hvc)
    have h1 : L * (g * (g - 3)) ≤ (O.filter fun t => G.Reachable v t.1).card :=
      card_class_opts h hvW hvcl
    have hsub : (O.filter fun t => G.Reachable v t.1) ⊆
        (univ.filter fun v : VH => part v = i).map (Function.Embedding.subtype _) := by
      intro t ht
      obtain ⟨htO, hre⟩ := mem_filter.mp ht
      refine mem_map.mpr ⟨⟨t, htO⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      show e (comp ⟨t, htO⟩) = i
      have : comp ⟨t, htO⟩ = c := Subtype.ext (((hmk t.1 v).mpr hre.symm).trans hvc)
      rw [this]; exact e.apply_symm_apply i
    have h2 := card_le_card hsub
    rw [card_map] at h2
    omega
  obtain ⟨t, htp, hind⟩ := hHax VH Gc (Fintype.card K) part Δ (by omega) hdeg hcls
  -- the chosen options
  set a : Fin (Fintype.card K) → V := fun i => (t i).1.1
  set b : Fin (Fintype.card K) → V := fun i => (t i).1.2.1
  set r1 : Fin (Fintype.card K) → V := fun i => (t i).1.2.2.1
  set r2 : Fin (Fintype.card K) → V := fun i => (t i).1.2.2.2
  have hoi := fun i => hO _ (t i).2
  have hSab : ∀ i, S.Adj (a i) (b i) := fun i => (hoi i).2.2.1
  have hr1n : ∀ i, r1 i ∈ nb (a i) := fun i => (hoi i).2.2.2.1
  have hr2n : ∀ i, r2 i ∈ nb (b i) := fun i => (hoi i).2.2.2.2.1
  have hr1 : ∀ i, r1 i ∈ W ∧ ¬ ∃ y, S.Adj (r1 i) y := fun i => h.nbW _ _ (hr1n i)
  have hr2 : ∀ i, r2 i ∈ W ∧ ¬ ∃ y, S.Adj (r2 i) y := fun i => h.nbW _ _ (hr2n i)
  have hrow12 : ∀ i, rowR (r1 i) ≠ rowR (r2 i) := fun i => (hoi i).2.2.2.2.2.1
  have hre12 : ∀ i, ¬ G.Reachable (r1 i) (r2 i) := fun i => (hoi i).2.2.2.2.2.2
  have hreab : ∀ i, G.Reachable (a i) (b i) := fun i => Adj.reachable (Or.inr (hSab i))
  have hsame : ∀ i j, G.Reachable (a i) (a j) → i = j := by
    intro i j hr
    have : comp (t i) = comp (t j) := Subtype.ext ((hmk _ _).mpr hr)
    rw [← htp i, ← htp j]; show e (comp (t i)) = e (comp (t j)); rw [this]
  have hns : ∀ i j, i ≠ j → ¬ share (t i).1 (t j).1 := by
    intro i j hij hs
    exact hind i j ⟨by rw [htp i, htp j]; exact hij, hs⟩
  have hmu : ∀ x y : V, (∃ z, S.Adj x z) → (¬ ∃ z, S.Adj y z) → x ≠ y := by
    rintro x y hx hy rfl; exact hy hx
  -- cut edges and attachments
  let C : SimpleGraph V := SimpleGraph.fromRel fun x y => ∃ i, x = a i ∧ y = b i
  let Att : SimpleGraph V := SimpleGraph.fromRel fun x y => ∃ i, (x = a i ∧ y = r1 i) ∨ (x = b i ∧ y = r2 i)
  have hC : ∀ x y, C.Adj x y ↔ ∃ i, (x = a i ∧ y = b i) ∨ (x = b i ∧ y = a i) := by
    intro x y
    simp only [C, fromRel_adj]
    constructor
    · rintro ⟨-, ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩⟩
      · exact ⟨i, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨i, Or.inr ⟨h2, h1⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨(hSab i).ne, Or.inl ⟨i, rfl, rfl⟩⟩
      · exact ⟨(hSab i).ne.symm, Or.inr ⟨i, rfl, rfl⟩⟩
  have hA : ∀ x y, Att.Adj x y ↔ ∃ i, (x = a i ∧ y = r1 i) ∨ (x = r1 i ∧ y = a i) ∨
      (x = b i ∧ y = r2 i) ∨ (x = r2 i ∧ y = b i) := by
    intro x y
    simp only [Att, fromRel_adj]
    constructor
    · rintro ⟨-, ⟨i, h1 | h1⟩ | ⟨i, h1 | h1⟩⟩
      · exact ⟨i, Or.inl h1⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inl h1))⟩
      · exact ⟨i, Or.inr (Or.inl ⟨h1.2, h1.1⟩)⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr ⟨h1.2, h1.1⟩))⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hmu _ _ ⟨_, hSab i⟩ (hr1 i).2, Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨(hmu _ _ ⟨_, hSab i⟩ (hr1 i).2).symm, Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨hmu _ _ ⟨_, (hSab i).symm⟩ (hr2 i).2, Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩
      · exact ⟨(hmu _ _ ⟨_, (hSab i).symm⟩ (hr2 i).2).symm, Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩
  have hCend : ∀ x, (∃ y, C.Adj x y) → ∃ i, x = a i ∨ x = b i := by
    rintro x ⟨y, hy⟩
    obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := (hC x y).mp hy
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  have hCS : ∀ x y, C.Adj x y → S.Adj x y := by
    intro x y hxy
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hC x y).mp hxy
    · exact hSab i
    · exact (hSab i).symm
  -- the attached reserve ends
  have hAttR : ∀ x, (∃ y, Att.Adj x y) → (¬ ∃ z, S.Adj x z) → ∃ i, x = r1 i ∨ x = r2 i := by
    rintro x ⟨y, hy⟩ hx
    obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := (hA x y).mp hy
    · exact absurd ⟨_, hSab i⟩ hx
    · exact ⟨i, Or.inl rfl⟩
    · exact absurd ⟨_, (hSab i).symm⟩ hx
    · exact ⟨i, Or.inr rfl⟩
  have hrr : ∀ i j x y, (x = r1 i ∨ x = r2 i) → (y = r1 j ∨ y = r2 j) →
      (rowR x = rowR y ∨ G.Reachable x y) → x = y := by
    intro i j x y hx hy hxy
    by_cases hij : i = j
    · subst hij
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · rcases hxy with h1 | h1
        · exact absurd h1 (hrow12 i)
        · exact absurd h1 (hre12 i)
      · rcases hxy with h1 | h1
        · exact absurd h1.symm (hrow12 i)
        · exact absurd h1.symm (hre12 i)
      · rfl
    · exfalso; apply hns i j hij
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hxy with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1))))))
  have hcutI : ∀ i j x, (x = a i ∨ x = b i) → (x = a j ∨ x = b j) → i = j := by
    intro i j x hx hy
    apply hsame
    rcases hx with rfl | rfl <;> rcases hy with h1 | h1
    · rw [h1]
    · rw [h1]; exact hreab j |>.symm
    · rw [← h1]; exact hreab i
    · exact (hreab i).trans (by rw [h1]; exact (hreab j).symm)
  refine ⟨C, Att, ⟨h.pairing, h.smatch, h.sW, hCS, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- cut edges lie in closed components
    intro x y hxy
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hC x y).mp hxy
    · exact (hoi i).1
    · exact OpenData.closed_of_reach (hoi i).1 (hreab i)
  · -- every closed component is cut
    intro v hv hcl
    set k := e ⟨G.connectedComponentMk v, hcl_of v hcl⟩
    have hk : comp (t k) = ⟨G.connectedComponentMk v, hcl_of v hcl⟩ := by
      apply e.injective; exact htp k
    have hre : G.Reachable (a k) v := (hmk _ _).mp (congrArg Subtype.val hk)
    exact ⟨a k, ⟨b k, (hC _ _).mpr ⟨k, Or.inl ⟨rfl, rfl⟩⟩⟩, hre.symm⟩
  · -- every cut end is attached
    intro x hx
    obtain ⟨i, rfl | rfl⟩ := hCend x hx
    · exact ⟨r1 i, (hA _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨r2 i, (hA _ _).mpr ⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
  · -- attachments go to free ends
    intro x r hxr hx
    obtain ⟨y, hy⟩ := hx
    have hxS : ∃ z, S.Adj x z := ⟨y, hCS _ _ hy⟩
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hA x r).mp hxr
    · exact hr1 i
    · exact absurd hxS (hr1 i).2
    · exact hr2 i
    · exact absurd hxS (hr2 i).2
  · -- one attachment per open component
    intro r r' hr hr' hrS hr'S hre
    obtain ⟨i, hi⟩ := hAttR r hr hrS
    obtain ⟨j, hj⟩ := hAttR r' hr' hr'S
    exact hrr i j r r' hi hj (Or.inr hre)
  · -- `J` is a matching
    intro x y z hy hz
    by_cases hxS : ∃ w, S.Adj x w
    · by_cases hxC : ∃ w, C.Adj x w
      · obtain ⟨i, hi⟩ := hCend x hxC
        have hnoS : ∀ w, ¬ (S \ C).Adj x w := by
          rintro w ⟨hw1, hw2⟩
          apply hw2
          rcases hi with rfl | rfl
          · rw [h.smatch _ _ _ hw1 (hSab i)]; exact (hC _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
          · rw [h.smatch _ _ _ hw1 (hSab i).symm]; exact (hC _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
        have hatt : ∀ w, Att.Adj x w → w = (if x = a i then r1 i else r2 i) := by
          intro w hw
          obtain ⟨j, ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩ := (hA x w).mp hw
          · have := hcutI i j x hi (Or.inl h1); subst this; simp [h1]
          · exact ((hr1 j).2 (h1 ▸ hxS)).elim
          · have := hcutI i j x hi (Or.inr h1); subst this
            have hne : x ≠ a i := by rw [h1]; exact (hSab i).ne.symm
            simp [hne]
          · exact ((hr2 j).2 (h1 ▸ hxS)).elim
        rcases hy with hy | hy
        · exact absurd hy (hnoS y)
        rcases hz with hz | hz
        · exact absurd hz (hnoS z)
        rw [hatt y hy, hatt z hz]
      · have hnoA : ∀ w, ¬ Att.Adj x w := by
          intro w hw
          obtain ⟨i, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩⟩ := (hA x w).mp hw
          · exact hxC ⟨b i, by rw [h1]; exact (hC _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
          · exact ((hr1 i).2 (h1 ▸ hxS)).elim
          · exact hxC ⟨a i, by rw [h1]; exact (hC _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩
          · exact ((hr2 i).2 (h1 ▸ hxS)).elim
        rcases hy with hy | hy
        · rcases hz with hz | hz
          · exact h.smatch _ _ _ hy.1 hz.1
          · exact absurd hz (hnoA z)
        · exact absurd hy (hnoA y)
    · have hnoS : ∀ w, ¬ (S \ C).Adj x w := fun w hw => hxS ⟨w, hw.1⟩
      rcases hy with hy | hy
      · exact absurd hy (hnoS y)
      rcases hz with hz | hz
      · exact absurd hz (hnoS z)
      have key : ∀ w, Att.Adj x w → ∃ i, (x = r1 i ∧ w = a i) ∨ (x = r2 i ∧ w = b i) := by
        intro w hw
        obtain ⟨i, ⟨h1, -⟩ | h1 | ⟨h1, -⟩ | h1⟩ := (hA x w).mp hw
        · exact (hxS ⟨b i, by rw [h1]; exact hSab i⟩).elim
        · exact ⟨i, Or.inl h1⟩
        · exact (hxS ⟨a i, by rw [h1]; exact (hSab i).symm⟩).elim
        · exact ⟨i, Or.inr h1⟩
      obtain ⟨i, hi⟩ := key y hy
      obtain ⟨j, hj⟩ := key z hz
      have hxi : x = r1 i ∨ x = r2 i := hi.imp (fun h => h.1) (fun h => h.1)
      have hxj : x = r1 j ∨ x = r2 j := hj.imp (fun h => h.1) (fun h => h.1)
      have hij : i = j := by
        by_contra hne
        apply hns i j hne
        rcases hxi with h1 | h1 <;> rcases hxj with h2 | h2
        · exact Or.inl (show rowR (r1 i) = rowR (r1 j) by rw [← h1, ← h2])
        · exact Or.inr (Or.inl (show rowR (r1 i) = rowR (r2 j) by rw [← h1, ← h2]))
        · exact Or.inr (Or.inr (Or.inl (show rowR (r2 i) = rowR (r1 j) by rw [← h1, ← h2])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (show rowR (r2 i) = rowR (r2 j) by rw [← h1, ← h2]))))
      subst hij
      rcases hi with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hj with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
      · rfl
      · exact absurd (by rw [← h1, ← h2]) (hrow12 i)
      · exact absurd (by rw [← h1, ← h2]) (hrow12 i)
      · rfl
  · -- attachments are along candidate edges
    intro x y hxy
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hA x y).mp hxy
    · exact Or.inl ⟨⟨b i, (hC _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩, hr1n i⟩
    · exact Or.inr ⟨⟨b i, (hC _ _).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩, hr1n i⟩
    · exact Or.inl ⟨⟨a i, (hC _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩, hr2n i⟩
    · exact Or.inr ⟨⟨a i, (hC _ _).mpr ⟨i, Or.inr ⟨rfl, rfl⟩⟩⟩, hr2n i⟩
  · -- one attachment per reserve row
    intro r r' hrow hr hr' hrS hr'S
    obtain ⟨i, hi⟩ := hAttR r hr hrS
    obtain ⟨j, hj⟩ := hAttR r' hr' hr'S
    exact hrr i j r r' hi hj (Or.inl hrow)

end X1362
