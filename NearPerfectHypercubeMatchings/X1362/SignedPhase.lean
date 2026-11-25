import X1362.SmallHole
import X1362.GluingBasic
import X1362.CubeTools

/-!
# Phases of a signed host and the capacity bound for nonnegative surplus

`sparse-signed-completion.md` l. 7–60.

A phase `(j, e)` comprises the rungs of direction `j` whose labels have
parity `e` after projecting away `j` (`inPhase`).  Its demand is
`Δ = |H ∩ V(L)| - |A ∩ V(L)| - s`.  An *acyclic selection* over the phase is a
matching of surviving host rungs over it, disjoint from the pairing, whose
union with the pairing has no cycle (l. 23–24).
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

/-- Parity of a label after projecting away coordinate `j`. -/
def outEven (j : Fin n) (x : Cube n) : Prop := IsEven (Function.update x j false)

instance (j : Fin n) (x : Cube n) : Decidable (outEven j x) := by unfold outEven; infer_instance

/-- The label lies on a rung of the phase `(j, e)`. -/
def inPhase (j : Fin n) (e : Bool) (x : Cube n) : Prop := (outEven j x ↔ e = true)

instance (j : Fin n) (e : Bool) (x : Cube n) : Decidable (inPhase j e x) := by
  unfold inPhase; infer_instance

lemma outEven_flip_self (j : Fin n) (x : Cube n) : outEven j (flip j x) ↔ outEven j x := by
  unfold outEven
  have : Function.update (flip j x) j false = Function.update x j false := by
    funext k; by_cases hk : k = j
    · subst hk; simp
    · simp [Function.update_of_ne hk, flip_apply_ne hk]
  rw [this]

lemma inPhase_flip_self {j : Fin n} {e : Bool} {x : Cube n} :
    inPhase j e (flip j x) ↔ inPhase j e x := by
  unfold inPhase; rw [outEven_flip_self]

/-- The demand of the phase `(j, e)`. -/
def demand (H A : Finset (Cube n)) (s : ℤ) (j : Fin n) (e : Bool) : ℤ :=
  ((H.filter (inPhase j e)).card : ℤ) - (A.filter (inPhase j e)).card - s

/-- An acyclic selection of rungs over the phase `(j, e)` (l. 23–24). -/
structure AcyclicSel {H A : Finset (Cube n)} (P : SimpleGraph (SignedVert H A)) (j : Fin n)
    (e : Bool) (Jm : SimpleGraph (SignedVert H A)) : Prop where
  host : Jm ≤ signedHost (cubeGraph n) H A
  rung : ∀ x y, Jm.Adj x y → (y.proj = flip j x.proj ∨ x.proj = flip j y.proj) ∧ inPhase j e x.proj
  matching : ∀ x y z, Jm.Adj x y → Jm.Adj x z → y = z
  disj : Disjoint P Jm
  acyclic : (P ⊔ Jm).IsAcyclic

open Classical in
/-- **Sufficiency in Theorem 7** (`sparse-signed-completion.md` l. 26–28 and
l. 62–287), as a named statement: with `r ≥ 1` and `n ≥ 64 r + 256`, if every
phase of positive demand has an acyclic selection of size at least its demand,
the pairing has a companion. -/
def Theorem7Sufficiency : Prop :=
  ∀ (n : ℕ) (H A : Finset (Cube n)) (s : ℤ) (r : ℕ),
    (∀ u ∈ H, ∀ v ∈ H, ¬ (cubeGraph n).Adj u v) → Disjoint H A →
    ((H.filter fun x => IsEven x).card : ℤ) - (A.filter fun x => IsEven x).card = s →
    ((H.filter fun x => ¬ IsEven x).card : ℤ) - (A.filter fun x => ¬ IsEven x).card = s →
    2 * r = H.card + A.card → 1 ≤ r → 64 * r + 256 ≤ n →
    ∀ P : SimpleGraph (SignedVert H A), IsPairing P →
      (∀ j e, 0 < demand H A s j e →
        ∃ Jm, AcyclicSel P j e Jm ∧ demand H A s j e ≤ (Jm.edgeFinset.card : ℤ)) →
      ∃ F, IsCompanion (signedHost (cubeGraph n) H A) P F

/-! ## Capacity for nonnegative surplus (l. 42–60) -/

section Capacity

variable {H A : Finset (Cube n)}

/-- The original copy of a surviving label. -/
def origV {H A : Finset (Cube n)} (v : Cube n) (hv : v ∉ A) : SignedVert H A := Sum.inl ⟨v, hv⟩

/-- The new copy of a cloned label. -/
def copyV {H A : Finset (Cube n)} (v : Cube n) (hv : v ∈ H) : SignedVert H A := Sum.inr ⟨v, hv⟩

lemma proj_eq_iff_cases {x : SignedVert H A} {v : Cube n} (hx : x.proj = v) :
    (∃ h : v ∉ A, x = origV v h) ∨ (∃ h : v ∈ H, x = copyV v h) := by
  rcases x with ⟨w, hw⟩ | ⟨w, hw⟩
  · left; simp only [SignedVert.proj] at hx; subst hx; exact ⟨hw, rfl⟩
  · right; simp only [SignedVert.proj] at hx; subst hx; exact ⟨hw, rfl⟩

/-- Three distinct vertices untouched by a matching `J` (disjoint from the
pairing `P`) cannot lie in one component of `P ⊔ J`. -/
lemma not_three_ends {V : Type*} [Fintype V] [DecidableEq V] {P J : SimpleGraph V}
    (hP : IsPairing P) (hJ : ∀ x y z, J.Adj x y → J.Adj x z → y = z) (hd : Disjoint P J)
    {w c₀ c₁ : V} (h₁ : w ≠ c₀) (h₂ : w ≠ c₁) (h₃ : c₀ ≠ c₁)
    (hw : ¬ ∃ y, J.Adj w y) (hc₀ : ¬ ∃ y, J.Adj c₀ y) (hc₁ : ¬ ∃ y, J.Adj c₁ y) :
    ¬ ((P ⊔ J).Reachable w c₀ ∧ (P ⊔ J).Reachable w c₁) := by
  classical
  rintro ⟨r₀, r₁⟩
  have hPon : IsPairingOn (univ : Finset V) P := isPairingOn_univ_iff.mpr hP
  have hdeg1 : ∀ v, (¬ ∃ y, J.Adj v y) → (P ⊔ J).degree v = 1 := by
    intro v hv
    obtain ⟨m, hm⟩ := hPon.exists (mem_univ v)
    rw [← card_neighborFinset_eq_degree, card_eq_one]
    refine ⟨m, ?_⟩
    ext x; simp only [mem_neighborFinset, sup_adj, mem_singleton]
    constructor
    · rintro (h | h)
      · exact hPon.eq h hm
      · exact absurd ⟨x, h⟩ hv
    · rintro rfl; exact Or.inl hm
  have hdeg2 : ∀ v, (∃ y, J.Adj v y) → (P ⊔ J).degree v = 2 := by
    rintro v ⟨j, hj⟩
    obtain ⟨m, hm⟩ := hPon.exists (mem_univ v)
    have hne : m ≠ j := by
      rintro rfl; exact (disjoint_iff_inf_le.mp hd) (show (P ⊓ J).Adj v m from ⟨hm, hj⟩)
    rw [← card_neighborFinset_eq_degree, card_eq_two]
    refine ⟨m, j, hne, ?_⟩
    ext x; simp only [mem_neighborFinset, sup_adj, mem_insert, mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (hPon.eq h hm)
      · exact Or.inr (hJ _ _ _ h hj)
    · rintro (rfl | rfl)
      · exact Or.inl hm
      · exact Or.inr hj
  set c := (P ⊔ J).connectedComponentMk w
  have hdeg : ∀ v ∈ c.supp, (P ⊔ J).degree v = 1 ∨ (P ⊔ J).degree v = 2 := by
    intro v _
    by_cases hv : ∃ y, J.Adj v y
    · exact Or.inr (hdeg2 v hv)
    · exact Or.inl (hdeg1 v hv)
  have hmem : ∀ v, (P ⊔ J).Reachable w v → (¬ ∃ y, J.Adj v y) →
      v ∈ c.supp.toFinset.filter fun v => (P ⊔ J).degree v = 1 := by
    intro v hr hv
    simp only [mem_filter, Set.mem_toFinset, ConnectedComponent.mem_supp_iff, c,
      ConnectedComponent.eq]
    exact ⟨hr.symm, hdeg1 v hv⟩
  have hsub : ({w, c₀, c₁} : Finset V) ⊆ c.supp.toFinset.filter fun v => (P ⊔ J).degree v = 1 := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hmem _ (Reachable.refl _) hw
    · exact hmem _ r₀ hc₀
    · exact hmem _ r₁ hc₁
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem (by simp [h₁, h₂]), card_pair h₃] at hcard
  rcases component_leaves (P ⊔ J) c hdeg with h0 | h2 <;> omega

end Capacity

/-- A matching has no cycle. -/
lemma isAcyclic_of_matching {V : Type*} {M : SimpleGraph V}
    (hM : ∀ x y z, M.Adj x y → M.Adj x z → y = z) : M.IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v c hc
  have h2 := hc.ncard_neighborSet_toSubgraph_eq_two (c.start_mem_support)
  have hsub : c.toSubgraph.neighborSet v ⊆ M.neighborSet v := c.toSubgraph.neighborSet_subset v
  have hfin : (M.neighborSet v).Finite := by
    rcases (M.neighborSet v).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · rw [h]; exact Set.finite_empty
    · exact (Set.subsingleton_of_forall_eq a fun b hb => hM v b a hb ha).finite
  have h1 : (M.neighborSet v).ncard ≤ 1 := by
    rw [Set.ncard_le_one hfin]
    intro a ha b hb; exact hM v a b ha hb
  have := Set.ncard_le_ncard hsub hfin
  omega

section CapacityMain

variable {H A : Finset (Cube n)}

open Classical in
/-- **Capacity for nonnegative surplus** (l. 42–60): one rung per cloned column
can be selected acyclically; there are at least `|H ∩ V(L)| - |A ∩ V(L)|` cloned
columns with the other end present, so `f_L ≥ Δ_L` when `s ≥ 0`. -/
theorem capacity_of_nonneg (hind : ∀ u ∈ H, ∀ v ∈ H, ¬ (cubeGraph n).Adj u v)
    (hdisj : Disjoint H A) {P : SimpleGraph (SignedVert H A)} (hP : IsPairing P)
    (j : Fin n) (e : Bool) {s : ℤ} (hs : 0 ≤ s) :
    ∃ Jm, AcyclicSel P j e Jm ∧ demand H A s j e ≤ (Jm.edgeFinset.card : ℤ) := by
  -- the cloned columns whose other end survives
  set Cl := (H.filter (inPhase j e)).filter fun u => flip j u ∉ A
  have hClcard : ((H.filter (inPhase j e)).card : ℤ) - (A.filter (inPhase j e)).card ≤ Cl.card := by
    have hsplit : Cl.card + ((H.filter (inPhase j e)).filter fun u => ¬ flip j u ∉ A).card =
        (H.filter (inPhase j e)).card := card_filter_add_card_filter_not _
    have hinj : ((H.filter (inPhase j e)).filter fun u => ¬ flip j u ∉ A).card ≤
        (A.filter (inPhase j e)).card := by
      apply card_le_card_of_injOn (flip j)
      · intro u hu
        simp only [coe_filter, mem_filter, not_not, Set.mem_ofPred_eq] at hu
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq]
        exact ⟨hu.2, inPhase_flip_self.mpr hu.1.2⟩
      · intro u _ v _ h; exact flip_injective j h
    omega
  -- vertices of a column
  have hAu : ∀ u ∈ Cl, u ∉ A := fun u hu =>
    fun hA => Finset.disjoint_left.mp hdisj (mem_filter.mp (mem_filter.mp hu).1).1 hA
  have hHu : ∀ u ∈ Cl, u ∈ H := fun u hu => (mem_filter.mp (mem_filter.mp hu).1).1
  have hwA : ∀ u ∈ Cl, flip j u ∉ A := fun u hu => (mem_filter.mp hu).2
  -- columns of distinct clones are disjoint
  have hcol : ∀ u ∈ Cl, ∀ u' ∈ Cl, ∀ x : Cube n, (x = u ∨ x = flip j u) →
      (x = u' ∨ x = flip j u') → u = u' := by
    intro u hu u' hu' x hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact h
    · exfalso; apply hind x (hHu x hu) u' (hHu u' hu')
      rw [h]; have := adj_flip j u'; exact this.symm
    · exfalso; apply hind u (hHu u hu) u' (hHu u' hu')
      rw [← h]; exact adj_flip j u
    · exact flip_injective j h
  -- the inductive construction
  have key : ∀ U ⊆ Cl, ∃ Jm : SimpleGraph (SignedVert H A), AcyclicSel P j e Jm ∧
      Jm.edgeFinset.card = U.card ∧
      ∀ x y, Jm.Adj x y → ∃ u ∈ U, x.proj = u ∨ x.proj = flip j u := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨⊥, ⟨bot_le, fun _ _ h => h.elim, fun _ _ _ h => h.elim, disjoint_bot_right, ?_⟩,
        by simp, fun _ _ h => h.elim⟩
      rw [sup_bot_eq]
      exact isAcyclic_of_matching (fun _ _ _ h h' => hP.unique h h')
    | @insert u₀ U hu₀ ih =>
      intro hsub
      obtain ⟨Jm, hJm, hcard, htouch⟩ := ih ((subset_insert _ _).trans hsub)
      have hu₀C : u₀ ∈ Cl := hsub (mem_insert_self _ _)
      set w : SignedVert H A := origV (flip j u₀) (hwA u₀ hu₀C)
      set c₀ : SignedVert H A := origV u₀ (hAu u₀ hu₀C)
      set c₁ : SignedVert H A := copyV u₀ (hHu u₀ hu₀C)
      have hw0 : w ≠ c₀ := by
        intro h; have := congrArg SignedVert.proj h
        simp only [w, c₀, origV, SignedVert.proj] at this; exact flip_ne_self j u₀ this
      have hw1 : w ≠ c₁ := by simp [w, c₁, origV, copyV]
      have h01 : c₀ ≠ c₁ := by simp [c₀, c₁, origV, copyV]
      have huntouched : ∀ x : SignedVert H A, (x.proj = u₀ ∨ x.proj = flip j u₀) →
          ¬ ∃ y, Jm.Adj x y := by
        rintro x hx ⟨y, hxy⟩
        obtain ⟨u, hu, hxu⟩ := htouch x y hxy
        have := hcol u₀ hu₀C u (hsub (mem_insert_of_mem hu)) x.proj hx hxu
        exact hu₀ (this ▸ hu)
      have hwu : ¬ ∃ y, Jm.Adj w y := huntouched w (Or.inr rfl)
      have hc0u : ¬ ∃ y, Jm.Adj c₀ y := huntouched c₀ (Or.inl rfl)
      have hc1u : ¬ ∃ y, Jm.Adj c₁ y := huntouched c₁ (Or.inl rfl)
      obtain ⟨t, ht, htr⟩ : ∃ t, (t = c₀ ∨ t = c₁) ∧ ¬ (P ⊔ Jm).Reachable w t := by
        by_contra hc
        push Not at hc
        exact not_three_ends hP hJm.matching hJm.disj hw0 hw1 h01 hwu hc0u hc1u
          ⟨hc c₀ (Or.inl rfl), hc c₁ (Or.inr rfl)⟩
      have htproj : t.proj = u₀ := by rcases ht with rfl | rfl <;> rfl
      have htu : ¬ ∃ y, Jm.Adj t y := by rcases ht with rfl | rfl <;> assumption
      have hwt : w ≠ t := by rcases ht with rfl | rfl <;> assumption
      have hphase : inPhase j e u₀ := (mem_filter.mp (mem_filter.mp hu₀C).1).2
      refine ⟨Jm ⊔ edge w t, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · refine sup_le hJm.host ?_
        intro x y hxy
        rw [edge_adj] at hxy
        show (cubeGraph n).Adj x.proj y.proj
        rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [htproj]; have := adj_flip j u₀; exact this.symm
        · rw [htproj]; exact adj_flip j u₀
      · rintro x y (hxy | hxy)
        · exact hJm.rung x y hxy
        · rw [edge_adj] at hxy
          rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨Or.inr (by rw [htproj]; rfl), inPhase_flip_self.mpr hphase⟩
          · exact ⟨Or.inl (by rw [htproj]; rfl), by rw [htproj]; exact hphase⟩
      · rintro x y z (hxy | hxy) (hxz | hxz)
        · exact hJm.matching x y z hxy hxz
        · rw [edge_adj] at hxz
          rcases hxz.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact absurd ⟨y, hxy⟩ hwu
          · exact absurd ⟨y, hxy⟩ htu
        · rw [edge_adj] at hxy
          rcases hxy.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact absurd ⟨z, hxz⟩ hwu
          · exact absurd ⟨z, hxz⟩ htu
        · rw [edge_adj] at hxy hxz
          rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxz.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h2.symm
          · exact absurd h1 hwt
          · exact absurd h1.symm hwt
          · exact h2.symm
      · rw [disjoint_iff_inf_le]
        rintro x y ⟨hP', hxy | hxy⟩
        · exact (disjoint_iff_inf_le.mp hJm.disj) (show (P ⊓ Jm).Adj x y from ⟨hP', hxy⟩)
        · rw [edge_adj] at hxy
          rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact htr (Adj.reachable (Or.inl hP'))
          · exact htr (Adj.reachable (Or.inl hP'.symm))
      · rw [← sup_assoc]
        exact hJm.acyclic.sup_edge_of_not_reachable htr
      · have hnot : s(w, t) ∉ Jm.edgeFinset := by
          rw [mem_edgeFinset, mem_edgeSet]; exact fun h => hwu ⟨t, h⟩
        rw [card_insert_of_notMem hu₀, ← hcard, ← card_insert_of_notMem hnot]
        congr 1
        · ext g
          induction g using Sym2.ind with
          | h x y =>
          simp only [mem_edgeFinset, mem_edgeSet, sup_adj, edge_adj, mem_insert, Sym2.eq_iff]
          constructor
          · rintro (h | ⟨h1, h2⟩)
            · exact Or.inr h
            · left; rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
          · rintro (h | h)
            · right; refine ⟨?_, ?_⟩
              · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact Or.inl ⟨rfl, rfl⟩
                · exact Or.inr ⟨rfl, rfl⟩
              · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hwt
                · exact hwt.symm
            · exact Or.inl h
      · rintro x y (hxy | hxy)
        · obtain ⟨u, hu, hxu⟩ := htouch x y hxy
          exact ⟨u, mem_insert_of_mem hu, hxu⟩
        · rw [edge_adj] at hxy
          refine ⟨u₀, mem_insert_self _ _, ?_⟩
          rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl htproj
  obtain ⟨Jm, hJm, hcard, -⟩ := key Cl subset_rfl
  refine ⟨Jm, hJm, ?_⟩
  rw [hcard]
  unfold demand
  omega

end CapacityMain

/-- The nonnegative-surplus case of Theorem 7 follows from sufficiency and the
capacity bound (l. 28–29, 58–60). -/
theorem theorem7NonnegSurplus_of_sufficiency (hsuff : Theorem7Sufficiency) :
    Theorem7NonnegSurplus := by
  intro n H A s r hind hdisj hse hso hr hr1 hn hs0 P hP
  exact hsuff n H A s r hind hdisj hse hso hr hr1 hn P hP
    (fun j e _ => capacity_of_nonneg hind hdisj hP j e hs0)

/-- The small-hole corollary with only the sufficiency half of Theorem 7 as a
hypothesis. -/
theorem small_hole_of_sufficiency (hsuff : Theorem7Sufficiency) {n k : ℕ}
    (M : (cubeGraph n).Subgraph) (hM : IsMaximalMatching M)
    (hk : ((holes M).filter (fun x => IsEven x)).card = k)
    (hk1 : 1 ≤ k) (hkn : 128 * k ≤ n) (hn : 512 ≤ n) :
    ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges :=
  small_hole_corollary (theorem7NonnegSurplus_of_sufficiency hsuff) M hM hk hk1 hkn hn

end X1362
