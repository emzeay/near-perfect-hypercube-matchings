import X1362.TreeSplice3

/-!
# Lemma 10: induction with inherited groups

`tree-splice.md` l. 46–84.

**Lemma 10.** Rows are indexed by a connected interface graph `Tr` (in
particular a finite tree). The physical host has all surviving aligned rungs
at each interface. Assume every admissible row has even order at least four
and is pairing-Hamiltonian, and that the selection property holds. Then the
row host with admissible faults is pairing-Hamiltonian.

**Deviation.** The induction splits off one row at a time along an
interface, i.e. along a leaf of a growth order, instead of an arbitrary tree
edge. Inherited groups are recorded as added faults.
-/

namespace X1362

open SimpleGraph Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

lemma liveSet_insert (F : ι → Finset (Cube m)) {A : Finset ι} {b : ι} :
    liveSet F (insert b A) = liveSet F A ∪ liveSet F {b} := by
  ext p; simp only [mem_liveSet, mem_insert, mem_union, mem_singleton]; tauto

lemma liveSet_disjoint (F : ι → Finset (Cube m)) {A : Finset ι} {b : ι} (hb : b ∉ A) :
    Disjoint (liveSet F A) (liveSet F {b}) := by
  rw [Finset.disjoint_left]; intro p h1 h2
  rw [mem_liveSet] at h1 h2
  exact hb (mem_singleton.mp h2.1 ▸ h1.1)

/-- With no crossing pair, a pairing is the union of its two restrictions. -/
lemma pairing_split {V : Type*} [Fintype V] [DecidableEq V] {W₁ W₂ : Finset V}
    {P : SimpleGraph V} (hP : IsPairingOn (W₁ ∪ W₂) P)
    (hno : ∀ x ∈ W₁, ∀ y ∈ W₂, ¬ P.Adj x y) :
    IsPairingOn W₁ (restrictPairs P W₁) ∧ IsPairingOn W₂ (restrictPairs P W₂) ∧
      P = restrictPairs P W₁ ⊔ restrictPairs P W₂ := by
  have side : ∀ (X Y : Finset V), IsPairingOn (X ∪ Y) P → (∀ x ∈ X, ∀ y ∈ Y, ¬ P.Adj x y) →
      IsPairingOn X (restrictPairs P X) := by
    intro X Y hP' hno'
    constructor
    · rintro x y ⟨-, hx, -⟩; exact hx
    · intro x hx
      obtain ⟨y, hy, hyu⟩ := hP'.unique x (mem_union_left _ hx)
      have hyX : y ∈ X := by
        rcases mem_union.mp (hP'.mem_right hy) with h | h
        · exact h
        · exact absurd hy (hno' x hx y h)
      exact ⟨y, ⟨hy, hx, hyX⟩, fun z hz => hyu z hz.1⟩
  refine ⟨side W₁ W₂ hP hno, side W₂ W₁ (by rwa [union_comm])
    (fun x hx y hy h => hno y hy x hx h.symm), ?_⟩
  ext x y
  simp only [sup_adj, restrictPairs]
  constructor
  · intro h
    rcases mem_union.mp (hP.supp _ _ h) with hx | hx <;>
      rcases mem_union.mp (hP.mem_right h) with hy | hy
    · exact Or.inl ⟨h, hx, hy⟩
    · exact absurd h (hno x hx y hy)
    · exact absurd h.symm (hno y hy x hx)
    · exact Or.inr ⟨h, hx, hy⟩
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h

/-! ## The root graph -/

section Roots

variable {a : ι} {w₁ w₁' w₂ w₂' : Cube m}

lemma rootGraph_cases {p q : ι × Cube m} (h : (rootGraph a w₁ w₁' w₂ w₂').Adj p q) :
    (p = (a, w₁) ∧ q = (a, w₁')) ∨ (p = (a, w₁') ∧ q = (a, w₁)) ∨
      (p = (a, w₂) ∧ q = (a, w₂')) ∨ (p = (a, w₂') ∧ q = (a, w₂)) := by
  unfold rootGraph at h
  rcases h with h | h <;> rw [pairGraph_adj, Sym2.eq_iff] at h <;> tauto

lemma rootGraph_adj₁ (h : w₁ ≠ w₁') : (rootGraph a w₁ w₁' w₂ w₂').Adj (a, w₁) (a, w₁') :=
  Or.inl (pairGraph_adj.mpr ⟨rfl, fun e => h (Prod.mk.inj e).2⟩)

lemma rootGraph_adj₂ (h : w₂ ≠ w₂') : (rootGraph a w₁ w₁' w₂ w₂').Adj (a, w₂) (a, w₂') :=
  Or.inr (pairGraph_adj.mpr ⟨rfl, fun e => h (Prod.mk.inj e).2⟩)

lemma rootGraph_matched (h₁ : w₁ ≠ w₁') (h₂ : w₂ ≠ w₂') {p : ι × Cube m} :
    (∃ q, (rootGraph a w₁ w₁' w₂ w₂').Adj p q) ↔ p.1 = a ∧ p.2 ∈ rootGroup w₁ w₁' w₂ w₂' := by
  constructor
  · rintro ⟨q, hq⟩
    rcases rootGraph_cases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      simp [rootGroup]
  · rintro ⟨ha, hw⟩
    obtain ⟨c, w⟩ := p
    simp only at ha; subst ha
    simp only [rootGroup, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨_, rootGraph_adj₁ h₁⟩
    · exact ⟨_, (rootGraph_adj₁ h₁).symm⟩
    · exact ⟨_, rootGraph_adj₂ h₂⟩
    · exact ⟨_, (rootGraph_adj₂ h₂).symm⟩

lemma rootGraph_matching (h₁ : w₁ ≠ w₁') (h₂ : w₂ ≠ w₂')
    (hd : w₁ ≠ w₂ ∧ w₁ ≠ w₂' ∧ w₁' ≠ w₂ ∧ w₁' ≠ w₂') :
    IsMatchingGraph (rootGraph a w₁ w₁' w₂ w₂') := by
  intro x y z hy hz
  obtain ⟨d1, d2, d3, d4⟩ := hd
  rcases rootGraph_cases hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases rootGraph_cases hz with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;>
    simp only [Prod.mk.injEq, true_and] at h <;> first | rfl | (exfalso; simp_all)

end Roots

/-! ## The growth step -/

/-- Adding a group of faults to one row. -/
def addFaults (F : ι → Finset (Cube m)) (a : ι) (G : Finset (Cube m)) : ι → Finset (Cube m) :=
  Function.update F a (F a ∪ G)

lemma addFaults_adm {Adm : ι → ℕ → Finset (Cube m) → Prop} {F : ι → Finset (Cube m)}
    {g : ι → ℕ} (hF : ∀ c, Adm c (g c) (F c)) {a : ι} {G : Finset (Cube m)}
    (h : Adm a (g a + 1) (F a ∪ G)) :
    ∀ c, Adm c (Function.update g a (g a + 1) c) (addFaults F a G c) := by
  intro c
  by_cases hc : c = a
  · subst hc; simp [addFaults, h]
  · simp [addFaults, hc, hF c]

lemma unmatched_root {F : ι → Finset (Cube m)} {A : Finset ι} {a : ι} (ha : a ∈ A)
    {w₁ w₁' w₂ w₂' : Cube m} (h₁ : w₁ ≠ w₁') (h₂ : w₂ ≠ w₂') :
    unmatchedBy (rootGraph a w₁ w₁' w₂ w₂') (liveSet F A) =
      liveSet (addFaults F a (rootGroup w₁ w₁' w₂ w₂')) A := by
  ext p
  rw [mem_unmatchedBy, rootGraph_matched h₁ h₂, mem_liveSet, mem_liveSet]
  by_cases hp : p.1 = a
  · simp only [addFaults, hp, Function.update_self, mem_union, not_or, true_and]
    tauto
  · simp only [addFaults, hp, ne_eq, not_false_eq_true, Function.update_of_ne, false_and,
      not_false_eq_true, and_true]

open Classical in
/-- Suppressing the two roots on one side and expanding a companion. -/
lemma root_side {Tr : SimpleGraph ι} {Adm : ι → ℕ → Finset (Cube m) → Prop} {cap : ι → ℕ}
    {A : Finset ι} (hA : SpliceClaim Tr Adm cap A) {F : ι → Finset (Cube m)} {g : ι → ℕ}
    (hF : ∀ c, Adm c (g c) (F c))
    {a : ι} (ha : a ∈ A) {PA : SimpleGraph (ι × Cube m)} (hPA : IsPairingOn (liveSet F A) PA)
    {w₁ w₁' w₂ w₂' : Cube m} (h₁ : (cubeGraph m).Adj w₁ w₁') (h₂ : (cubeGraph m).Adj w₂ w₂')
    (hd : w₁ ≠ w₂ ∧ w₁ ≠ w₂' ∧ w₁' ≠ w₂ ∧ w₁' ≠ w₂')
    (hlive : ∀ w ∈ rootGroup w₁ w₁' w₂ w₂', w ∉ F a)
    (hfree : ¬ PA.Adj (a, w₁) (a, w₁') ∧ ¬ PA.Adj (a, w₂) (a, w₂'))
    (hacyc : (PA ⊔ rootGraph a w₁ w₁' w₂ w₂').IsAcyclic)
    (hadm : Adm a (g a + 1) (F a ∪ rootGroup w₁ w₁' w₂ w₂'))
    (hbud : ∀ c ∈ A, Function.update g a (g a + 1) c +
      (A.filter fun d => Tr.Adj c d).card ≤ cap c) :
    ∃ C, IsCompanionOn (rowHost Tr m) (liveSet F A) PA C ∧ C.Adj (a, w₁) (a, w₁') := by
  classical
  have hne₁ : w₁ ≠ w₁' := h₁.ne
  have hne₂ : w₂ ≠ w₂' := h₂.ne
  set J := rootGraph a w₁ w₁' w₂ w₂'
  have hJm := rootGraph_matching (a := a) hne₁ hne₂ hd
  have hJW : ∀ x y, J.Adj x y → x ∈ liveSet F A := by
    intro x y h
    have := (rootGraph_matched hne₁ hne₂).mp ⟨y, h⟩
    rw [mem_liveSet, this.1]
    exact ⟨ha, hlive _ this.2⟩
  have hdisj : Disjoint PA J := by
    rw [disjoint_iff_inf_le]
    rintro x y ⟨hP, hJ⟩
    rcases rootGraph_cases hJ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hfree.1 hP
    · exact hfree.1 hP.symm
    · exact hfree.2 hP
    · exact hfree.2 hP.symm
  have hJle : J ≤ rowHost Tr m := by
    intro x y h
    rcases rootGraph_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, h₁⟩
    · exact Or.inl ⟨rfl, h₁.symm⟩
    · exact Or.inl ⟨rfl, h₂⟩
    · exact Or.inl ⟨rfl, h₂.symm⟩
  have hS : SuppData (rowHost Tr m) (liveSet F A) PA J :=
    ⟨hPA, hJle, hJm, hJW, hdisj, ends_of_acyclic hPA hJm hJW hdisj hacyc⟩
  have hsp := hS.suppressed_isPairing
  rw [unmatched_root ha hne₁ hne₂] at hsp
  obtain ⟨K, hK⟩ := hA _ _ (addFaults_adm hF hadm) hbud _ hsp
  rw [← unmatched_root ha hne₁ hne₂] at hK
  exact ⟨K ⊔ J, hS.expand hK, Or.inr (rootGraph_adj₁ hne₁)⟩

open Classical in
/-- **The growth step** (l. 60–84). -/
theorem splice_step {Tr : SimpleGraph ι} {Adm : ι → ℕ → Finset (Cube m) → Prop} {cap : ι → ℕ}
    (hrow : RowGood Adm) (hsel : SelProp Tr Adm cap) {A : Finset ι} {a b : ι}
    (hA : SpliceClaim Tr Adm cap A) (ha : a ∈ A) (hb : b ∉ A) (hab : Tr.Adj a b) :
    SpliceClaim Tr Adm cap (insert b A) := by
  classical
  intro F g hF hbud P hP
  have hB := splice_single Tr cap hrow b
  set W₁ := liveSet F A
  set W₂ := liveSet F {b}
  have hW : liveSet F (insert b A) = W₁ ∪ W₂ := liveSet_insert F
  have hdj : Disjoint W₁ W₂ := liveSet_disjoint F hb
  rw [hW] at hP ⊢
  -- budgets
  have hfa : ((insert b A).filter fun d => Tr.Adj a d).card =
      (A.filter fun d => Tr.Adj a d).card + 1 := by
    rw [filter_insert, if_pos hab, card_insert_of_notMem (fun h => hb (mem_filter.mp h).1)]
  have hfb : 1 ≤ ((insert b A).filter fun d => Tr.Adj b d).card :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_insert_of_mem ha, hab.symm⟩⟩
  have hmono : ∀ c, (A.filter fun d => Tr.Adj c d).card ≤
      ((insert b A).filter fun d => Tr.Adj c d).card :=
    fun c => card_le_card (filter_subset_filter _ (subset_insert _ _))
  have hbudA : ∀ c ∈ A, g c + (A.filter fun d => Tr.Adj c d).card ≤ cap c :=
    fun c hc => (Nat.add_le_add_left (hmono c) _).trans (hbud c (mem_insert_of_mem hc))
  have hsingle : ∀ c, ({c} : Finset ι).filter (fun d => Tr.Adj c d) = ∅ := by
    intro c; ext d; simp only [mem_filter, mem_singleton, notMem_empty, iff_false, not_and]
    rintro rfl; exact Tr.irrefl
  have hbudB : ∀ c ∈ ({b} : Finset ι), g c + (({b} : Finset ι).filter fun d => Tr.Adj c d).card
      ≤ cap c := by
    intro c hc; rw [mem_singleton.mp hc, hsingle, card_empty, add_zero]
    have := hbud b (mem_insert_self _ _); omega
  have hga : g a + 1 ≤ cap a := by
    have := hbud a (mem_insert_of_mem ha); rw [hfa] at this; omega
  have hgb : g b + 1 ≤ cap b := by
    have := hbud b (mem_insert_self _ _); omega
  by_cases hcross : ∃ x ∈ W₁, ∃ y ∈ W₂, P.Adj x y
  · -- local completion on the new row
    obtain ⟨x, hx, y, hy, hxy⟩ := hcross
    have hCW : W₂ ⊆ W₁ ∪ W₂ := subset_union_right
    have hyp : y ∈ ports P W₂ :=
      mem_ports.mpr ⟨hy, x, hxy.symm, fun h => Finset.disjoint_left.mp hdj hx h⟩
    have hW₂even : Even W₂.card := by
      have := (hrow b (g b) (F b) (hF b)).2.1
      simp only [W₂]; rw [liveSet_single, card_map]; exact this
    obtain ⟨J, hJ⟩ := exists_pairingOn _ (ports_even hP hCW hW₂even)
    have hrestr := restrict_isPairing hP hCW
    have hL : IsPairingOn W₂ (restrictPairs P W₂ ⊔ J) := by
      have := hrestr.sup hJ sdiff_disjoint
      rwa [sdiff_union_of_subset ports_sub] at this
    obtain ⟨FC, hFC⟩ := hB F g hF hbudB _ hL
    have htd : TransferData (W₁ ∪ W₂) W₂ P J FC :=
      ⟨hCW, hP, ⟨ports_sub, ⟨y, hyp⟩, hrestr, hJ, hFC.pairing,
        hFC.disj.mono_left le_sup_left, hFC.conn⟩⟩
    have hind := htd.induced_isPairing
    rw [union_sdiff_cancel_right hdj] at hind
    obtain ⟨F', hF'⟩ := hA F g hF hbudA _ hind
    refine ⟨FC ⊔ F', htd.expand (F' := F') hFC.le ?_⟩
    rw [union_sdiff_cancel_right hdj]; exact hF'
  · -- no crossing pair: two roots and a splice
    push Not at hcross
    obtain ⟨hPA, hPB, hPeq⟩ := pairing_split hP hcross
    obtain ⟨w₁, w₁', w₂, w₂', hR⟩ := hsel a b hab F g hF hga hgb A {b}
      (disjoint_singleton_right.mpr hb) ha (mem_singleton_self b) _ _ hPA hPB
    have hbud₁ : ∀ c ∈ A, Function.update g a (g a + 1) c +
        (A.filter fun d => Tr.Adj c d).card ≤ cap c := by
      intro c hc
      by_cases hca : c = a
      · subst hca
        have := hbud c (mem_insert_of_mem hc); rw [hfa] at this
        simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hca]; exact hbudA c hc
    have hbud₂ : ∀ c ∈ ({b} : Finset ι), Function.update g b (g b + 1) c +
        (({b} : Finset ι).filter fun d => Tr.Adj c d).card ≤ cap c := by
      intro c hc
      rw [mem_singleton.mp hc, hsingle, card_empty, add_zero, Function.update_self]; exact hgb
    obtain ⟨C₁, hC₁, hC₁a⟩ := root_side hA hF ha hPA hR.adj₁ hR.adj₂ hR.distinct hR.liveA
      hR.freeA hR.acycA hR.admA hbud₁
    obtain ⟨C₂, hC₂, hC₂b⟩ := root_side hB hF (mem_singleton_self b) hPB hR.adj₁ hR.adj₂
      hR.distinct hR.liveB hR.freeB hR.acycB hR.admB hbud₂
    have hsp := companion_splice hdj hPA hPB hC₁ hC₂ hC₁a hC₂b
      (Or.inr ⟨hab, rfl⟩) (Or.inr ⟨hab, rfl⟩)
    rw [← hPeq] at hsp
    exact ⟨_, hsp⟩

/-- **Lemma 10** (`tree-splice.md` l. 46–56). -/
theorem lemma10 {Tr : SimpleGraph ι} {Adm : ι → ℕ → Finset (Cube m) → Prop} {cap : ι → ℕ}
    (hrow : RowGood Adm) (hsel : SelProp Tr Adm cap) {A : Finset ι} (hA : Grown Tr A) :
    SpliceClaim Tr Adm cap A := by
  induction hA with
  | single a => exact splice_single Tr cap hrow a
  | step _ ha hb hab ih => exact splice_step hrow hsel ih ha hb hab

/-- A connected interface graph grows to all rows. -/
theorem grown_univ {Tr : SimpleGraph ι} (hTr : Tr.Connected) : Grown Tr univ := by
  classical
  obtain ⟨a₀⟩ := hTr.nonempty
  haveI : Nonempty ι := ⟨a₀⟩
  -- every grown set either is everything or extends
  have key : ∀ n, ∀ A : Finset ι, Grown Tr A → A.card + n = Fintype.card ι → Grown Tr univ := by
    intro n
    induction n with
    | zero =>
      intro A hA hc
      have : A = univ := eq_univ_of_card A (by simpa using hc)
      rwa [this] at hA
    | succ n ih =>
      intro A hA hc
      have hne : A ≠ univ := by
        intro h; rw [h, card_univ] at hc; omega
      obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
        by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
      -- a boundary edge
      obtain ⟨x, hx⟩ : A.Nonempty := by
        cases hA with
        | single a => exact ⟨a, mem_singleton_self a⟩
        | step _ _ _ _ => exact ⟨_, mem_insert_self _ _⟩
      obtain ⟨p⟩ := hTr.preconnected x b
      have : ∃ u v, u ∈ A ∧ v ∉ A ∧ Tr.Adj u v := by
        clear ih hc hne
        induction p with
        | nil => exact absurd hx hb
        | @cons u v w' huw p' ihp =>
          by_cases hv : v ∈ A
          · exact ihp hb hv
          · exact ⟨u, v, hx, hv, huw⟩
      obtain ⟨u, v, hu, hv, huv⟩ := this
      exact ih _ (Grown.step hA hu hv huv) (by rw [card_insert_of_notMem hv]; omega)
  exact key (Fintype.card ι - 1) {a₀} (Grown.single a₀) (by
    rw [card_singleton]; have := Fintype.card_pos (α := ι); omega)

open Classical in
/-- **Lemma 10 for a connected interface graph** (for instance a finite tree):
if each row's capacity is at least its interface degree, the row host with
admissible initial faults is pairing-Hamiltonian. -/
theorem lemma10_tree {Tr : SimpleGraph ι} {Adm : ι → ℕ → Finset (Cube m) → Prop}
    {cap : ι → ℕ} (hrow : RowGood Adm) (hsel : SelProp Tr Adm cap) (hTr : Tr.Connected)
    (hcap : ∀ c, (univ.filter fun d => Tr.Adj c d).card ≤ cap c)
    (F : ι → Finset (Cube m)) (hF : ∀ c, Adm c 0 (F c)) (P : SimpleGraph (ι × Cube m))
    (hP : IsPairingOn (liveSet F univ) P) :
    ∃ C, IsCompanionOn (rowHost Tr m) (liveSet F univ) P C :=
  lemma10 hrow hsel (grown_univ hTr) F (fun _ => 0) hF (fun c _ => by simpa using hcap c) P hP

end X1362
