import X1362.T7Columns

/-!
# Theorem 7, preparation: row sizes and saturation conflicts

`sparse-signed-completion.md` l. 126–143.  A row of the temporary base `T`
has `2^{n-|T|}` labels, each global parity class half of them.  A parity class
saturated across one direction cannot be nearly saturated across another
(conflict at an endpoint), and cannot meet a nearly full internal half-layer
on a different direction.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

lemma card_rowOf (T : Finset (Fin n)) (t : Cube n) :
    (rowOf T t).card = 2 ^ (n - T.card) := by
  classical
  have h : (rowOf T t).card = (univ : Finset (Cube Tᶜ.card)).card := by
    apply card_nbij' (bufProj T) (fun b => assemble T (baseProj T t, b))
    · intro y _; exact mem_coe.mpr (mem_univ _)
    · intro b _
      rw [mem_coe, mem_rowOf]
      intro i hi
      simp only [assemble, dite_cond_eq_true (eq_true hi), baseProj, Equiv.apply_symm_apply]
    · intro y hy
      have hy := mem_rowOf.mp (mem_coe.mp hy)
      funext i
      simp only [assemble, baseProj, bufProj]
      split_ifs with h
      · simp [hy i h]
      · simp
    · intro b _
      have := (splitEquiv T).right_inv (baseProj T t, b)
      simp only [splitEquiv, Prod.mk.injEq] at this
      exact this.2
  rw [h, card_cube, card_compl, Fintype.card_fin]

lemma flip_mem_rowOf {T : Finset (Fin n)} {t y : Cube n} {k : Fin n} (hk : k ∉ T)
    (hy : y ∈ rowOf T t) : flip k y ∈ rowOf T t := by
  rw [mem_rowOf] at hy ⊢
  intro i hi
  rw [flip_apply_ne (by rintro rfl; exact hk hi)]; exact hy i hi

open Classical in
/-- Each global parity class of a row with a buffer direction is half of it. -/
lemma card_rowClass {T : Finset (Fin n)} (t : Cube n) {k : Fin n} (hk : k ∉ T) (p : Bool) :
    2 * ((rowOf T t).filter fun y => (IsEven y ↔ p = true)).card = 2 ^ (n - T.card) := by
  have hsym : ((rowOf T t).filter fun y => (IsEven y ↔ p = true)).card =
      ((rowOf T t).filter fun y => ¬ (IsEven y ↔ p = true)).card := by
    apply card_eq_of_flip k
    · intro y hy; obtain ⟨h1, h2⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨flip_mem_rowOf hk h1, by rw [isEven_flip]; tauto⟩
    · intro y hy; obtain ⟨h1, h2⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨flip_mem_rowOf hk h1, by rw [isEven_flip]; tauto⟩
  have := card_filter_add_card_filter_not (s := rowOf T t) (fun y => (IsEven y ↔ p = true))
  rw [card_rowOf] at this
  omega

open Classical in
/-- An internal half-layer of a row covers a quarter of the row. -/
lemma card_rowHalf {T : Finset (Fin n)} (t : Cube n) {k k' : Fin n} (hk : k ∉ T) (hk' : k' ∉ T)
    (hkk : k ≠ k') (e : Bool) :
    4 * ((rowOf T t).filter fun y => y k = false ∧ (IsEven y ↔ e = true)).card =
      2 ^ (n - T.card) := by
  set R := (rowOf T t).filter fun y => y k = false
  have hR : 2 * R.card = 2 ^ (n - T.card) := by
    have hsym : R.card = ((rowOf T t).filter fun y => ¬ y k = false).card := by
      apply card_eq_of_flip k
      · intro y hy; obtain ⟨h1, h2⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨flip_mem_rowOf hk h1, by simp [flip_apply_self, h2]⟩
      · intro y hy; obtain ⟨h1, h2⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨flip_mem_rowOf hk h1, by simp [flip_apply_self] at h2 ⊢; exact h2⟩
    have hsplit : R.card + ((rowOf T t).filter fun y => ¬ y k = false).card = (rowOf T t).card :=
      card_filter_add_card_filter_not _
    rw [card_rowOf] at hsplit
    omega
  have hsym : (R.filter fun y => (IsEven y ↔ e = true)).card =
      (R.filter fun y => ¬ (IsEven y ↔ e = true)).card := by
    apply card_eq_of_flip k'
    · intro y hy; obtain ⟨h1, h2⟩ := mem_filter.mp hy; obtain ⟨h3, h4⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨flip_mem_rowOf hk' h3,
        by rw [flip_apply_ne hkk]; exact h4⟩, by rw [isEven_flip]; tauto⟩
    · intro y hy; obtain ⟨h1, h2⟩ := mem_filter.mp hy; obtain ⟨h3, h4⟩ := mem_filter.mp h1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨flip_mem_rowOf hk' h3,
        by rw [flip_apply_ne hkk]; exact h4⟩, by rw [isEven_flip]; tauto⟩
  have := card_filter_add_card_filter_not (s := R) (fun y => (IsEven y ↔ e = true))
  have e1 : (R.filter fun y => (IsEven y ↔ e = true)) =
      (rowOf T t).filter fun y => y k = false ∧ (IsEven y ↔ e = true) := by
    simp only [R, filter_filter]
  rw [e1] at this hsym
  omega

variable {H A : Finset (Cube n)}

open Classical in
/-- **Two saturations on different directions conflict** (l. 134–135). -/
lemma sat_conflict {P : SimpleGraph (SignedVert H A)} (hP : IsPairing P) (C : Finset (Cube n))
    {R : ℕ} (hC : 2 * R < C.card) {k₁ k₂ : Fin n}
    (h₁ : (C.filter fun y => ¬ origAdj P y (flip k₁ y)).card ≤ R)
    (h₂ : (C.filter fun y => ¬ origAdj P y (flip k₂ y)).card ≤ R) : k₁ = k₂ := by
  obtain ⟨y, hy⟩ : ∃ y ∈ C, origAdj P y (flip k₁ y) ∧ origAdj P y (flip k₂ y) := by
    by_contra hc
    push Not at hc
    have hsub : C ⊆ (C.filter fun y => ¬ origAdj P y (flip k₁ y)) ∪
        (C.filter fun y => ¬ origAdj P y (flip k₂ y)) := by
      intro y hy
      by_cases h : origAdj P y (flip k₁ y)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, hc y hy h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hy, h⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    omega
  exact flip_eq_flip_iff.mp (origAdj_unique hP hy.2.1 hy.2.2)

open Classical in
/-- **A saturated class meets a nearly full internal half-layer on a different
direction** (l. 135–137): impossible when the class has more than `4R`
labels. -/
lemma sat_half_conflict {P : SimpleGraph (SignedVert H A)} (hP : IsPairing P)
    {T : Finset (Fin n)} (t : Cube n) {k₁ k₂ k' : Fin n} (hk₂ : k₂ ∉ T) (hk' : k' ∉ T)
    (hkk : k₂ ≠ k') (hk₁₂ : k₁ ≠ k₂) (p e : Bool) {R : ℕ}
    (hsize : 4 * R < ((rowOf T t).filter fun y => (IsEven y ↔ p = true)).card)
    (hsat : (((rowOf T t).filter fun y => (IsEven y ↔ p = true)).filter
      fun y => ¬ origAdj P y (flip k₁ y)).card ≤ R)
    (hhalf : ((rowOf T t).filter fun y => y k₂ = false ∧ (IsEven y ↔ e = true) ∧
      ¬ origAdj P y (flip k₂ y)).card ≤ R) : False := by
  set C := (rowOf T t).filter fun y => (IsEven y ↔ p = true)
  set Hf := (rowOf T t).filter fun y => y k₂ = false ∧ (IsEven y ↔ e = true)
  have hHf : 4 * Hf.card = 2 ^ (n - T.card) := card_rowHalf t hk₂ hk' hkk e
  have hC : 2 * C.card = 2 ^ (n - T.card) := card_rowClass t hk₂ p
  -- the end of parity `p` of each half-layer rung
  let g : Cube n → Cube n := fun z => if (IsEven z ↔ p = true) then z else flip k₂ z
  have hg_mem : ∀ z ∈ Hf, g z ∈ C := by
    intro z hz
    have hz1 := (mem_filter.mp hz).1
    simp only [g]
    split_ifs with h
    · exact mem_filter.mpr ⟨hz1, h⟩
    · exact mem_filter.mpr ⟨flip_mem_rowOf hk₂ hz1, by rw [isEven_flip]; tauto⟩
  have hg_inj : Set.InjOn g Hf := by
    intro z hz w hw hzw
    have hz0 := ((mem_filter.mp hz).2).1
    have hw0 := ((mem_filter.mp hw).2).1
    simp only [g] at hzw
    split_ifs at hzw
    · exact hzw
    · have := congrFun hzw k₂; rw [flip_apply_self, hz0, hw0] at this; simp at this
    · have := congrFun hzw k₂; rw [flip_apply_self, hz0, hw0] at this; simp at this
    · exact flip_injective k₂ hzw
  -- labels of `C` paired along `k₂` within the half-layer
  set Good := (Hf.filter fun z => origAdj P z (flip k₂ z)).image g
  have hGood : Hf.card ≤ Good.card + R := by
    rw [card_image_of_injOn (hg_inj.mono (filter_subset _ _))]
    have hsplit := card_filter_add_card_filter_not (s := Hf) (fun z => origAdj P z (flip k₂ z))
    have : (Hf.filter fun z => ¬ origAdj P z (flip k₂ z)).card ≤ R := by
      refine le_trans (card_le_card ?_) hhalf
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.mp hz
      have hz3 := (mem_filter.mp hz1).1
      have hz45 := (mem_filter.mp hz1).2
      exact mem_filter.mpr ⟨hz3, hz45.1, hz45.2, hz2⟩
    omega
  -- a label of `Good` saturated along `k₁` has partners along both directions
  obtain ⟨y, hyG, hy1⟩ : ∃ y ∈ Good, origAdj P y (flip k₁ y) := by
    by_contra hc
    push Not at hc
    have hsub : Good ⊆ C.filter fun y => ¬ origAdj P y (flip k₁ y) := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨hg_mem z (mem_filter.mp hz).1, hc _ hy⟩
    have := card_le_card hsub
    omega
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hyG
  have hz2 := (mem_filter.mp hz).2
  have hk2 : origAdj P (g z) (flip k₂ (g z)) := by
    simp only [g]; split_ifs
    · exact hz2
    · rw [flip_flip]; exact origAdj_symm hz2
  exact hk₁₂ (flip_eq_flip_iff.mp (origAdj_unique hP hy1 hk2))

end X1362
