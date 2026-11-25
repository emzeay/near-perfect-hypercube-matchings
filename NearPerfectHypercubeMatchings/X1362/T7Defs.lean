import X1362.SignedPhase
import X1362.CubeSplit

/-!
# Theorem 7, sufficiency: original pairs, heavy directions, rows

`sparse-signed-completion.md` l. 64–82.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

/-- `P` pairs the original copies of the labels `u` and `v` (an original pair). -/
def origAdj (P : SimpleGraph (SignedVert H A)) (u v : Cube n) : Prop :=
  ∃ (hu : u ∉ A) (hv : v ∉ A), P.Adj (origV u hu) (origV v hv)

lemma origAdj_symm {P : SimpleGraph (SignedVert H A)} {u v : Cube n} (h : origAdj P u v) :
    origAdj P v u := by
  obtain ⟨hu, hv, h⟩ := h; exact ⟨hv, hu, h.symm⟩

lemma origAdj_unique {P : SimpleGraph (SignedVert H A)} (hP : IsPairing P) {u v w : Cube n}
    (h₁ : origAdj P u v) (h₂ : origAdj P u w) : v = w := by
  obtain ⟨hu, hv, h₁⟩ := h₁
  obtain ⟨hu', hw, h₂⟩ := h₂
  have := hP.unique h₁ h₂
  simpa [origV] using this

open Classical in
/-- The original `P` edges of direction `j`, counted by their end with `j`-th bit
`false`. -/
noncomputable def dirCount (P : SimpleGraph (SignedVert H A)) (j : Fin n) : ℕ :=
  (univ.filter fun u : Cube n => u j = false ∧ origAdj P u (flip j u)).card

/-- A direction is heavy (l. 64–65) if at least `2^n / 16` original cube edges of
that direction are pairs of `P`. -/
def Heavy (P : SimpleGraph (SignedVert H A)) (j : Fin n) : Prop := 2 ^ n ≤ 16 * dirCount P j

open Classical in
/-- **At most eight heavy directions** (l. 66). -/
theorem card_heavy_le (P : SimpleGraph (SignedVert H A)) (hP : IsPairing P) :
    (univ.filter fun j : Fin n => Heavy P j).card ≤ 8 := by
  by_contra hc
  push Not at hc
  -- the pairs `(u, j)` counted by `dirCount`
  set Pr := (univ : Finset (Cube n × Fin n)).filter fun p => p.1 p.2 = false ∧
    origAdj P p.1 (flip p.2 p.1)
  have hPr : ∑ j, dirCount P j = Pr.card := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Cube n × Fin n => p.2) (t := univ)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro j _
    unfold dirCount
    apply card_nbij' (fun u => (u, j)) (fun p => p.1)
    · intro u hu
      have hu' := (mem_filter.mp (mem_coe.mp hu)).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu'⟩, rfl⟩)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp (mem_coe.mp hp)
      have := (mem_filter.mp hp1).2
      rw [hp2] at this
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, this⟩)
    · intro u _; rfl
    · intro p hp
      obtain ⟨-, hp2⟩ := mem_filter.mp (mem_coe.mp hp)
      simp only; rw [← hp2]
  -- each label is counted at most once, and its partner not at all
  have hinj : Pr.card * 2 ≤ 2 ^ n := by
    have hdisj : Disjoint (Pr.image Prod.fst) (Pr.image fun p => flip p.2 p.1) := by
      rw [Finset.disjoint_left]
      intro u hu hu'
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
      obtain ⟨p', hp', hpp'⟩ := mem_image.mp hu'
      simp only [Pr, mem_filter, mem_univ, true_and] at hp hp'
      -- `p.1 = flip p'.2 p'.1` is paired with both `flip p.2 p.1` and `p'.1`
      have h1 := hp.2
      have h2 : origAdj P p.1 p'.1 := by
        rw [← hpp']; exact origAdj_symm hp'.2
      have h3 := origAdj_unique hP h1 h2
      -- so `p.2 = p'.2` and the `p'.2`-bit of `p.1` is both `false` and `true`
      have hj : p.2 = p'.2 := by
        by_contra hne
        have h := congrFun hpp' p.2
        rw [← h3, flip_apply_ne hne, flip_apply_self, hp.1] at h
        simp at h
      have := hp.1; rw [← hpp', hj, flip_apply_self, hp'.1] at this; simp at this
    have hi1 : (Pr.image Prod.fst).card = Pr.card := by
      apply card_image_of_injOn
      intro p hp p' hp' h
      simp only [Pr, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
      have h1 := hp.2; rw [show p.1 = p'.1 from h] at h1
      have := origAdj_unique hP h1 hp'.2
      have hj : p.2 = p'.2 := by
        by_contra hne
        have h := congrFun this p.2
        simp [flip_apply_self, flip_apply_ne hne] at h
      exact Prod.ext h hj
    have hi2 : (Pr.image fun p => flip p.2 p.1).card = Pr.card := by
      apply card_image_of_injOn
      intro p hp p' hp' h
      simp only [Pr, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp hp'
      have h1 := origAdj_symm hp.2; have h2 := origAdj_symm hp'.2
      simp only at h
      rw [h] at h1
      have := origAdj_unique hP h1 h2
      have hj : p.2 = p'.2 := by
        by_contra hne
        have h' := congrFun h p.2
        rw [this] at h'
        simp [flip_apply_self, flip_apply_ne hne] at h'
      exact Prod.ext this hj
    have := card_le_univ ((Pr.image Prod.fst) ∪ (Pr.image fun p => flip p.2 p.1))
    rw [card_union_of_disjoint hdisj, hi1, hi2, ← card_univ, card_cube] at this
    omega
  -- nine heavy directions are too many
  have hsum : 9 * 2 ^ n ≤ 16 * ∑ j, dirCount P j := by
    calc 9 * 2 ^ n ≤ (univ.filter fun j : Fin n => Heavy P j).card * 2 ^ n :=
          Nat.mul_le_mul_right _ hc
      _ = ∑ j ∈ univ.filter (fun j : Fin n => Heavy P j), 2 ^ n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ univ.filter (fun j : Fin n => Heavy P j), 16 * dirCount P j :=
          sum_le_sum fun j hj => (mem_filter.mp hj).2
      _ ≤ ∑ j, 16 * dirCount P j := sum_le_sum_of_subset (filter_subset _ _)
      _ = 16 * ∑ j, dirCount P j := by rw [mul_sum]
  rw [hPr] at hsum
  have : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

/-! ## Rows relative to a set of base coordinates -/

open Classical in
/-- The row of `t` for the base `S`: labels agreeing with `t` on `S`. -/
noncomputable def rowOf (S : Finset (Fin n)) (t : Cube n) : Finset (Cube n) :=
  univ.filter fun y => ∀ i ∈ S, y i = t i

lemma mem_rowOf {S : Finset (Fin n)} {t y : Cube n} : y ∈ rowOf S t ↔ ∀ i ∈ S, y i = t i := by
  classical simp [rowOf]

lemma rowOf_anti {S S' : Finset (Fin n)} (h : S ⊆ S') (t : Cube n) : rowOf S' t ⊆ rowOf S t := by
  intro y hy; rw [mem_rowOf] at hy ⊢; exact fun i hi => hy i (h hi)

end X1362
