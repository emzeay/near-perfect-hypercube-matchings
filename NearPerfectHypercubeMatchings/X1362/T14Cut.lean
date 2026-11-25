import X1362.T14Net

/-!
# Normalized cuts (Theorem 14, step 2)

`X1362-proof.md` l. 1638–1658, 1890–1918. Normalizing a node cut — removing
the preparatory nodes of covered even labels whose diffuse node is outside,
and adding those of covered odd labels whose diffuse node is inside — keeps
the demand (`dem_normQ`) and does not raise the capacity (`cap_normQ_le`).
For a normalized cut the deficit is at most
`Δ_* = β h' - (1 - β) S_* + b_Ω - 4 e_F / d` (**`norm_deficit_le`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
/-- The normalization of a node cut. -/
noncomputable def normQ (Q : Finset (Lab d × Bool)) : Finset (Lab d × Bool) :=
  (Q.filter fun n => ¬ (n.2 = true ∧ C.Cov n.1 ∧ lpar n.1 = 0 ∧ (n.1, false) ∉ Q)) ∪
    (univ.filter fun n => n.2 = true ∧ C.Act n.1 ∧ C.Cov n.1 ∧ lpar n.1 = 1 ∧ (n.1, false) ∈ Q)

open Classical in
lemma mem_normQ_D (Q : Finset (Lab d × Bool)) (v : Lab d) : (v, false) ∈ C.normQ Q ↔ (v, false) ∈ Q := by
  simp [normQ]

open Classical in
lemma mem_normQ_P (Q : Finset (Lab d × Bool)) (v : Lab d) :
    (v, true) ∈ C.normQ Q ↔ ((v, true) ∈ Q ∧ ¬ (C.Cov v ∧ lpar v = 0 ∧ (v, false) ∉ Q)) ∨
      (C.Act v ∧ C.Cov v ∧ lpar v = 1 ∧ (v, false) ∈ Q) := by
  simp [normQ]

lemma lpar_ne {v : Lab d} : lpar v = 0 → lpar v ≠ 1 := by
  intro h h'; rw [h] at h'; exact absurd h' (by decide)

open Classical in
/-- **Normalization keeps the demand.** -/
theorem dem_normQ (β : ℝ) (Q : Finset (Lab d × Bool)) :
    ∑ n ∈ C.normQ Q, C.ndem β n = ∑ n ∈ Q, C.ndem β n := by
  rw [cut_dem, cut_dem]
  have e1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0 ∧ (v, true) ∈ C.normQ Q) =
      univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0 ∧ (v, true) ∈ Q := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_normQ_P]
    constructor
    · rintro ⟨h1, h2, (⟨h3, -⟩ | ⟨-, -, h4, -⟩)⟩
      · exact ⟨h1, h2, h3⟩
      · exact absurd h4 (lpar_ne h2)
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, Or.inl ⟨h3, fun h => h1.2 h.1⟩⟩
  have e2 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1 ∧ (v, true) ∈ C.normQ Q) =
      univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1 ∧ (v, true) ∈ Q := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_normQ_P]
    constructor
    · rintro ⟨h1, h2, (⟨h3, -⟩ | ⟨-, h4, -⟩)⟩
      · exact ⟨h1, h2, h3⟩
      · exact absurd h4 h1.2
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, Or.inl ⟨h3, fun h => h1.2 h.1⟩⟩
  simp only [mem_normQ_D]
  rw [e1, e2]

open Classical in
/-- **Normalization does not raise the capacity.** -/
theorem cap_normQ_le {β : ℝ} (hβ : β ≤ 1) {pc : Lab d → Lab d → ℝ} (hpc : ∀ x y, 0 ≤ pc x y)
    (Q : Finset (Lab d × Bool)) :
    ∑ u ∈ C.normQ Q, ∑ w ∈ (C.normQ Q)ᶜ, C.ncap β pc u w ≤ ∑ u ∈ Q, ∑ w ∈ Qᶜ, C.ncap β pc u w := by
  rw [cut_cap, cut_cap]
  simp only [mem_normQ_D]
  have e1 : (univ.filter fun x : Lab d => C.Act x ∧ C.Cov x ∧ lpar x = 0 ∧ (x, false) ∈ Q ∧
      (x, true) ∉ C.normQ Q) = univ.filter fun x : Lab d => C.Act x ∧ C.Cov x ∧ lpar x = 0 ∧
      (x, false) ∈ Q ∧ (x, true) ∉ Q := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_normQ_P]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, fun h => h5 (Or.inl ⟨h, fun h' => h'.2.2 h4⟩)⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rintro (⟨h6, -⟩ | ⟨-, -, h6, -⟩)
      · exact h5 h6
      · exact lpar_ne h3 h6
  have e2 : (univ.filter fun y : Lab d => C.Act y ∧ C.Cov y ∧ lpar y = 1 ∧ (y, true) ∈ C.normQ Q ∧
      (y, false) ∉ Q) = univ.filter fun y : Lab d => C.Act y ∧ C.Cov y ∧ lpar y = 1 ∧
      (y, true) ∈ Q ∧ (y, false) ∉ Q := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_normQ_P]
    constructor
    · rintro ⟨h1, h2, h3, (⟨h4, -⟩ | ⟨-, -, -, h4⟩), h5⟩
      · exact ⟨h1, h2, h3, h4, h5⟩
      · exact absurd h4 h5
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, h3, Or.inl ⟨h4, fun h => lpar_ne h.2.1 h3⟩, h5⟩
  rw [e1, e2]
  have hPP : (∑ x : Lab d, ∑ y : Lab d, if C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ (labG d).Adj x y ∧
        ¬ C.M.Adj x y ∧ (x, true) ∈ C.normQ Q ∧ (y, true) ∉ C.normQ Q then pc x y else 0) ≤
      ∑ x : Lab d, ∑ y : Lab d, if C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ (labG d).Adj x y ∧
        ¬ C.M.Adj x y ∧ (x, true) ∈ Q ∧ (y, true) ∉ Q then pc x y else 0 := by
    apply sum_le_sum; intro x _; apply sum_le_sum; intro y _
    by_cases h : C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ (labG d).Adj x y ∧ ¬ C.M.Adj x y ∧
        (x, true) ∈ C.normQ Q ∧ (y, true) ∉ C.normQ Q
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      have hy : lpar y = 1 := by rw [lpar_adj h4, h3]; rfl
      have h6' : (x, true) ∈ Q := by
        rcases (C.mem_normQ_P Q x).mp h6 with ⟨h, -⟩ | ⟨-, -, h, -⟩
        · exact h
        · exact absurd h (lpar_ne h3)
      have h7' : (y, true) ∉ Q := by
        intro hq; apply h7; rw [mem_normQ_P]; left; exact ⟨hq, fun h => lpar_ne h.2.1 hy⟩
      rw [if_pos ⟨h1, h2, h3, h4, h5, h6, h7⟩, if_pos ⟨h1, h2, h3, h4, h5, h6', h7'⟩]
    · rw [if_neg h]; split_ifs <;> first | exact le_rfl | exact hpc x y
  linarith

open Classical in
/-- The label sets of a node cut: diffuse even/odd, preparatory even/odd. -/
noncomputable def cS (Q : Finset (Lab d × Bool)) (side : ZMod 2) (prep : Bool) : Finset (Lab d) :=
  univ.filter fun v => C.Act v ∧ lpar v = side ∧ (v, prep) ∈ Q

open Classical in
lemma card_split_cov (S : Finset (Lab d)) :
    (S.card : ℝ) = (S.filter fun v => C.Cov v).card + (S.filter fun v => ¬ C.Cov v).card := by
  rw [← Nat.cast_add, card_filter_add_card_filter_not]

open Classical in
/-- **The deficit of a normalized cut.** -/
theorem norm_deficit_le {β : ℝ} (hβ : β ≤ 1) {pc : Lab d → Lab d → ℝ} (hpc : ∀ x y, 0 ≤ pc x y)
    (Q : Finset (Lab d × Bool))
    (hnA : ∀ v ∈ C.cS Q 0 true, C.Cov v → v ∈ C.cS Q 0 false)
    (hnY : ∀ v ∈ C.cS Q 1 false, C.Cov v → v ∈ C.cS Q 1 true) :
    ∑ n ∈ Q, C.ndem β n - ∑ u ∈ Q, ∑ w ∈ Qᶜ, C.ncap β pc u w ≤
      β * ((((C.cS Q 0 true).filter fun v => ¬ C.Cov v).card : ℝ) -
        ((C.cS Q 1 true).filter fun v => ¬ C.Cov v).card) -
      (1 - β) * (((C.cS Q 1 true).card : ℝ) - (C.cS Q 0 true).card -
        ((C.cS Q 0 false).filter fun v => ¬ C.Cov v).card + ((C.cS Q 1 false).filter fun v => ¬ C.Cov v).card) +
      β / d * (∑ x ∈ C.cS Q 0 false, (C.rho x : ℝ) - ∑ y ∈ C.cS Q 1 false, (C.rho y : ℝ)) -
      4 / d * ((univ ×ˢ (univ : Finset (Fin d))).filter fun p : Lab d × Fin d =>
          C.Act p.1 ∧ lpar p.1 = 0 ∧ (p.1, false) ∈ Q ∧ C.Act (tgt p) ∧ (tgt p, false) ∉ Q).card := by
  rw [cut_dem, cut_cap]
  set X := C.cS Q 0 false
  set Y := C.cS Q 1 false
  set A := C.cS Q 0 true
  set B := C.cS Q 1 true
  -- the demand pieces
  have hX : ∑ x ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ (v, false) ∈ Q),
      (1 - β + β * C.rho x / d) = (1 - β) * X.card + β / d * ∑ x ∈ X, (C.rho x : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm, mul_sum]
    congr 1; apply sum_congr rfl; intro x _; ring
  have hY : ∑ y ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ (v, false) ∈ Q),
      (1 - β + β * C.rho y / d) = (1 - β) * Y.card + β / d * ∑ y ∈ Y, (C.rho y : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm, mul_sum]
    congr 1; apply sum_congr rfl; intro x _; ring
  have hhA : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0 ∧ (v, true) ∈ Q) =
      A.filter fun v => ¬ C.Cov v := by
    ext v; rw [mem_filter, mem_filter]; simp only [A, cS, ErasedChart.Hole, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3, h4⟩, h2⟩
    · rintro ⟨⟨h1, h3, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
  have hhB : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1 ∧ (v, true) ∈ Q) =
      B.filter fun v => ¬ C.Cov v := by
    ext v; rw [mem_filter, mem_filter]; simp only [B, cS, ErasedChart.Hole, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3, h4⟩, h2⟩
    · rintro ⟨⟨h1, h3, h4⟩, h2⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩
  -- the link pieces
  have hDP : ((univ.filter fun x : Lab d => C.Act x ∧ C.Cov x ∧ lpar x = 0 ∧ (x, false) ∈ Q ∧
      (x, true) ∉ Q).card : ℝ) = (X.filter fun v => C.Cov v).card - (A.filter fun v => C.Cov v).card := by
    have hsub : A.filter (fun v => C.Cov v) ⊆ X.filter fun v => C.Cov v := by
      intro v hv; obtain ⟨h1, h2⟩ := mem_filter.mp hv; exact mem_filter.mpr ⟨hnA v h1 h2, h2⟩
    have e : (univ.filter fun x : Lab d => C.Act x ∧ C.Cov x ∧ lpar x = 0 ∧ (x, false) ∈ Q ∧
        (x, true) ∉ Q) = (X.filter fun v => C.Cov v) \ (A.filter fun v => C.Cov v) := by
      ext v; simp only [X, A, cS, mem_filter, mem_univ, true_and, mem_sdiff]; tauto
    rw [e, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have hPD : ((univ.filter fun y : Lab d => C.Act y ∧ C.Cov y ∧ lpar y = 1 ∧ (y, true) ∈ Q ∧
      (y, false) ∉ Q).card : ℝ) = (B.filter fun v => C.Cov v).card - (Y.filter fun v => C.Cov v).card := by
    have hsub : Y.filter (fun v => C.Cov v) ⊆ B.filter fun v => C.Cov v := by
      intro v hv; obtain ⟨h1, h2⟩ := mem_filter.mp hv; exact mem_filter.mpr ⟨hnY v h1 h2, h2⟩
    have e : (univ.filter fun y : Lab d => C.Act y ∧ C.Cov y ∧ lpar y = 1 ∧ (y, true) ∈ Q ∧
        (y, false) ∉ Q) = (B.filter fun v => C.Cov v) \ (Y.filter fun v => C.Cov v) := by
      ext v; simp only [Y, B, cS, mem_filter, mem_univ, true_and, mem_sdiff]; tauto
    rw [e, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have hPP : 0 ≤ ∑ x : Lab d, ∑ y : Lab d, if C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ (labG d).Adj x y ∧
      ¬ C.M.Adj x y ∧ (x, true) ∈ Q ∧ (y, true) ∉ Q then pc x y else 0 := by
    apply sum_nonneg; intro x _; apply sum_nonneg; intro y _; split_ifs
    · exact hpc x y
    · exact le_rfl
  have cX := C.card_split_cov X
  have cY := C.card_split_cov Y
  have cA := C.card_split_cov A
  have cB := C.card_split_cov B
  rw [hX, hY, hhA, hhB, hDP, hPD]
  nlinarith

end ErasedChart

end X1362
