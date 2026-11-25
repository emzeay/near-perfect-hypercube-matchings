import X1362.Fourier

/-!
# Lemma 8, part 1: the pointwise derivative bound

`packet-transport.md` l. 31–40. Write the noise operator as an average
against the product kernel `K_ρ(x, y) = ∏_j (1 + ρ s_j)/2`, where
`s_j = (-1)^{x_j + y_j}`. Then `D_i T_ρ f(x)` is the coefficient of `f`
against the `i`th normalized sign, times `ρ/√(1-ρ²)`. Bessel gives
`Σ_i (D_i T_ρ f(x))² ≤ ρ²/(1-ρ²)` when `|f| ≤ 1`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- The noise kernel. -/
noncomputable def nkernel (ρ : ℝ) (x y : Cube d) : ℝ :=
  ∏ j, (1 + ρ * (sgn (x j) * sgn (y j))) / 2

lemma nkernel_eq (ρ : ℝ) (x y : Cube d) :
    nkernel ρ x y = (∑ I : Finset (Fin d), ρ ^ I.card * (walsh I x * walsh I y)) / 2 ^ d := by
  classical
  unfold nkernel
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [← powerset_univ, prod_one_add]
  apply sum_congr rfl; intro I _
  unfold walsh
  rw [prod_mul_distrib, prod_mul_distrib, prod_const]

lemma noise_eq_kernel (ρ : ℝ) (f : Cube d → ℝ) (x : Cube d) :
    noise ρ f x = ∑ y, nkernel ρ x y * f y := by
  classical
  unfold noise fhat expect
  simp only [nkernel_eq]
  simp only [sum_div, sum_mul, mul_sum, div_mul_eq_mul_div]
  rw [sum_comm]
  apply sum_congr rfl; intro y _
  apply sum_congr rfl; intro I _
  ring

/-- The agreement sign `s_j = (-1)^{x_j + y_j}`. -/
def agr (x y : Cube d) (j : Fin d) : ℝ := sgn (x j) * sgn (y j)

lemma agr_cases (x y : Cube d) (j : Fin d) : agr x y j = 1 ∨ agr x y j = -1 := by
  unfold agr sgn; cases x j <;> cases y j <;> simp

lemma agr_flip (x y : Cube d) (i : Fin d) : agr (flip i x) y i = - agr x y i := by
  unfold agr; rw [flip_apply_self]; cases x i <;> cases y i <;> simp [sgn]

lemma agr_flip_ne (x y : Cube d) {i j : Fin d} (h : j ≠ i) : agr (flip i x) y j = agr x y j := by
  unfold agr; rw [flip_apply_ne h]

/-- **The kernel derivative**: `D_i T_ρ f(x) = Σ_y K(x,y) f(y) ρ s_i/(1+ρ s_i)`. -/
lemma cderiv_noise (ρ : ℝ) (hρ : |ρ| < 1) (f : Cube d → ℝ) (i : Fin d) (x : Cube d) :
    cderiv i (noise ρ f) x =
      ∑ y, nkernel ρ x y * f y * (ρ * agr x y i / (1 + ρ * agr x y i)) := by
  classical
  unfold cderiv
  rw [noise_eq_kernel, noise_eq_kernel, ← sum_sub_distrib, sum_div]
  apply sum_congr rfl; intro y _
  unfold nkernel
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i, (1 + ρ * (sgn (flip i x j) * sgn (y j))) / 2 =
      ∏ j ∈ univ.erase i, (1 + ρ * (sgn (x j) * sgn (y j))) / 2 := by
    apply prod_congr rfl; intro j hj
    rw [flip_apply_ne (ne_of_mem_erase hj)]
  rw [hrest]
  have h1 := agr_flip x y i
  unfold agr at h1 ⊢
  rw [h1]
  have hpos : 0 < 1 + ρ * (sgn (x i) * sgn (y i)) := by
    rcases agr_cases x y i with h | h <;> unfold agr at h <;> rw [h] <;>
      [linarith [neg_abs_le ρ]; linarith [le_abs_self ρ]]
  generalize sgn (x i) * sgn (y i) = t at *
  generalize ∏ j ∈ univ.erase i, (1 + ρ * (sgn (x j) * sgn (y j))) / 2 = A
  field_simp
  ring

/-- The normalized sign `ζ_i = (s_i - ρ)/√(1-ρ²)`. -/
noncomputable def nsign (ρ : ℝ) (x y : Cube d) (i : Fin d) : ℝ := (agr x y i - ρ) / √(1 - ρ ^ 2)

lemma ratio_eq_nsign (ρ : ℝ) (hρ : |ρ| < 1) (x y : Cube d) (i : Fin d) :
    ρ * agr x y i / (1 + ρ * agr x y i) = ρ / √(1 - ρ ^ 2) * nsign ρ x y i := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
    linarith
  have hr := Real.sq_sqrt hρ2.le
  have hr0 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr hρ2
  have h1 : 0 < 1 + ρ := by linarith [neg_abs_le ρ]
  have h2 : 0 < 1 - ρ := by linarith [le_abs_self ρ]
  unfold nsign
  rw [div_mul_div_comm, Real.mul_self_sqrt hρ2.le]
  have e : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
  rw [e]
  rcases agr_cases x y i with h | h <;> rw [h]
  · rw [show 1 + ρ * 1 = 1 + ρ by ring]; field_simp
  · rw [show 1 + ρ * -1 = 1 - ρ by ring]; field_simp; ring

/-! ## Orthonormality and Bessel -/

/-- Bessel's inequality for a weighted orthonormal family. -/
lemma bessel {Y ι : Type*} [Fintype Y] [Fintype ι] [DecidableEq ι] (w f : Y → ℝ) (ζ : ι → Y → ℝ)
    (hw : ∀ y, 0 ≤ w y) (hon : ∀ i j, ∑ y, w y * ζ i y * ζ j y = if i = j then 1 else 0) :
    ∑ i, (∑ y, w y * f y * ζ i y) ^ 2 ≤ ∑ y, w y * f y ^ 2 := by
  set c : ι → ℝ := fun i => ∑ y, w y * f y * ζ i y
  have h0 : 0 ≤ ∑ y, w y * (f y - ∑ i, c i * ζ i y) ^ 2 :=
    sum_nonneg fun y _ => mul_nonneg (hw y) (sq_nonneg _)
  have hexp : ∑ y, w y * (f y - ∑ i, c i * ζ i y) ^ 2 =
      ∑ y, w y * f y ^ 2 - 2 * ∑ i, c i * c i +
        ∑ i, ∑ j, c i * c j * ∑ y, w y * ζ i y * ζ j y := by
    have : ∀ y, w y * (f y - ∑ i, c i * ζ i y) ^ 2 = w y * f y ^ 2 -
        2 * ∑ i, c i * (w y * f y * ζ i y) +
        ∑ i, ∑ j, c i * c j * (w y * ζ i y * ζ j y) := by
      intro y
      rw [sub_sq, sq (∑ i, c i * ζ i y), sum_mul_sum, mul_add, mul_sub]
      congr 1
      · congr 1
        simp only [mul_sum]; apply sum_congr rfl; intro i _; ring
      · simp only [mul_sum]
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _; ring
    simp_rw [this, sum_add_distrib, sum_sub_distrib]
    congr 1
    · congr 1
      rw [← mul_sum, sum_comm]; congr 1; apply sum_congr rfl; intro i _
      rw [← mul_sum]
    · rw [sum_comm]; apply sum_congr rfl; intro i _
      rw [sum_comm]; apply sum_congr rfl; intro j _
      rw [← mul_sum]
  simp_rw [hon, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at hexp
  have : ∑ i, (∑ y, w y * f y * ζ i y) ^ 2 = ∑ i, c i * c i := by
    apply sum_congr rfl; intro i _; rw [sq]
  rw [this]
  linarith

/-- The per-coordinate weight. -/
noncomputable def cw (ρ : ℝ) (a b : Bool) : ℝ := (1 + ρ * (sgn a * sgn b)) / 2

/-- The per-coordinate normalized sign. -/
noncomputable def cz (ρ : ℝ) (a b : Bool) : ℝ := (sgn a * sgn b - ρ) / √(1 - ρ ^ 2)

lemma coord_sums (ρ : ℝ) (hρ : |ρ| < 1) (a : Bool) :
    ∑ b, cw ρ a b = 1 ∧ ∑ b, cw ρ a b * cz ρ a b = 0 ∧
      ∑ b, cw ρ a b * cz ρ a b * cz ρ a b = 1 := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
    linarith
  have hr := Real.mul_self_sqrt hρ2.le
  have hr0 : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hρ2).ne'
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Fintype.sum_bool, cw, cz] <;> cases a <;> simp [sgn] <;>
    field_simp <;> nlinarith [hr]

lemma nkernel_prod (ρ : ℝ) (x y : Cube d) : nkernel ρ x y = ∏ k, cw ρ (x k) (y k) := rfl

lemma nsign_eq (ρ : ℝ) (x y : Cube d) (i : Fin d) : nsign ρ x y i = cz ρ (x i) (y i) := rfl

/-- Orthonormality of the normalized signs under the noise kernel. -/
lemma nsign_orthonormal (ρ : ℝ) (hρ : |ρ| < 1) (x : Cube d) (i j : Fin d) :
    ∑ y, nkernel ρ x y * nsign ρ x y i * nsign ρ x y j = if i = j then 1 else 0 := by
  classical
  have hform : ∀ y : Cube d, nkernel ρ x y * nsign ρ x y i * nsign ρ x y j =
      ∏ k, (cw ρ (x k) (y k) * (if k = i then cz ρ (x k) (y k) else 1) *
        (if k = j then cz ρ (x k) (y k) else 1)) := by
    intro y
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq', if_pos (mem_univ _),
      if_pos (mem_univ _)]
    rfl
  simp_rw [hform]
  rw [← Fintype.prod_sum (fun k b => cw ρ (x k) b * (if k = i then cz ρ (x k) b else 1) *
    (if k = j then cz ρ (x k) b else 1))]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    apply prod_eq_one; intro k _
    by_cases hk : k = i
    · subst hk; simp only [ite_true]; exact (coord_sums ρ hρ (x k)).2.2
    · simp only [hk, ite_false, mul_one]; exact (coord_sums ρ hρ (x k)).1
  · rw [if_neg hij]
    apply prod_eq_zero (mem_univ i)
    simp only [ite_true, hij, ite_false, mul_one]
    exact (coord_sums ρ hρ (x i)).2.1

lemma nkernel_nonneg (ρ : ℝ) (hρ : |ρ| < 1) (x y : Cube d) : 0 ≤ nkernel ρ x y := by
  apply prod_nonneg; intro k _
  have := agr_cases x y k
  unfold agr at this
  rcases this with h | h <;> rw [h] <;> [linarith [neg_abs_le ρ]; linarith [le_abs_self ρ]]

lemma sum_nkernel (ρ : ℝ) (hρ : |ρ| < 1) (x : Cube d) : ∑ y, nkernel ρ x y = 1 := by
  simp_rw [nkernel_prod]
  rw [← Fintype.prod_sum (fun k b => cw ρ (x k) b)]
  exact prod_eq_one fun k _ => (coord_sums ρ hρ (x k)).1

/-- **The pointwise bound** (l. 38–40): for `|f| ≤ 1`,
`Σ_i (D_i T_ρ f(x))² ≤ ρ²/(1-ρ²)`. -/
theorem sum_sq_cderiv_noise_le (ρ : ℝ) (hρ : |ρ| < 1) (f : Cube d → ℝ) (hf : ∀ y, |f y| ≤ 1)
    (x : Cube d) : ∑ i, cderiv i (noise ρ f) x ^ 2 ≤ ρ ^ 2 / (1 - ρ ^ 2) := by
  classical
  have hρ2 : 0 < 1 - ρ ^ 2 := by
    have : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
    linarith
  have hc : ∀ i, cderiv i (noise ρ f) x =
      ρ / √(1 - ρ ^ 2) * ∑ y, nkernel ρ x y * f y * nsign ρ x y i := by
    intro i
    rw [cderiv_noise ρ hρ, mul_sum]
    apply sum_congr rfl; intro y _
    rw [ratio_eq_nsign ρ hρ]; ring
  have hB := bessel (nkernel ρ x) f (fun i y => nsign ρ x y i) (nkernel_nonneg ρ hρ x)
    (nsign_orthonormal ρ hρ x)
  have hf2 : ∑ y, nkernel ρ x y * f y ^ 2 ≤ 1 := by
    calc ∑ y, nkernel ρ x y * f y ^ 2 ≤ ∑ y, nkernel ρ x y := by
          apply sum_le_sum; intro y _
          have : f y ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hf y, abs_nonneg (f y)]
          nlinarith [nkernel_nonneg ρ hρ x y]
      _ = 1 := sum_nkernel ρ hρ x
  simp_rw [hc, mul_pow, ← mul_sum]
  rw [div_pow, Real.sq_sqrt hρ2.le]
  have hcoef : 0 ≤ ρ ^ 2 / (1 - ρ ^ 2) := div_nonneg (sq_nonneg _) hρ2.le
  calc ρ ^ 2 / (1 - ρ ^ 2) * ∑ i, (∑ y, nkernel ρ x y * f y * nsign ρ x y i) ^ 2
      ≤ ρ ^ 2 / (1 - ρ ^ 2) * 1 := mul_le_mul_of_nonneg_left (hB.trans hf2) hcoef
    _ = ρ ^ 2 / (1 - ρ ^ 2) := mul_one _

end X1362
