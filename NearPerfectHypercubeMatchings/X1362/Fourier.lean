import X1362.CubeTools

/-!
# Fourier analysis on the cube

Infrastructure for the separator lemma (`packet-transport.md`, Lemma 8). It
covers Walsh characters, Fourier coefficients under the uniform measure,
inversion and Parseval.
-/

namespace X1362

open Finset

variable {d : ℕ}

/-- The sign `(-1)^b`. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The Walsh character `χ_I(x) = ∏_{i ∈ I} (-1)^{x_i}`. -/
def walsh (I : Finset (Fin d)) (x : Cube d) : ℝ := ∏ i ∈ I, sgn (x i)

/-- Expectation under the uniform measure. -/
noncomputable def expect (f : Cube d → ℝ) : ℝ := (∑ x, f x) / 2 ^ d

/-- The Fourier coefficient `f̂(I) = E[f χ_I]`. -/
noncomputable def fhat (f : Cube d → ℝ) (I : Finset (Fin d)) : ℝ := expect fun x => f x * walsh I x

lemma sum_sgn : ∑ b : Bool, sgn b = 0 := by simp [sgn]

/-- `Σ_x χ_K(x) = 2^d [K = ∅]`. -/
lemma sum_walsh (K : Finset (Fin d)) : ∑ x : Cube d, walsh K x = if K = ∅ then 2 ^ d else 0 := by
  classical
  have : ∀ x : Cube d, walsh K x = ∏ i, (if i ∈ K then sgn (x i) else 1) := by
    intro x; unfold walsh; rw [prod_ite_mem, univ_inter]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun i b => if i ∈ K then sgn b else 1)]
  split_ifs with hK
  · subst hK; simp
  · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr hK
    apply prod_eq_zero (mem_univ i)
    simp [hi, sgn]

lemma walsh_eq_prod_univ (K : Finset (Fin d)) (x : Cube d) :
    walsh K x = ∏ i, (if i ∈ K then sgn (x i) else 1) := by
  classical
  unfold walsh; rw [prod_ite_mem, univ_inter]

lemma walsh_mul (I J : Finset (Fin d)) (x : Cube d) :
    walsh I x * walsh J x = walsh (symmDiff I J) x := by
  classical
  rw [walsh_eq_prod_univ, walsh_eq_prod_univ, walsh_eq_prod_univ, ← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [hI, hJ, Finset.mem_symmDiff]

lemma walsh_sq (I : Finset (Fin d)) (x : Cube d) : walsh I x * walsh I x = 1 := by
  rw [walsh_mul, symmDiff_self]; simp [walsh]

/-- **Orthonormality** of the Walsh characters. -/
lemma expect_walsh_mul (I J : Finset (Fin d)) :
    expect (fun x => walsh I x * walsh J x) = if I = J then 1 else 0 := by
  unfold expect
  simp_rw [walsh_mul]
  rw [sum_walsh]
  by_cases h : I = J
  · subst h; simp
  · have : symmDiff I J ≠ ∅ := by
      intro h'; exact h (symmDiff_eq_bot.mp h')
    simp [this, h]

/-- `Σ_I χ_I(x) χ_I(y) = 2^d [x = y]`. -/
lemma sum_walsh_walsh (x y : Cube d) :
    ∑ I : Finset (Fin d), walsh I x * walsh I y = if x = y then 2 ^ d else 0 := by
  classical
  have : ∀ I : Finset (Fin d), walsh I x * walsh I y = ∏ i ∈ I, (sgn (x i) * sgn (y i)) := by
    intro I; unfold walsh; rw [prod_mul_distrib]
  simp_rw [this]
  rw [← powerset_univ, ← prod_one_add]
  split_ifs with h
  · subst h; simp; norm_num
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    apply prod_eq_zero (mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [sgn]

/-- **Fourier inversion.** -/
theorem fourier_inversion (f : Cube d → ℝ) (x : Cube d) :
    f x = ∑ I : Finset (Fin d), fhat f I * walsh I x := by
  classical
  unfold fhat expect
  simp_rw [div_mul_eq_mul_div, sum_mul]
  rw [← sum_div, sum_comm]
  simp_rw [mul_assoc, ← mul_sum, sum_walsh_walsh]
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq' univ x (fun y => f y * 2 ^ d)]
  simp only [mem_univ, ite_true]
  have : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp

/-- **Parseval.** -/
theorem parseval (f g : Cube d → ℝ) :
    expect (fun x => f x * g x) = ∑ I : Finset (Fin d), fhat f I * fhat g I := by
  classical
  have hg : ∀ x, g x = ∑ J : Finset (Fin d), fhat g J * walsh J x := fourier_inversion g
  conv_lhs => rw [show (fun x => f x * g x) = fun x => ∑ J, fhat g J * (f x * walsh J x) by
    funext x; rw [hg x, mul_sum]; apply sum_congr rfl; intro J _; ring]
  unfold expect
  rw [sum_comm, sum_div]
  apply sum_congr rfl; intro J _
  rw [← mul_sum, mul_div_assoc, mul_comm]
  rfl

/-! ## Derivatives and the noise operator -/

/-- `D_i f(x) = (f(x) - f(x^i))/2`. -/
noncomputable def cderiv (i : Fin d) (f : Cube d → ℝ) (x : Cube d) : ℝ := (f x - f (flip i x)) / 2

/-- The noise operator with correlation `ρ`, defined spectrally. -/
noncomputable def noise (ρ : ℝ) (f : Cube d → ℝ) (x : Cube d) : ℝ :=
  ∑ I : Finset (Fin d), ρ ^ I.card * fhat f I * walsh I x

lemma walsh_flip (I : Finset (Fin d)) (i : Fin d) (x : Cube d) :
    walsh I (flip i x) = (if i ∈ I then -1 else 1) * walsh I x := by
  classical
  unfold walsh
  by_cases hi : i ∈ I
  · rw [← mul_prod_erase I _ hi, ← mul_prod_erase I _ hi, if_pos hi, flip_apply_self]
    rw [prod_congr rfl (fun k hk => by rw [flip_apply_ne (ne_of_mem_erase hk)])]
    cases x i <;> simp [sgn]
  · rw [if_neg hi, one_mul]
    apply prod_congr rfl; intro k hk
    rw [flip_apply_ne (by rintro rfl; exact hi hk)]

/-- The coefficients of a Walsh expansion. -/
lemma fhat_expansion (c : Finset (Fin d) → ℝ) (I : Finset (Fin d)) :
    fhat (fun x => ∑ J, c J * walsh J x) I = c I := by
  classical
  unfold fhat expect
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← mul_sum]
  have : ∀ J, ∑ x : Cube d, walsh J x * walsh I x = if J = I then 2 ^ d else 0 := by
    intro J
    have := expect_walsh_mul J I
    unfold expect at this
    have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
    split_ifs at this ⊢ <;> field_simp at this <;> linarith
  simp_rw [this, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  field_simp

lemma fhat_noise (ρ : ℝ) (f : Cube d → ℝ) (I : Finset (Fin d)) :
    fhat (noise ρ f) I = ρ ^ I.card * fhat f I :=
  fhat_expansion (fun J => ρ ^ J.card * fhat f J) I

lemma fhat_cderiv (i : Fin d) (f : Cube d → ℝ) (I : Finset (Fin d)) :
    fhat (cderiv i f) I = if i ∈ I then fhat f I else 0 := by
  classical
  have hexp : cderiv i f = fun x => ∑ J, (if i ∈ J then fhat f J else 0) * walsh J x := by
    funext x
    unfold cderiv
    rw [fourier_inversion f x, fourier_inversion f (flip i x), ← sum_sub_distrib, sum_div]
    apply sum_congr rfl; intro J _
    rw [walsh_flip]
    split_ifs <;> ring
  rw [hexp, fhat_expansion]

lemma fhat_empty (f : Cube d → ℝ) : fhat f ∅ = expect f := by
  simp [fhat, walsh]

/-- The variance. -/
noncomputable def var (f : Cube d → ℝ) : ℝ := expect (fun x => f x * f x) - expect f ^ 2

/-- **Spectral variance**: `Var f = Σ_{I ≠ ∅} f̂(I)²`. -/
theorem var_eq (f : Cube d → ℝ) :
    var f = ∑ I ∈ univ.erase (∅ : Finset (Fin d)), fhat f I ^ 2 := by
  unfold var
  rw [parseval, ← add_sum_erase _ _ (mem_univ ∅), fhat_empty]
  simp_rw [sq]; ring

/-- **Spectral energy** of the noisy derivatives:
`Σ_i E[D_i f · D_i T_ρ f] = Σ_I |I| ρ^{|I|} f̂(I)²`. -/
theorem sum_cderiv_noise (ρ : ℝ) (f : Cube d → ℝ) :
    ∑ i : Fin d, expect (fun x => cderiv i f x * cderiv i (noise ρ f) x) =
      ∑ I : Finset (Fin d), (I.card : ℝ) * ρ ^ I.card * fhat f I ^ 2 := by
  classical
  simp_rw [parseval, fhat_cderiv, fhat_noise]
  rw [sum_comm]
  apply sum_congr rfl; intro I _
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_ite_mem, univ_inter]
  rw [sum_congr rfl (fun i hi => if_pos hi), sum_const, nsmul_eq_mul]
  ring

end X1362
