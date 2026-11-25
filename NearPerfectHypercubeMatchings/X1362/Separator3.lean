import X1362.Separator2

/-!
# Lemma 8, part 3: the energy identity and the edge bounds

`packet-transport.md` l. 21–50. For `f = 1_S` the energy
`E(t) = Σ_i ⟨D_i f, D_i T_t f⟩` equals `Σ_I |I| e^{-t|I|} f̂(I)²`, and
`∫₀^R E ≥ (1 - e^{-R}) Var f`. Only edges leaving `S` contribute to `E(t)`.
The edges to `U` are counted at their `U` ends, and the remaining edges to
`T` at their `S` ends.
-/

namespace X1362

open Finset Real MeasureTheory intervalIntegral

variable {d : ℕ}

/-- The indicator of a set of labels. -/
def ind (S : Finset (Cube d)) (x : Cube d) : ℝ := if x ∈ S then 1 else 0

/-- The energy `E(t) = Σ_i ⟨D_i f, D_i T_{e^{-t}} f⟩`. -/
noncomputable def energy (f : Cube d → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin d, expect (fun x => cderiv i f x * cderiv i (noise (exp (-t)) f) x)

lemma energy_eq (f : Cube d → ℝ) (t : ℝ) :
    energy f t = ∑ I : Finset (Fin d), (I.card : ℝ) * fhat f I ^ 2 * exp (-(I.card * t)) := by
  unfold energy
  rw [sum_cderiv_noise]
  apply sum_congr rfl; intro I _
  rw [← Real.exp_nat_mul]; ring_nf

lemma continuous_energy (f : Cube d → ℝ) : Continuous (energy f) := by
  have : energy f = fun t => ∑ I : Finset (Fin d), (I.card : ℝ) * fhat f I ^ 2 *
      exp (-(I.card * t)) := funext (energy_eq f)
  rw [this]; fun_prop

/-- **The time integral of the energy.** -/
lemma integral_energy (f : Cube d → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ t in (0:ℝ)..R, energy f t =
      ∑ I : Finset (Fin d), fhat f I ^ 2 * (1 - exp (-(I.card * R))) := by
  have hF : ∀ t, HasDerivAt (fun t => -∑ I : Finset (Fin d), fhat f I ^ 2 * exp (-(I.card * t)))
      (energy f t) t := by
    intro t
    rw [energy_eq]
    have : ∀ I : Finset (Fin d), HasDerivAt (fun t => fhat f I ^ 2 * exp (-(I.card * t)))
        (fhat f I ^ 2 * (exp (-(I.card * t)) * (-(I.card : ℝ)))) t := by
      intro I
      have h := ((hasDerivAt_id t).const_mul (I.card : ℝ)).neg.exp
      simp only [id, mul_one] at h
      exact h.const_mul _
    have hs := (HasDerivAt.sum (u := univ) fun I _ => this I).neg
    convert hs using 1
    · funext t; simp
    · rw [← sum_neg_distrib]; apply sum_congr rfl; intro I _; ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((continuous_energy f).intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, exp_zero, mul_one]
  rw [sub_neg_eq_add, ← sub_eq_neg_add, ← sum_sub_distrib]
  apply sum_congr rfl; intro I _; ring

/-- `∫₀^R E ≥ (1 - e^{-R}) Var f`. -/
lemma integral_energy_ge (f : Cube d → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (1 - exp (-R)) * var f ≤ ∫ t in (0:ℝ)..R, energy f t := by
  rw [integral_energy f hR, var_eq, mul_sum, ← add_sum_erase _ _ (mem_univ (∅ : Finset (Fin d)))]
  simp only [card_empty, Nat.cast_zero, zero_mul, neg_zero, exp_zero, sub_self, mul_zero,
    zero_add]
  apply sum_le_sum; intro I hI
  have hI1 : (1 : ℝ) ≤ I.card := by
    have : I.Nonempty := nonempty_iff_ne_empty.mpr (ne_of_mem_erase hI)
    exact_mod_cast this.card_pos
  have : exp (-(I.card * R)) ≤ exp (-R) := exp_le_exp.mpr (by nlinarith)
  nlinarith [sq_nonneg (fhat f I)]

/-! ## The edge representation -/

/-- The flip as a permutation. -/
def flipEquiv (i : Fin d) : Cube d ≃ Cube d := ⟨flip i, flip i, flip_flip i, flip_flip i⟩

lemma sum_flip (i : Fin d) (h : Cube d → ℝ) : ∑ x, h (flip i x) = ∑ x, h x :=
  Equiv.sum_comp (flipEquiv i) h

lemma cderiv_flip (i : Fin d) (g : Cube d → ℝ) (x : Cube d) :
    cderiv i g (flip i x) = - cderiv i g x := by
  unfold cderiv; rw [flip_flip]; ring

/-- `Σ_x D_i 1_S(x) D_i g(x) = Σ_x [x ∈ S, x^i ∉ S] D_i g(x)`. -/
lemma sum_cderiv_ind (S : Finset (Cube d)) (i : Fin d) (g : Cube d → ℝ) :
    ∑ x, cderiv i (ind S) x * cderiv i g x =
      ∑ x, (if x ∈ S ∧ flip i x ∉ S then cderiv i g x else 0) := by
  classical
  -- each sum is invariant under the flip
  have key : ∀ x, cderiv i (ind S) x * cderiv i g x =
      (if x ∈ S ∧ flip i x ∉ S then cderiv i g x else 0) / 2 +
      (if flip i x ∈ S ∧ x ∉ S then cderiv i g (flip i x) else 0) / 2 := by
    intro x
    unfold ind cderiv
    by_cases h1 : x ∈ S <;> by_cases h2 : flip i x ∈ S <;> simp [h1, h2, flip_flip] <;> ring
  simp_rw [key, sum_add_distrib]
  have : ∑ x, (if flip i x ∈ S ∧ x ∉ S then cderiv i g (flip i x) else 0) / 2 =
      ∑ x, (if x ∈ S ∧ flip i x ∉ S then cderiv i g x else 0) / 2 := by
    rw [← sum_flip i]; simp only [flip_flip]
  rw [this, ← sum_add_distrib]
  apply sum_congr rfl; intro x _; ring

/-- Cauchy–Schwarz for a sub-sum: `|Σ_{i ∈ J} a_i| ≤ √|J| √(Σ_i a_i²)`. -/
lemma abs_sum_le_sqrt (J : Finset (Fin d)) (a : Fin d → ℝ) :
    |∑ i ∈ J, a i| ≤ √J.card * √(∑ i, a i ^ 2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hcs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℝ)) a
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at hcs
  calc (∑ i ∈ J, a i) ^ 2 ≤ J.card * ∑ i ∈ J, a i ^ 2 := hcs
    _ ≤ J.card * ∑ i, a i ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

lemma rho_ratio (t : ℝ) (ht : 0 < t) :
    √(exp (-t) ^ 2 / (1 - exp (-t) ^ 2)) = gfun t := by
  unfold gfun
  have h1 : exp (-t) ^ 2 = exp (-(2 * t)) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : 0 < exp (2 * t) - 1 := by
    have : 1 < exp (2 * t) := one_lt_exp_iff.mpr (by linarith); linarith
  have : exp (-t) ^ 2 / (1 - exp (-t) ^ 2) = 1 / (exp (2 * t) - 1) := by
    rw [h1, Real.exp_neg]
    have : 0 < exp (2 * t) := exp_pos _
    field_simp
  rw [this, Real.sqrt_div' _ h2.le, Real.sqrt_one]

lemma abs_exp_neg_lt {t : ℝ} (ht : 0 < t) : |exp (-t)| < 1 := by
  rw [abs_of_pos (exp_pos _)]; exact exp_lt_one_iff.mpr (by linarith)

/-- **The local derivative bound**: for `J` a set of directions at `x`,
`|Σ_{i ∈ J} D_i T_t f(x)| ≤ √|J| g(t)` when `|f| ≤ 1`. -/
lemma abs_sum_cderiv_le (f : Cube d → ℝ) (hf : ∀ y, |f y| ≤ 1) {t : ℝ} (ht : 0 < t)
    (x : Cube d) (J : Finset (Fin d)) :
    |∑ i ∈ J, cderiv i (noise (exp (-t)) f) x| ≤ √J.card * gfun t := by
  refine (abs_sum_le_sqrt J _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  rw [← rho_ratio t ht]
  exact Real.sqrt_le_sqrt (sum_sq_cderiv_noise_le _ (abs_exp_neg_lt ht) f hf x)

end X1362
