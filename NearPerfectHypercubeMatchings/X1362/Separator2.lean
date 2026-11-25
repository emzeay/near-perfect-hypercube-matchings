import X1362.Separator1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lemma 8, part 2: the time integral of the derivative bound

`packet-transport.md` l. 41–43:
`∫₀^R (e^{2t}-1)^{-1/2} dt = arctan √(e^{2R}-1) < π/2`.
-/

namespace X1362

open Real MeasureTheory intervalIntegral Set

/-- `g(t) = (e^{2t}-1)^{-1/2}`. -/
noncomputable def gfun (t : ℝ) : ℝ := 1 / √(exp (2 * t) - 1)

/-- Its antiderivative `arctan √(e^{2t}-1)`. -/
noncomputable def Gfun (t : ℝ) : ℝ := arctan √(exp (2 * t) - 1)

lemma Gfun_zero : Gfun 0 = 0 := by simp [Gfun]

lemma hasDerivAt_Gfun {t : ℝ} (ht : 0 < t) : HasDerivAt Gfun (gfun t) t := by
  have hpos : 0 < exp (2 * t) - 1 := by
    have : 1 < exp (2 * t) := one_lt_exp_iff.mpr (by linarith)
    linarith
  have h1 : HasDerivAt (fun t => exp (2 * t) - 1) (exp (2 * t) * 2) t := by
    have := ((hasDerivAt_id t).const_mul 2).exp
    simpa using this.sub_const 1
  have h2 := h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_arctan (√(exp (2 * t) - 1))).comp t h2
  unfold Gfun gfun
  convert h3 using 1
  · rfl
  have hs := Real.sq_sqrt hpos.le
  have hs0 : 0 < √(exp (2 * t) - 1) := Real.sqrt_pos.mpr hpos
  rw [hs]
  field_simp
  ring

lemma continuous_Gfun : Continuous Gfun := by
  unfold Gfun; fun_prop

lemma gfun_nonneg (t : ℝ) : 0 ≤ gfun t := by
  unfold gfun; positivity

lemma gfun_intervalIntegrable {R : ℝ} (hR : 0 ≤ R) : IntervalIntegrable gfun volume 0 R := by
  apply intervalIntegrable_deriv_of_nonneg (g := Gfun) continuous_Gfun.continuousOn
  · intro x hx
    simp only [min_eq_left hR, max_eq_right hR] at hx
    exact hasDerivAt_Gfun hx.1
  · intro x _; exact gfun_nonneg x

lemma integral_gfun {R : ℝ} (hR : 0 ≤ R) : ∫ t in (0:ℝ)..R, gfun t = Gfun R := by
  rw [integral_eq_sub_of_hasDerivAt_of_le hR continuous_Gfun.continuousOn
    (fun x hx => hasDerivAt_Gfun hx.1) (gfun_intervalIntegrable hR), Gfun_zero, sub_zero]

lemma Gfun_lt (R : ℝ) : Gfun R < π / 2 := arctan_lt_pi_div_two _

lemma Gfun_le_sqrt {R : ℝ} : Gfun R ≤ √(exp (2 * R) - 1) := arctan_le_self (Real.sqrt_nonneg _)

end X1362
