import Mathlib

/-!
# Asymptotic numerics

Elementary eventual inequalities used to discharge the numerical hypotheses
at the end: a power beats a smaller power times a logarithm
(**`pow_log_le_pow`**).
-/

namespace X1362

open Real

/-- `log x ≤ x^s / s`. -/
lemma log_le_rpow_div' {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) : log x ≤ x ^ s / s :=
  Real.log_le_rpow_div hx hs

/-- **A power beats a smaller power times a logarithm**: for `a < b`, `C > 0`, `c ≥ 1`,
eventually `C n^a log(c + n) ≤ n^b`. -/
theorem pow_log_le_pow {a b C c : ℝ} (hab : a < b) (hC : 0 < C) (hc : 1 ≤ c) (ha : 0 ≤ a) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C * (n : ℝ) ^ a * log (c + n) ≤ (n : ℝ) ^ b := by
  set s := (b - a) / 2 with hsdef
  have hs : 0 < s := by rw [hsdef]; linarith
  -- `log (c + n) ≤ (c + n)^s / s ≤ (2n)^s / s` once `n ≥ c`
  -- and `C (2n)^s / s ≤ n^{2s} / 1` once `n` is large
  have hK : 0 < C * 2 ^ s / s := by positivity
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ, (C * 2 ^ s / s) ^ (1 / s) + c ≤ N1 := exists_nat_ge _
  refine ⟨N1 + 1, fun n hn => ?_⟩
  have hn1 : (N1 : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) ≤ (C * 2 ^ s / s) ^ (1 / s) := by positivity
    linarith
  have hcn : c ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (C * 2 ^ s / s) ^ (1 / s) := by positivity
    linarith
  have hlog : log (c + n) ≤ (2 * n) ^ s / s := by
    calc log (c + n) ≤ (c + n) ^ s / s := Real.log_le_rpow_div (by linarith) hs
      _ ≤ (2 * n) ^ s / s := by
          apply div_le_div_of_nonneg_right _ hs.le
          exact Real.rpow_le_rpow (by linarith) (by linarith) hs.le
  have hbig : C * 2 ^ s / s ≤ (n : ℝ) ^ s := by
    have h1 : (C * 2 ^ s / s) ^ (1 / s) ≤ (n : ℝ) := by
      have : (0 : ℝ) ≤ c := by linarith
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 hs.le
    rwa [← Real.rpow_mul hK.le, one_div_mul_cancel hs.ne', Real.rpow_one] at h2
  have e1 : (2 * (n : ℝ)) ^ s = 2 ^ s * (n : ℝ) ^ s := Real.mul_rpow (by norm_num) hnpos.le
  have e2 : (n : ℝ) ^ b = (n : ℝ) ^ a * (n : ℝ) ^ s * (n : ℝ) ^ s := by
    rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; congr 1; rw [hsdef]; ring
  rw [e2]
  have hna : 0 ≤ (n : ℝ) ^ a := by positivity
  have hns : 0 ≤ (n : ℝ) ^ s := by positivity
  calc C * (n : ℝ) ^ a * log (c + n) ≤ C * (n : ℝ) ^ a * ((2 * n) ^ s / s) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (n : ℝ) ^ a * (C * 2 ^ s / s) * (n : ℝ) ^ s := by rw [e1]; ring
    _ ≤ (n : ℝ) ^ a * (n : ℝ) ^ s * (n : ℝ) ^ s := by
        apply mul_le_mul_of_nonneg_right _ hns
        exact mul_le_mul_of_nonneg_left hbig hna

end X1362
