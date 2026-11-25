import X1362.NumAsym

/-!
# Numerics of the clock opening and the directed finish: asymptotic facts

Elementary eventual inequalities used by `CN5`:
`2^44 m² ≤ 2^m` for `m ≥ 128` (**`pow44_sq_le`**) and
`Q n³ ≤ 2^{√n/4}` for large `n` (**`cube_le_two_rpow`**).
-/

namespace X1362

open Real

lemma pow44_sq_le {m : ℕ} (hm : 128 ≤ m) : 2 ^ 44 * m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc 2 ^ 44 * (k + 1) ^ 2 ≤ 2 ^ 44 * (2 * k ^ 2) := Nat.mul_le_mul_left _ this
      _ = 2 * (2 ^ 44 * k ^ 2) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (k + 1) := by ring

/-- `Q n³ ≤ 2^{n^{1/2}/4}` for all large `n`. -/
lemma cube_le_two_rpow {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → Q * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 2) / 4) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
  obtain ⟨N1, hN1⟩ := pow_log_le_pow (a := 0) (b := 1 / 2) (C := 4 * (Real.log Q + 3) / Real.log 2)
    (c := 1) (by norm_num) (by positivity) le_rfl le_rfl
  refine ⟨max N1 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have h := hN1 n (le_trans (le_max_left _ _) hn)
  rw [Real.rpow_zero, mul_one] at h
  have hlog1 : 1 ≤ Real.log (1 + n) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hlogn : Real.log n ≤ Real.log (1 + n) := Real.log_le_log (by positivity) (by linarith)
  have hlhs : Real.log (Q * (n : ℝ) ^ 3) ≤ Real.log 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) / 4) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 : Real.log Q + 3 * Real.log n ≤ (Real.log Q + 3) * Real.log (1 + n) := by
      push_cast; nlinarith
    have h2 : (Real.log Q + 3) * Real.log (1 + n) ≤ Real.log 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) / 4) := by
      have e : 4 * (Real.log Q + 3) / Real.log 2 * Real.log (1 + n) =
          ((Real.log Q + 3) * Real.log (1 + n)) * 4 / Real.log 2 := by ring
      rw [e, div_le_iff₀ hl2] at h
      linarith
    push_cast at h1 ⊢; linarith
  have hpos : 0 < Q * (n : ℝ) ^ 3 := by
    have : (0 : ℝ) < n := by linarith
    positivity
  calc Q * (n : ℝ) ^ 3 = Real.exp (Real.log (Q * (n : ℝ) ^ 3)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (Real.log 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) / 4)) := Real.exp_le_exp.mpr hlhs
    _ = (2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 2) / 4) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) ((n : ℝ) ^ ((1 : ℝ) / 2) / 4)]

end X1362
