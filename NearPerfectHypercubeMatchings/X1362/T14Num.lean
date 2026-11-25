import X1362.NumAsym
import X1362.T14Glue

/-!
# The numerical hypotheses of Theorem 14

For `0 < ε ≤ 1/16`, all large `n`, `d = n - 1` and `1 ≤ k ≤ 2^{n - n^{1-ε}}`,
`D = d - log₂ k` satisfies `n^{1-ε}/2 ≤ D ≤ d`, `D² ≥ 2000 d R0 + 200 d`,
`D² ≥ 30000 d R7 + 3000 d` and `log₂(64 d k) ≤ d - D/2` (**`t14_num`**).
-/

namespace X1362

open Real

/-- `√d · √(√d · √L) ≤ d^{3/4} L` for `L ≥ 1`. -/
lemma Rbound {d L : ℝ} (hd : 0 ≤ d) (hL : 1 ≤ L) : √d * √(√d * √L) ≤ d ^ ((3 : ℝ) / 4) * L := by
  have hsL : √L ≤ L := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have h1 : √(√d * √L) ≤ √(√d * L) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsL (Real.sqrt_nonneg _))
  have h2 : √(√d * L) = √(√d) * √L := Real.sqrt_mul (Real.sqrt_nonneg _) L
  have h3 : √(√d) * √L ≤ √(√d) * L := mul_le_mul_of_nonneg_left hsL (Real.sqrt_nonneg _)
  have e : √d * √(√d) = d ^ ((3 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hd, ← Real.rpow_add' hd (by norm_num)]
    norm_num
  calc √d * √(√d * √L) ≤ √d * (√(√d) * L) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2 ▸ h3)) (Real.sqrt_nonneg _)
    _ = d ^ ((3 : ℝ) / 4) * L := by rw [← mul_assoc, e]

set_option maxHeartbeats 1000000 in
/-- **The numerics of Theorem 14.** -/
theorem t14_num {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 16) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (1 - ε)) →
      (n : ℝ) ^ (1 - ε) / 2 ≤ ((n - 1 : ℕ) : ℝ) - logb 2 k ∧
      ((n - 1 : ℕ) : ℝ) - logb 2 k ≤ ((n - 1 : ℕ) : ℝ) ∧
      2000 * ((n - 1 : ℕ) : ℝ) * ErasedChart.R0 (n - 1) + 200 * ((n - 1 : ℕ) : ℝ) ≤ (((n - 1 : ℕ) : ℝ) - logb 2 k) ^ 2 ∧
      30000 * ((n - 1 : ℕ) : ℝ) * R7 (n - 1) + 3000 * ((n - 1 : ℕ) : ℝ) ≤ (((n - 1 : ℕ) : ℝ) - logb 2 k) ^ 2 ∧
      logb 2 (64 * ((n - 1 : ℕ) : ℝ) * k) ≤ ((n - 1 : ℕ) : ℝ) - (((n - 1 : ℕ) : ℝ) - logb 2 k) / 2 := by
  obtain ⟨N1, hN1⟩ := pow_log_le_pow (a := 7 / 4) (b := 15 / 8) (C := 4 * 70400) (c := 7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨N2, hN2⟩ := pow_log_le_pow (a := 0) (b := 15 / 16) (C := 4 * 8 / log 2) (c := 1)
    (by norm_num) (by have := log_pos (by norm_num : (1 : ℝ) < 2); positivity) le_rfl le_rfl
  refine ⟨max (max N1 N2) 16, fun n hn k hk1 hk => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hnpos : (0 : ℝ) < n := by linarith
  have hd : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set d : ℝ := ((n - 1 : ℕ) : ℝ) with hdd
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  -- `log₂ k ≤ n - n^{1-ε}`
  have hlk : logb 2 k ≤ n - (n : ℝ) ^ (1 - ε) := by
    have := logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hk
    rwa [logb_rpow (by norm_num) (by norm_num)] at this
  have hlk0 : 0 ≤ logb 2 k := logb_nonneg (by norm_num) hkr
  -- `n^{1-ε} ≥ 4`
  have hp : (n : ℝ) ^ (1 - ε) ≥ (n : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hsq : (n : ℝ) ^ ((1 : ℝ) / 2) ≥ 4 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  set D := d - logb 2 k with hD
  have hDlow : (n : ℝ) ^ (1 - ε) / 2 ≤ D := by rw [hD]; linarith [hd]
  have hDd : D ≤ d := by rw [hD]; linarith
  -- `D² ≥ n^{15/8}/4`
  have hD2 : (n : ℝ) ^ ((15 : ℝ) / 8) / 4 ≤ D ^ 2 := by
    have h1 : (n : ℝ) ^ ((15 : ℝ) / 8) ≤ ((n : ℝ) ^ (1 - ε)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h2 : 0 ≤ (n : ℝ) ^ (1 - ε) / 2 := by positivity
    nlinarith [pow_le_pow_left₀ h2 hDlow 2]
  -- the logarithms
  have hL5 : 1 ≤ log ((5 + 2 * (n - 1) : ℕ) : ℝ) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have : (5 : ℝ) ≤ ((5 + 2 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ 5 + 2 * (n - 1))
    linarith
  have hL7 : 1 ≤ log ((7 + 2 * (n - 1) : ℕ) : ℝ) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    have : (7 : ℝ) ≤ ((7 + 2 * (n - 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 7 ≤ 7 + 2 * (n - 1))
    linarith
  have hLle : log ((7 + 2 * (n - 1) : ℕ) : ℝ) ≤ 2 * log (7 + n) := by
    rw [← log_rpow (by positivity)]
    apply log_le_log (by positivity)
    have : ((7 + 2 * (n - 1) : ℕ) : ℝ) ≤ 7 + 2 * n := by push_cast [Nat.cast_sub (by omega : 1 ≤ n)]; linarith
    calc _ ≤ 7 + 2 * (n : ℝ) := this
      _ ≤ (7 + n) ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
  have hL57 : log ((5 + 2 * (n - 1) : ℕ) : ℝ) ≤ log ((7 + 2 * (n - 1) : ℕ) : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (by omega : 5 + 2 * (n - 1) ≤ 7 + 2 * (n - 1)))
  have hd0 : 0 ≤ d := by rw [hdd]; positivity
  have hdn : d ≤ n := by linarith [hd]
  have hd34 : d ^ ((3 : ℝ) / 4) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hd0 hdn (by norm_num)
  have hR0 : d * ErasedChart.R0 (n - 1) ≤ (n : ℝ) ^ ((7 : ℝ) / 4) * (2 * log (7 + n)) := by
    unfold ErasedChart.R0
    have := Rbound hd0 hL5
    rw [← hdd]
    have e : (n : ℝ) ^ ((7 : ℝ) / 4) = n * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [show (7 : ℝ) / 4 = 1 + 3 / 4 by norm_num, Real.rpow_add hnpos, Real.rpow_one]
    rw [e]
    have hlpos : 0 ≤ log ((5 + 2 * (n - 1) : ℕ) : ℝ) := by linarith
    calc d * (√d * √(√d * √(log ((5 + 2 * (n - 1) : ℕ) : ℝ))))
        ≤ d * (d ^ ((3 : ℝ) / 4) * log ((5 + 2 * (n - 1) : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left this hd0
      _ ≤ n * ((n : ℝ) ^ ((3 : ℝ) / 4) * (2 * log (7 + n))) := by
          apply mul_le_mul hdn _ (by positivity) hnpos.le
          exact mul_le_mul hd34 (by linarith) hlpos (by positivity)
      _ = n * (n : ℝ) ^ ((3 : ℝ) / 4) * (2 * log (7 + n)) := by ring
  have hR7 : d * R7 (n - 1) ≤ (n : ℝ) ^ ((7 : ℝ) / 4) * (2 * log (7 + n)) := by
    unfold R7
    have := Rbound hd0 hL7
    rw [← hdd]
    have e : (n : ℝ) ^ ((7 : ℝ) / 4) = n * (n : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [show (7 : ℝ) / 4 = 1 + 3 / 4 by norm_num, Real.rpow_add hnpos, Real.rpow_one]
    rw [e]
    have hlpos : 0 ≤ log ((7 + 2 * (n - 1) : ℕ) : ℝ) := by linarith
    calc d * (√d * √(√d * √(log ((7 + 2 * (n - 1) : ℕ) : ℝ))))
        ≤ d * (d ^ ((3 : ℝ) / 4) * log ((7 + 2 * (n - 1) : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left this hd0
      _ ≤ n * ((n : ℝ) ^ ((3 : ℝ) / 4) * (2 * log (7 + n))) := by
          apply mul_le_mul hdn _ (by positivity) hnpos.le
          exact mul_le_mul hd34 hLle hlpos (by positivity)
      _ = n * (n : ℝ) ^ ((3 : ℝ) / 4) * (2 * log (7 + n)) := by ring
  -- `d ≤ n^{7/4} log(7+n)`
  have hlog7 : 1 ≤ log (7 + (n : ℝ)) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : exp 1 < 3 := lt_trans exp_one_lt_d9 (by norm_num)
    linarith
  have hn74 : (n : ℝ) ≤ (n : ℝ) ^ ((7 : ℝ) / 4) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hdlin : d ≤ (n : ℝ) ^ ((7 : ℝ) / 4) * log (7 + n) := by
    have := mul_le_mul hn74 hlog7 (by norm_num) (by positivity); linarith
  have hmain := hN1 n hnN1
  have hpos74 : 0 ≤ (n : ℝ) ^ ((7 : ℝ) / 4) * log (7 + n) := by positivity
  refine ⟨hDlow, hDd, ?_, ?_, ?_⟩
  · have : 2000 * d * ErasedChart.R0 (n - 1) + 200 * d ≤ 70400 * ((n : ℝ) ^ ((7 : ℝ) / 4) * log (7 + n)) := by
      nlinarith
    nlinarith
  · have : 30000 * d * R7 (n - 1) + 3000 * d ≤ 70400 * ((n : ℝ) ^ ((7 : ℝ) / 4) * log (7 + n)) := by
      nlinarith
    nlinarith
  · -- `log₂(64 d k) = 6 + log₂ d + log₂ k ≤ d - D/2`
    have hd1 : (1 : ℝ) ≤ d := by linarith [hd]
    have hsplit : logb 2 (64 * d * k) = 6 + logb 2 d + logb 2 k := by
      rw [logb_mul (by positivity) (by positivity), logb_mul (by norm_num) (by positivity)]
      rw [show (64 : ℝ) = 2 ^ (6 : ℝ) by norm_num, logb_rpow (by norm_num) (by norm_num)]
    rw [hsplit]
    have hld : logb 2 d ≤ log (1 + n) / log 2 := by
      unfold logb; apply div_le_div_of_nonneg_right _ hl2.le
      exact log_le_log (by linarith) (by linarith)
    have h6 : 6 ≤ 6 * (log (1 + n) / log 2) := by
      have : log 2 ≤ log (1 + n) := log_le_log (by norm_num) (by linarith)
      rw [le_mul_iff_one_le_right (by norm_num), le_div_iff₀ hl2]; linarith
    have hN := hN2 n hnN2
    rw [Real.rpow_zero, mul_one] at hN
    have h15 : (n : ℝ) ^ ((15 : ℝ) / 16) ≤ (n : ℝ) ^ (1 - ε) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have : 4 * 8 / log 2 * log (1 + n) = 32 * (log (1 + n) / log 2) := by ring
    linarith

end X1362
