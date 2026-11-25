import X1362.SR8

/-!
# The finish-side regime, part 1: the asymptotic base facts

In the regime `δ = n^{-ε}` (`0 < ε ≤ 1/100`), **`regime_base`** collects the eventual
inequalities from which all the numerical hypotheses of `finishReady_of_survReady_num` and
`finishReady_of_survReady_weak_num` follow by elementary arithmetic (`RX2.lean`):
`δ ≤ 1/2`, `2 ≤ Cm log₂(1/δ)`, `Cm log₂(1/δ) + 2 ≤ δ⁻¹`, `48 nδ^24 ≤ δn`, `48 δ⁻¹ ≤ δn`,
`48 ≤ δn`, `2 nδ^30 ≤ nδ^24`, `16 ≤ nδ^24`, `16 nδ^250 ≤ nδ^24`,
`K₀ n^{B₀+1} ≤ 2^{δn/8}`, `2 ≤ n`.
-/

namespace X1362

open Real

/-- `δ^k n = n^{1 - kε}`. -/
lemma delta_pow_mul {ε : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) (k : ℕ) :
    ((n : ℝ) ^ (-ε)) ^ k * n = (n : ℝ) ^ (1 - k * ε) := by
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add_one hn.ne']
  congr 1; ring

/-- Eventually `M · n^a ≤ n^b` for `a < b`. -/
lemma eventually_rpow_mul_le {a b : ℝ} (hab : a < b) (M : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → M * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  obtain ⟨N1, hN1⟩ := eventually_rpow_ge (sub_pos.mpr hab) M
  refine ⟨max N1 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h := hN1 n (le_trans (le_max_left _ _) hn)
  have e : (n : ℝ) ^ b = (n : ℝ) ^ (b - a) * (n : ℝ) ^ a := by
    rw [← Real.rpow_add hnpos]; congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- **The asymptotic base facts of the finish-side regime.** -/
theorem regime_base {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) {Cm : ℝ} (hCm : 0 < Cm) {B₀ : ℝ}
    (hB₀ : 0 ≤ B₀) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let δ := (n : ℝ) ^ (-ε)
      0 < δ ∧ δ ≤ 1 / 2 ∧ 2 ≤ Cm * logb 2 (1 / δ) ∧ Cm * logb 2 (1 / δ) + 2 ≤ δ⁻¹ ∧
      48 * (n * δ ^ 24) ≤ δ * n ∧ 48 * δ⁻¹ ≤ δ * n ∧ 48 ≤ δ * n ∧
      2 * (n * δ ^ 30) ≤ n * δ ^ 24 ∧ 16 ≤ n * δ ^ 24 ∧ 16 * (n * δ ^ 250) ≤ n * δ ^ 24 ∧
      K₀ * (n : ℝ) ^ (B₀ + 1) ≤ (2 : ℝ) ^ (δ * n / 8) ∧ 2 ≤ (n : ℝ) := by
  -- the thresholds
  obtain ⟨N1, h1⟩ := eventually_rpow_ge hε0 2
  obtain ⟨N2, h2⟩ := pow_log_le_pow (a := 0) (b := ε) (C := Cm * ε / log 2 + 2) (c := 1) hε0
    (by have : 0 < log 2 := log_pos (by norm_num); positivity) le_rfl le_rfl
  obtain ⟨N3, h3⟩ := eventually_rpow_mul_le (a := 1 - 24 * ε) (b := 1 - ε) (by linarith) 48
  obtain ⟨N4, h4⟩ := eventually_rpow_mul_le (a := ε) (b := 1 - ε) (by linarith) 48
  obtain ⟨N5, h5⟩ := eventually_rpow_mul_le (a := 0) (b := 1 - ε) (by linarith) 48
  obtain ⟨N6, h6⟩ := eventually_rpow_mul_le (a := 1 - 30 * ε) (b := 1 - 24 * ε) (by linarith) 2
  obtain ⟨N7, h7⟩ := eventually_rpow_mul_le (a := 0) (b := 1 - 24 * ε) (by linarith) 16
  obtain ⟨N8, h8⟩ := eventually_rpow_mul_le (a := 1 - 250 * ε) (b := 1 - 24 * ε) (by linarith) 16
  obtain ⟨N9, h9⟩ := eventually_pow_le_two_rpow (ε := ε) (by linarith) (C := K₀) (A := B₀ + 1)
    (β := 1 / 8) hK₀ (by linarith) (by norm_num)
  obtain ⟨N10, h10⟩ : ∃ N10 : ℕ, (2 : ℝ) ^ (2 / (Cm * ε)) ≤ N10 := exists_nat_ge _
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) (max (max N7 N8) (max N9 (max N10 3)))),
    fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨⟨hn1, hn2⟩, hn3, hn4⟩, ⟨hn5, hn6⟩, ⟨hn7, hn8⟩, hn9, hn10, hn11⟩ := hn
  intro δ
  have hN3 : (3 : ℝ) ≤ n := by exact_mod_cast hn11
  have hnpos : (0 : ℝ) < n := by linarith
  have hδpos : 0 < δ := by positivity
  have hδinv : δ⁻¹ = (n : ℝ) ^ ε := by simp only [δ]; rw [Real.rpow_neg hnpos.le, inv_inv]
  have hXe : δ * n = (n : ℝ) ^ (1 - ε) := by
    have := delta_pow_mul (ε := ε) hnpos 1
    simpa using this
  have hY : (n : ℝ) * δ ^ 24 = (n : ℝ) ^ (1 - 24 * ε) := by
    rw [mul_comm]; exact_mod_cast delta_pow_mul (ε := ε) hnpos 24
  have hY30 : (n : ℝ) * δ ^ 30 = (n : ℝ) ^ (1 - 30 * ε) := by
    rw [mul_comm]; exact_mod_cast delta_pow_mul (ε := ε) hnpos 30
  have hY250 : (n : ℝ) * δ ^ 250 = (n : ℝ) ^ (1 - 250 * ε) := by
    rw [mul_comm]; exact_mod_cast delta_pow_mul (ε := ε) hnpos 250
  have hlogb : logb 2 (1 / δ) = ε * (log n / log 2) := by
    rw [one_div, hδinv, logb, Real.log_rpow hnpos]; ring
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨hδpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by linarith⟩
  · -- `δ ≤ 1/2`
    have := h1 n hn1
    rw [← hδinv] at this
    rw [show (1 : ℝ) / 2 = 2⁻¹ by norm_num]
    calc δ = (δ⁻¹)⁻¹ := (inv_inv δ).symm
      _ ≤ 2⁻¹ := inv_anti₀ (by norm_num) this
  · -- `2 ≤ Cm log₂(1/δ)`
    rw [hlogb]
    have hN10 : (2 : ℝ) ^ (2 / (Cm * ε)) ≤ n := h10.trans (by exact_mod_cast hn10)
    have hl : 2 / (Cm * ε) ≤ log n / log 2 := by
      rw [le_div_iff₀ hl2]
      have := Real.log_le_log (by positivity) hN10
      rw [Real.log_rpow (by norm_num)] at this
      exact this
    have hCe : 0 < Cm * ε := by positivity
    calc (2 : ℝ) = Cm * ε * (2 / (Cm * ε)) := by field_simp
      _ ≤ Cm * ε * (log n / log 2) := mul_le_mul_of_nonneg_left hl hCe.le
      _ = Cm * (ε * (log n / log 2)) := by ring
  · -- `Cm log₂(1/δ) + 2 ≤ δ⁻¹`
    rw [hlogb, hδinv]
    have hh2 := h2 n hn2
    rw [Real.rpow_zero, mul_one] at hh2
    have hlog1 : log n ≤ log (1 + n) := Real.log_le_log hnpos (by linarith)
    have hlog2 : 1 ≤ log (1 + n) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := exp_one_lt_d9; linarith
    have hln0 : 0 ≤ log n := Real.log_nonneg (by linarith)
    have e : Cm * (ε * (log n / log 2)) = Cm * ε / log 2 * log n := by field_simp
    rw [e]
    have hc0 : 0 ≤ Cm * ε / log 2 := by positivity
    have hm := mul_le_mul_of_nonneg_left hlog1 hc0
    linarith
  · rw [hY, hXe]; have := h3 n hn3; linarith
  · rw [hδinv, hXe]; have := h4 n hn4; linarith
  · rw [hXe]; have := h5 n hn5; rw [Real.rpow_zero, mul_one] at this; linarith
  · rw [hY30, hY]; exact h6 n hn6
  · rw [hY]; have := h7 n hn7; rw [Real.rpow_zero, mul_one] at this; linarith
  · rw [hY250, hY]; exact h8 n hn8
  · rw [hXe, show (n : ℝ) ^ (1 - ε) / 8 = 1 / 8 * (n : ℝ) ^ (1 - ε) by ring]
    exact h9 n hn9

end X1362
