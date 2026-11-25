import X1362.T14Num
import X1362.RN1

/-!
# Survivor numerics, V: the regime and elementary bounds

For `0 < ε ≤ 1/400` and large `n`, `δ = n^{-ε}` satisfies `δ ≤ ε / 10^100`, `1 ≤ n δ^400`,
`log n ≤ 1/(ε δ)` and `n^{1-ε} = n δ` (**`sn_regime`**). Every numeric condition of the
survivor theorem is reduced to these facts. Elementary bounds: `exp(-2x) ≤ 1 - x` on `[0, 1/2]`
(**`exp_neg_two_le`**), `C(M, k) ρ^k ≤ (e M ρ / k)^k` (**`choose_mul_pow_le`**), and
`n δ^j ≥ 10^100/(εδ)` for `j ≤ 398` (**`sn_big`**).
-/

set_option maxRecDepth 100000

namespace X1362

open Real

/-- The regime. -/
theorem sn_regime {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 400) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      0 < (n : ℝ) ^ (-ε) ∧ (n : ℝ) ^ (-ε) ≤ ε / 10 ^ 100 ∧ 1 ≤ (n : ℝ) * ((n : ℝ) ^ (-ε)) ^ 400 ∧
      log n ≤ 1 / (ε * (n : ℝ) ^ (-ε)) ∧ (n : ℝ) ^ (1 - ε) = n * (n : ℝ) ^ (-ε) := by
  obtain ⟨N1, hN1⟩ := eventually_rpow_ge hε0 (10 ^ 100 / ε)
  refine ⟨max N1 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hM := hN1 n (le_trans (le_max_left _ _) hn)
  have hδ : (n : ℝ) ^ (-ε) = 1 / (n : ℝ) ^ ε := by rw [Real.rpow_neg hnpos.le, one_div]
  have hpos : 0 < (n : ℝ) ^ ε := by positivity
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · rw [hδ, div_le_div_iff₀ hpos (by norm_num)]
    have := (div_le_iff₀ hε0).mp hM
    linarith
  · have e : ((n : ℝ) ^ (-ε)) ^ 400 = (n : ℝ) ^ (-(400 * ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; congr 1; push_cast; ring
    rw [e]
    have : (n : ℝ) * (n : ℝ) ^ (-(400 * ε)) = (n : ℝ) ^ (1 - 400 * ε) := by
      rw [sub_eq_add_neg, Real.rpow_add hnpos, Real.rpow_one]
    rw [this]
    exact Real.one_le_rpow hn1 (by linarith)
  · have h := Real.log_le_rpow_div hnpos.le hε0
    rw [hδ]
    have : 1 / (ε * (1 / (n : ℝ) ^ ε)) = (n : ℝ) ^ ε / ε := by field_simp
    rw [this]; exact h
  · rw [sub_eq_add_neg, Real.rpow_add hnpos, Real.rpow_one]

/-- `exp(-2x) ≤ 1 - x` for `0 ≤ x ≤ 1/2`. -/
lemma exp_neg_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + 2 * x ≤ exp (2 * x) := by linarith [add_one_le_exp (2 * x)]
  have h2 : exp (-(2 * x)) * exp (2 * x) = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp (-(2 * x)) := exp_pos _
  nlinarith

/-- `(1 - 2p)^D ≥ exp(-4 p D)` for `0 ≤ 4p ≤ 1`. -/
lemma exp_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (D : ℕ) :
    exp (-(4 * p * D)) ≤ (1 - 2 * p) ^ D := by
  have h := exp_neg_two_le (x := 2 * p) (by linarith) (by linarith)
  calc exp (-(4 * p * D)) = exp (-(2 * (2 * p))) ^ D := by
        rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 - 2 * p) ^ D := pow_le_pow_left₀ (exp_pos _).le h D

/-- `C(M, k) ρ^k ≤ (e M ρ / k)^k`. -/
lemma choose_mul_pow_le (M k : ℕ) (hk : 0 < k) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((M.choose k : ℕ) : ℝ) * ρ ^ k ≤ (exp 1 * M * ρ / k) ^ k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : ((M.choose k : ℕ) : ℝ) ≤ (M : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k M
  have h2 : (k : ℝ) ^ k / k.factorial ≤ exp k := Real.pow_div_factorial_le_exp (k : ℝ) hkr.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have h3 : (1 : ℝ) / k.factorial ≤ exp k / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2; linarith
  have hek : exp (k : ℝ) = exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  calc ((M.choose k : ℕ) : ℝ) * ρ ^ k ≤ (M : ℝ) ^ k / k.factorial * ρ ^ k :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (M : ℝ) ^ k * ρ ^ k * (1 / k.factorial) := by ring
    _ ≤ (M : ℝ) ^ k * ρ ^ k * (exp k / (k : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (exp 1 * M * ρ / k) ^ k := by
        rw [hek, div_pow, mul_pow, mul_pow]; field_simp

/-- `n δ^j ≥ 10^100/(εδ)` for `j ≤ 398`. -/
lemma sn_big {N δ ε : ℝ} (hδ0 : 0 < δ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδs : δ ≤ ε / 10 ^ 100)
    (hNδ : 1 ≤ N * δ ^ 400) (j : ℕ) (hj : j ≤ 398) : 10 ^ 100 / (ε * δ) ≤ N * δ ^ j := by
  have hδ1 : δ ≤ 1 := hδs.trans (by rw [div_le_one (by norm_num)]; linarith)
  have hsplit : δ ^ 400 = δ ^ j * δ ^ (400 - j) := by rw [← pow_add]; congr 1; omega
  have hle : δ ^ (400 - j) ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0.le hδ1 (by omega)
  have h1 : 1 ≤ N * δ ^ j * δ ^ 2 := by
    have : 0 ≤ N * δ ^ j := by
      by_contra h; push Not at h
      have : N * δ ^ 400 = N * δ ^ j * δ ^ (400 - j) := by rw [hsplit]; ring
      nlinarith [pow_pos hδ0 (400 - j)]
    calc (1 : ℝ) ≤ N * δ ^ 400 := hNδ
      _ = N * δ ^ j * δ ^ (400 - j) := by rw [hsplit]; ring
      _ ≤ N * δ ^ j * δ ^ 2 := mul_le_mul_of_nonneg_left hle this
  have h2 : 10 ^ 100 * δ ≤ ε := by rw [le_div_iff₀ (by norm_num)] at hδs; linarith
  rw [div_le_iff₀ (by positivity)]
  have : 10 ^ 100 * δ * δ ≤ ε * δ := by nlinarith
  nlinarith [pow_two δ]

end X1362
