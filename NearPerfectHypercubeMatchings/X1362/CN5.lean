import X1362.CN2
import X1362.CN3
import X1362.CN4

/-!
# The numerical hypotheses of the clock opening and the directed finish

`X1362-proof.md` l. 3430–3500, `directed-finish.md`, `main-proof.md` l. 30–40.
For every exponent `K ≥ 1` and constants `β, C > 0` there is a buffer constant
`Cm₀` such that for every `Cm ≥ Cm₀` there is `ε₁ > 0` such that for every
`0 < ε ≤ ε₁`, for all large `n`, with `δ = n^{-ε}`: whenever
`Cm log₂(1/δ) ≤ m ≤ Cm log₂(1/δ) + 1`, `d = n - m`, `|U| ≤ 2^{n - δn/2}`,
`a ≤ |U| 2^m`, `g ≥ δ^K n`, `0 < η ≤ δ^{-K}/n`, `δ^K/2^m ≤ ε₀ ≤ 1` and
`δ^K ≤ a₀ ≤ 1`, all numerical hypotheses of `finishReady_of_clock` other than
`havail`, `hsurv`, `hpairs` hold for explicit `L, τ, γ, sc = 2 d |U|, M, K, ρ, Δ,
L_f, Rep, T₀, B`, and `32 pairsDir ≤ β 2^n` gives `hpairs`
(**`clock_finish_numerics`**).
-/

namespace X1362

open Real

/-- Facts on `δ = n^{-ε}` and `X = δ^{-K}`. -/
lemma cn_delta {n : ℕ} (hn1 : (1 : ℝ) ≤ n) {ε : ℝ} (hε : 0 < ε) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ}
    (hδ : δ = (n : ℝ) ^ (-ε)) :
    0 < δ ∧ δ ≤ 1 ∧ (n : ℝ) ^ (1 - ε) = δ * n ∧ (δ ^ K)⁻¹ = (n : ℝ) ^ (ε * K) ∧
      1 ≤ (δ ^ K)⁻¹ * δ ∧ Real.logb 2 (1 / δ) = ε * Real.logb 2 n := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; exact Real.rpow_pos_of_pos hn0 _
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  refine ⟨hδ0, hδ1, ?_, ?_, ?_, ?_⟩
  · rw [show 1 - ε = -ε + 1 by ring, Real.rpow_add hn0, Real.rpow_one, hδ]
  · rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, show -ε * (K : ℝ) = -(ε * K) by ring,
      Real.rpow_neg hn0.le, inv_inv]
  · rw [inv_mul_eq_div, one_le_div (pow_pos hδ0 K)]
    exact pow_le_of_le_one hδ0.le hδ1 (by omega)
  · rw [show 1 / δ = (n : ℝ) ^ ε by rw [hδ, Real.rpow_neg hn0.le, one_div, inv_inv]]
    exact Real.logb_rpow_eq_mul_logb_of_pos hn0

/-- Facts on `m` with `θ log₂ n ≤ m ≤ θ log₂ n + 1`. -/
lemma cn_m {n m : ℕ} (hn1 : (1 : ℝ) ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ16 : θ ≤ 1 / 16)
    (hm1 : θ * Real.logb 2 n ≤ m) (hm2 : (m : ℝ) ≤ θ * Real.logb 2 n + 1) :
    (n : ℝ) ^ θ ≤ 2 ^ m ∧ (2 : ℝ) ^ m ≤ 2 * (n : ℝ) ^ θ ∧ Real.log ((2 : ℝ) ^ m) ≤ Real.log n + 1 ∧
      θ * Real.log n ≤ m ∧ (m : ℝ) + 1 ≤ Real.log n / 8 + 2 := by
  have hn0 : (0 : ℝ) < n := by linarith
  set lam := Real.logb 2 n with hlam
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hl2'' : 1 / 2 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlamlog : lam * Real.log 2 = Real.log n := by
    rw [hlam, Real.logb, div_mul_cancel₀ _ hl2.ne']
  have hlam0 : 0 ≤ lam := Real.logb_nonneg (by norm_num) hn1
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h1 : lam * (1 / 2) ≤ lam * Real.log 2 := mul_le_mul_of_nonneg_left hl2''.le hlam0
  have h2 : lam * Real.log 2 ≤ lam * 1 := mul_le_mul_of_nonneg_left hl2'.le hlam0
  have hθl : θ * lam ≤ 1 / 16 * lam := mul_le_mul_of_nonneg_right hθ16 hlam0
  have hrp : (n : ℝ) ^ θ = (2 : ℝ) ^ (lam * θ) := by
    rw [Real.rpow_mul (by norm_num), hlam, Real.rpow_logb (by norm_num) (by norm_num) hn0]
  refine ⟨?_, ?_, ?_, ?_, by linarith⟩
  · rw [hrp, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have e : 2 * (n : ℝ) ^ θ = (2 : ℝ) ^ (lam * θ + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one, hrp]; ring
    rw [e, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · rw [Real.log_pow]
    have h3 : (m : ℝ) * Real.log 2 ≤ (θ * lam + 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hm2 hl2.le
    have e : (θ * lam + 1) * Real.log 2 = θ * (lam * Real.log 2) + Real.log 2 := by ring
    have h4 : θ * Real.log n ≤ 1 * Real.log n := mul_le_mul_of_nonneg_right (by linarith) hlogn0
    rw [e, hlamlog] at h3; linarith
  · have : θ * Real.log n ≤ θ * lam := mul_le_mul_of_nonneg_left (by linarith) hθ0.le
    linarith

/-- Power bounds in terms of `s = n^{1/2}`. -/
lemma cn_pow {n m : ℕ} (hn1 : (1 : ℝ) ≤ n) {θ κ : ℝ} (hθ16 : θ ≤ 1 / 16) (hκ0 : 0 ≤ κ)
    (hκ16 : κ ≤ 1 / 16) (h4κ : 4 * κ ≤ θ) (hDlow : (n : ℝ) ^ θ ≤ 2 ^ m)
    (hDup : (2 : ℝ) ^ m ≤ 2 * (n : ℝ) ^ θ) :
    ((2 : ℝ) ^ m) ^ 3 * ((n : ℝ) ^ κ) ^ 4 ≤ 8 * (n : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((2 : ℝ) ^ m) ^ 4 * ((n : ℝ) ^ κ) ^ 7 ≤ 16 * (n : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((2 : ℝ) ^ m) ^ 2 ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 2) ∧ (2 : ℝ) ^ m ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) ∧
    ((n : ℝ) ^ κ) ^ 4 ≤ 2 ^ m ∧ (n : ℝ) ^ κ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
  have hn0 : (0 : ℝ) < n := by linarith
  have hmono : ∀ x y : ℝ, x ≤ y → (n : ℝ) ^ x ≤ (n : ℝ) ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hn1 h
  have hpow : ∀ (x : ℝ) (k : ℕ), ((n : ℝ) ^ x) ^ k = (n : ℝ) ^ (x * k) := by
    intro x k; rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have hD0 : (0 : ℝ) ≤ 2 ^ m := by positivity
  have hP0 : ∀ x : ℝ, 0 ≤ (n : ℝ) ^ x := fun x => (Real.rpow_pos_of_pos hn0 x).le
  have hθ0 : 0 ≤ θ := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, hmono _ _ (by linarith)⟩
  · have h1 : ((2 : ℝ) ^ m) ^ 3 ≤ (2 * (n : ℝ) ^ θ) ^ 3 := pow_le_pow_left₀ hD0 hDup 3
    have h2 : (2 * (n : ℝ) ^ θ) ^ 3 * ((n : ℝ) ^ κ) ^ 4 = 8 * (n : ℝ) ^ (θ * 3 + κ * 4) := by
      rw [mul_pow, hpow, hpow, Real.rpow_add hn0]; push_cast; ring
    have h3 : (n : ℝ) ^ (θ * 3 + κ * 4) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hmono _ _ (by linarith)
    have h4 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (hP0 κ) 4)
    linarith
  · have h1 : ((2 : ℝ) ^ m) ^ 4 ≤ (2 * (n : ℝ) ^ θ) ^ 4 := pow_le_pow_left₀ hD0 hDup 4
    have h2 : (2 * (n : ℝ) ^ θ) ^ 4 * ((n : ℝ) ^ κ) ^ 7 = 16 * (n : ℝ) ^ (θ * 4 + κ * 7) := by
      rw [mul_pow, hpow, hpow, Real.rpow_add hn0]; push_cast; ring
    have h3 : (n : ℝ) ^ (θ * 4 + κ * 7) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hmono _ _ (by linarith)
    have h4 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (hP0 κ) 7)
    linarith
  · have h1 : ((2 : ℝ) ^ m) ^ 2 ≤ (2 * (n : ℝ) ^ θ) ^ 2 := pow_le_pow_left₀ hD0 hDup 2
    have h2 : (2 * (n : ℝ) ^ θ) ^ 2 = 4 * (n : ℝ) ^ (θ * 2) := by
      rw [mul_pow, hpow]; push_cast; ring
    have h3 : (n : ℝ) ^ (θ * 2) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hmono _ _ (by linarith)
    linarith
  · have h3 : (n : ℝ) ^ θ ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hmono _ _ (by linarith)
    linarith
  · rw [hpow]; exact le_trans (hmono _ _ (by push_cast; linarith)) hDlow

/-- The two clock inequalities. -/
lemma cn_clock_hyps {n m : ℕ} {s X : ℝ} (hss : s * s = n) (hs : 5088 ≤ s) (hX1 : 1 ≤ X)
    (hc1 : ((2 : ℝ) ^ m) ^ 3 * X ^ 4 ≤ 8 * s) (hc2 : ((2 : ℝ) ^ m) ^ 4 * X ^ 7 ≤ 16 * s)
    (hA : 64719360 * Real.log (1 + n) ≤ s) (hlogD : Real.log ((2 : ℝ) ^ m) ≤ Real.log n + 1)
    (hlog1n : Real.log n ≤ Real.log (1 + n)) (hlog1 : 1 ≤ Real.log (1 + n)) :
    636 * ((2 : ℝ) ^ m) ^ 3 * X ^ 4 ≤ n ∧
    1 + Real.log (62 * (2 : ℝ) ^ m * (n : ℝ) ^ 2) ≤ n / (404496 * ((2 : ℝ) ^ m) ^ 4 * X ^ 7) := by
  have hs0 : 0 < s := by linarith
  have hn0 : (0 : ℝ) < n := by rw [← hss]; positivity
  have hD0 : (0 : ℝ) < 2 ^ m := by positivity
  have hX0 : 0 < X := by linarith
  refine ⟨?_, ?_⟩
  · have : 636 * (((2 : ℝ) ^ m) ^ 3 * X ^ 4) ≤ 636 * (8 * s) := by linarith
    have h2 : 636 * (8 * s) ≤ s * s := by nlinarith
    calc 636 * ((2 : ℝ) ^ m) ^ 3 * X ^ 4 = 636 * (((2 : ℝ) ^ m) ^ 3 * X ^ 4) := by ring
      _ ≤ (n : ℝ) := by linarith
  · have hln2 : Real.log ((n : ℝ) ^ 2) = 2 * Real.log n := by rw [Real.log_pow]; push_cast; ring
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      hln2]
    have hlog62 : Real.log 62 ≤ 5 := by
      have h := Real.log_le_log (by norm_num) (show (62 : ℝ) ≤ 2 ^ 6 by norm_num)
      rw [Real.log_pow] at h
      have := Real.log_two_lt_d9
      push_cast at h; linarith
    have h1 : n / (404496 * (16 * s)) ≤ n / (404496 * ((2 : ℝ) ^ m) ^ 4 * X ^ 7) := by
      apply div_le_div_of_nonneg_left hn0.le (by positivity)
      have : 404496 * ((2 : ℝ) ^ m) ^ 4 * X ^ 7 = 404496 * (((2 : ℝ) ^ m) ^ 4 * X ^ 7) := by ring
      rw [this]; linarith
    have h2 : (n : ℝ) / (404496 * (16 * s)) = s / 6471936 := by
      rw [← hss]; field_simp; ring
    have h3 : 1 + (Real.log 62 + Real.log ((2 : ℝ) ^ m)) + 2 * Real.log n ≤ 10 * Real.log (1 + n) := by
      linarith
    have h4 : 10 * Real.log (1 + n) ≤ s / 6471936 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    linarith

/-- The two exponential inequalities `H13`, `Hβ'`. -/
lemma cn_big {n m : ℕ} {s δ Q β : ℝ} (hβ : 0 < β) (hs0 : 0 < s) (hss : s * s = n) (hsn : s ≤ n)
    (hs1 : 1 ≤ s) (hm1s : (m : ℝ) + 1 ≤ s) (hD2 : ((2 : ℝ) ^ m) ^ 2 ≤ 4 * s)
    (hD : (2 : ℝ) ^ m ≤ 2 * s) (hQ252 : 252 ≤ Q) (hQβ : 512 ≤ β * Q)
    (hQn : Q * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (δ * n / 4)) (hδn : 0 ≤ δ * n) :
    20 * π * √(n : ℝ) * ((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ 2 ≤ (2 : ℝ) ^ (δ * n / 4) ∧
    256 * ((m : ℝ) + 1) * 2 ^ m ≤ β * (2 : ℝ) ^ (δ * n / 2) := by
  have hsq : √(n : ℝ) = s := by rw [← hss]; exact Real.sqrt_mul_self hs0.le
  have hpi : π < 3.15 := Real.pi_lt_d2
  have hn3 : s ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hs0.le hsn 3
  have hm0 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  refine ⟨?_, ?_⟩
  · rw [hsq]
    have h1 : 20 * π * s ≤ 20 * 3.15 * s := by
      have := mul_le_mul_of_nonneg_right hpi.le hs0.le; linarith
    have h2 : 20 * π * s * ((m : ℝ) + 1) ≤ 20 * 3.15 * s * s :=
      mul_le_mul h1 hm1s hm0 (by positivity)
    have h3 : 20 * π * s * ((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ 2 ≤ 20 * 3.15 * s * s * (4 * s) :=
      mul_le_mul h2 hD2 (by positivity) (by positivity)
    have e : 20 * 3.15 * s * s * (4 * s) = 252 * s ^ 3 := by ring
    have h4 : 252 * s ^ 3 ≤ Q * (n : ℝ) ^ 3 :=
      mul_le_mul hQ252 hn3 (by positivity) (by linarith)
    linarith
  · have h1 : 256 * ((m : ℝ) + 1) * 2 ^ m ≤ 256 * s * (2 * s) :=
      mul_le_mul (by linarith) hD (by positivity) (by positivity)
    have h2 : s * s ≤ s ^ 3 := by
      have : s * s * 1 ≤ s * s * s := mul_le_mul_of_nonneg_left hs1 (by positivity)
      calc s * s = s * s * 1 := by ring
        _ ≤ s * s * s := this
        _ = s ^ 3 := by ring
    have h3 : 512 * (n : ℝ) ^ 3 ≤ β * (Q * (n : ℝ) ^ 3) := by
      have := mul_le_mul_of_nonneg_right hQβ (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3)
      linarith
    have h4 : (2 : ℝ) ^ (δ * n / 4) ≤ (2 : ℝ) ^ (δ * n / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h5 : β * (Q * (n : ℝ) ^ 3) ≤ β * (2 : ℝ) ^ (δ * n / 2) :=
      mul_le_mul_of_nonneg_left (hQn.trans h4) hβ.le
    have e : 256 * s * (2 * s) = 512 * (s * s) := by ring
    linarith

set_option maxHeartbeats 4000000 in
/-- **The clock and finish numerics.** -/
theorem clock_finish_numerics (K : ℕ) (hK : 1 ≤ K) {β C : ℝ} (hβ : 0 < β) (hC : 0 < C) :
    ∃ Cm₀ : ℝ, 0 < Cm₀ ∧ ∀ Cm : ℝ, Cm₀ ≤ Cm → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ δ : ℝ, δ = (n : ℝ) ^ (-ε) →
    ∀ (d m u a g : ℕ) (η ε₀ a₀ : ℝ), d + m = n →
      Cm * Real.logb 2 (1 / δ) ≤ m → (m : ℝ) ≤ Cm * Real.logb 2 (1 / δ) + 1 →
      (u : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) → a ≤ u * 2 ^ m → δ ^ K * n ≤ g →
      0 < η → η * n * δ ^ K ≤ 1 → δ ^ K ≤ ε₀ * 2 ^ m → ε₀ ≤ 1 → δ ^ K ≤ a₀ → a₀ ≤ 1 →
    (∃ (L : ℕ) (τ : ℝ), 0 < L ∧ 2 ^ m * η < τ ∧
      Real.exp 1 * Real.exp (-(τ - 2 ^ m * η) ^ 2 / η) *
        ((((1 + (d + m) + (d + m) + 2 ^ m + 2 ^ m * (d + m)) * (6 + 2 * (d + m) + 4 * (d + m)) : ℕ) : ℝ)
          + 2) ≤ 1 ∧
      2 * τ ≤ 1 / (2 * L) * ε₀ ∧ 3 * τ ≤ 1 / (2 * L) ∧
      2 * (4 * (2 ^ m * (d * d)) + 8 * (d * d) + 1) ≤ L * (g * (g - 3))) ∧
    (∃ (γ : ℝ) (sc Mb Kc ρ Δ Lf Rep T₀ : ℕ) (B : Finset (Fin m)),
      sc = 2 * d * u ∧
      (∀ p : ℕ, 32 * (p : ℝ) ≤ β * 2 ^ d * 2 ^ m →
        ((16 * (p + 8 * (m + 1) * a) : ℕ) : ℝ) ≤ β * 2 ^ d * 2 ^ m) ∧
      1 ≤ d ∧ 4 ≤ m ∧ u + 2 ≤ 2 ^ d ∧
      28 ≤ a₀ * d ∧ 28 ≤ γ * d ∧ 0 < γ ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
      Real.logb 2 Mb ≤ (1 - γ) * d ∧ 28 * sc + 2 * d * u ≤ γ * d * sc ∧
      2 ≤ Kc * a₀ ∧ 2 ≤ Kc * γ ∧
      ((8 * (m + 1) * a : ℕ) : ℝ) ≤ 2 * Kc * (Mb / (2 * Real.pi * √(d : ℝ)) - u) ∧
      Lf = 2 * (Kc * 2 + 2) + 8 * (Kc * 8 + 8) ∧ Rep = Lf + 2 ∧
      T₀ = 2 + 2 * (Lf + 2 * m * Rep) + 4 * Δ ∧
      64 * (16 * (Lf + 2 * m * Rep) * (hball (fun _ : Fin m => false) ρ).card + 4) ≤ 2 ^ m ∧
      2 * d * u ≤ sc ∧ 3 ≤ Δ ∧ 2 + 1 / a₀ ≤ (Δ : ℝ) - 2 ∧
      B.card ≤ ρ ∧ 16 < B.card ∧ C * (3 * √((Bᶜ).card + 1) + Real.log (T₀ + 2)) ≤ B.card ∧
      T₀ + 4 ≤ 2 ^ m ∧ 2 * T₀ < 2 ^ (Bᶜ).card) := by
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  refine ⟨4000 * (C + 1) * (K + 1), by positivity, fun Cm hCm => ?_⟩
  have hCK : 0 ≤ C * K := by positivity
  have hCm4 : 4 * (K : ℝ) ≤ Cm := by nlinarith
  have hCmC : 2000 * C * K ≤ Cm := by nlinarith
  have hCm0 : 0 < Cm := by linarith
  refine ⟨1 / (16 * (Cm + K + 1)), by positivity, fun ε hε hε₁ => ?_⟩
  have hε₁' : ε * (16 * (Cm + K + 1)) ≤ 1 := by
    rwa [le_div_iff₀ (by positivity)] at hε₁
  have hεCm : ε * Cm ≤ 1 / 16 := by nlinarith
  have hεK : ε * K ≤ 1 / 16 := by nlinarith
  set θ := Cm * ε with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ16 : θ ≤ 1 / 16 := by rw [hθ, mul_comm]; exact hεCm
  set κ := ε * K with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hεκ : ε ≤ κ := by rw [hκ]; nlinarith
  have h4κ : 4 * κ ≤ θ := by rw [hκ, hθ]; nlinarith
  -- the thresholds for `n`
  obtain ⟨NA, hNA⟩ := pow_log_le_pow (a := 0) (b := 1 / 2) (C := 64719360) (c := 1)
    (by norm_num) (by norm_num) le_rfl le_rfl
  obtain ⟨NE, hNE⟩ := pow_log_le_pow (a := 0) (b := 1 / 2) (C := 1) (c := 1)
    (by norm_num) (by norm_num) le_rfl le_rfl
  have hβ0 : 0 ≤ 512 / β := by positivity
  obtain ⟨NB, hNB⟩ := cube_le_two_rpow (Q := 512 / β + 512) (by linarith)
  set M₁ : ℝ := (2000 * (17 * C + 1)) ^ 2 + 128 with hM₁
  obtain ⟨NC, hNC⟩ := exists_nat_ge ((2 : ℝ) ^ (M₁ / θ))
  refine ⟨max (max NA NE) (max NB (max NC (5088 ^ 2))), fun n hn δ hδ d m u a g η ε₀ a₀ hdm hm1 hm2 hu ha
    hg hη hηn hε₀ hε₀1 ha₀ ha₀1 => ?_⟩
  have hnA : NA ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnE : NE ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnB : NB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnC : NC ≤ n := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnD : 5088 ^ 2 ≤ n := le_trans (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hnDr : ((5088 : ℝ)) ^ 2 ≤ n := by exact_mod_cast hnD
  have hn1 : (1 : ℝ) ≤ n := by nlinarith
  have hn0 : (0 : ℝ) < n := by linarith
  set s := (n : ℝ) ^ ((1 : ℝ) / 2) with hs
  have hss : s * s = n := by
    rw [hs, ← Real.rpow_add hn0]; norm_num
  have hs0 : 0 < s := Real.rpow_pos_of_pos hn0 _
  have hs5088 : 5088 ≤ s := by nlinarith
  have hsn : s ≤ n := by nlinarith
  -- δ, X
  obtain ⟨hδ0, hδ1, hδn', hXP, hXδ, hlogb⟩ := cn_delta hn1 hε hK hδ
  have hδn : s ≤ δ * n := by
    rw [← hδn', hs]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  set X : ℝ := (δ ^ K)⁻¹ with hX
  have hδK0 : 0 < δ ^ K := by positivity
  have hXmul : δ ^ K * X = 1 := by rw [hX]; exact mul_inv_cancel₀ hδK0.ne'
  have hX1 : 1 ≤ X := by
    rw [hXP]; exact Real.one_le_rpow hn1 (by positivity)
  rw [hlogb] at hm1 hm2
  have hm1' : θ * Real.logb 2 n ≤ m := by rw [hθ]; linarith
  have hm2' : (m : ℝ) ≤ θ * Real.logb 2 n + 1 := by rw [hθ]; linarith
  obtain ⟨hDlow, hDup, hlogD, hmlog, hmsmall⟩ := cn_m hn1 hθ0 hθ16 hm1' hm2'
  have hXP' : X = (n : ℝ) ^ κ := hXP
  obtain ⟨hc1, hc2, hD2, hD2s, hX4, hXs⟩ := cn_pow hn1 hθ16 hκ0 (by rw [hκ]; exact hεK) h4κ hDlow hDup
  rw [← hXP'] at hc1 hc2 hX4 hXs
  rw [← hs] at hc1 hc2 hXs
  rw [← hs] at hD2 hD2s
  -- logarithmic bounds
  have hlog1n : Real.log n ≤ Real.log (1 + n) := Real.log_le_log hn0 (by linarith)
  have hlogs : Real.log (1 + n) ≤ s := by
    have := hNE n hnE; rw [Real.rpow_zero, mul_one, one_mul] at this; exact this
  have hlog1 : 1 ≤ Real.log (1 + n) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hA : 64719360 * Real.log (1 + n) ≤ s := by
    have := hNA n hnA; rw [Real.rpow_zero, mul_one] at this; exact this
  have hm_small : (m : ℝ) + 1 ≤ s / 2 := by linarith
  have h2m : 2 * m ≤ n := by
    have : (2 * m : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hM₁le : M₁ ≤ m := by
    have h1 : (2 : ℝ) ^ (M₁ / θ) ≤ n := le_trans hNC (by exact_mod_cast hnC)
    have h2 : M₁ / θ ≤ Real.logb 2 n := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    have : M₁ ≤ θ * Real.logb 2 n := by rw [div_le_iff₀ hθ0] at h2; linarith
    linarith
  have hM₁' : (2000 * (17 * C + 1)) ^ 2 ≤ (m : ℝ) := by rw [hM₁] at hM₁le; linarith
  have hm128 : 128 ≤ m := by
    have : (128 : ℝ) ≤ m := by rw [hM₁] at hM₁le; nlinarith
    exact_mod_cast this
  -- the clock core
  obtain ⟨Hc1, Hc2⟩ := cn_clock_hyps hss hs5088 hX1 hc1 hc2 hA hlogD hlog1n hlog1
  have hnX : (n : ℝ) ≤ g * X := by
    have : δ ^ K * n * X ≤ g * X := mul_le_mul_of_nonneg_right hg (by positivity)
    have e : δ ^ K * n * X = n := by rw [mul_comm (δ ^ K), mul_assoc, hXmul, mul_one]
    linarith
  have hg6 : 6 ≤ g := by
    have : (6 : ℝ) ≤ g := by
      by_contra h; push Not at h
      have : (g : ℝ) * X ≤ 6 * s := mul_le_mul h.le hXs (by positivity) (by norm_num)
      nlinarith
    exact_mod_cast this
  have hcl := clock_num_core (d := d) (g := g) hdm (by exact_mod_cast hn1) hX1 hη
    (by have : η * n * δ ^ K * X ≤ 1 * X := mul_le_mul_of_nonneg_right hηn (by positivity)
        rw [mul_assoc, hXmul, mul_one, one_mul] at this; exact this)
    (by have : δ ^ K * X ≤ ε₀ * 2 ^ m * X := mul_le_mul_of_nonneg_right hε₀ (by positivity)
        rw [hXmul] at this; linarith)
    hε₀1 hnX hg6 Hc1 Hc2
  -- the finish core
  have hdr : (n : ℝ) / 2 ≤ d := by
    have : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast h2m
    have e : (d : ℝ) + m = n := by exact_mod_cast hdm
    push_cast at this; linarith
  have hQn : (512 / β + 512) * (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ (δ * n / 4) := by
    refine le_trans (hNB n hnB) (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    rw [← hs]; linarith
  obtain ⟨H13, Hβ'⟩ := cn_big (m := m) hβ hs0 hss hsn (by linarith) (by linarith) hD2 hD2s
    (by linarith) (by have e : β * (512 / β) = 512 := by field_simp
                      have : 0 ≤ β * 512 := by positivity
                      rw [mul_add, e]; linarith) hQn (by positivity)
  have HCX : C * Real.log X ≤ m / 2000 := by
    rw [hXP', Real.log_rpow hn0 κ, hκ]
    have hl : 0 ≤ ε * Real.log n := mul_nonneg hε.le (Real.log_nonneg hn1)
    have h1 : C * (ε * K * Real.log n) = (C * K) * (ε * Real.log n) := by ring
    have h2 : (C * K) * (ε * Real.log n) ≤ (Cm / 2000) * (ε * Real.log n) :=
      mul_le_mul_of_nonneg_right (by linarith) hl
    have h3 : (Cm / 2000) * (ε * Real.log n) = θ * Real.log n / 2000 := by rw [hθ]; ring
    rw [h1]; linarith
  have hfin := finish_num_core (C := C) (β := β) (n := n) (d := d) (m := m) (u := u) (a := a)
    (a₀ := a₀) (δ := δ) (X := X) hC hβ hdm h2m hδ0 hδ1 hX1 hXδ
    (by have : δ ^ K * X ≤ a₀ * X := mul_le_mul_of_nonneg_right ha₀ (by positivity)
        linarith)
    ha₀1 hu ha hM₁' (pow44_sq_le hm128) hX4 HCX
    (by have : δ * (n / 2) ≤ δ * d := mul_le_mul_of_nonneg_left hdr hδ0.le
        linarith)
    (by have : 56 * s ≤ s * s := mul_le_mul_of_nonneg_right (by linarith) hs0.le
        linarith)
    (by linarith) H13 Hβ'
  exact ⟨hcl, hfin⟩

end X1362
