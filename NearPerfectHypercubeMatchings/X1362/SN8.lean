import X1362.SN7

/-!
# Survivor numerics, VIII: the class minimizers and the reserve

The numeric hypotheses of `survReady_main'` for the class minimizers (`e = δ⁴`, `γ = δd/2`,
`sBig = ⌊2^{d - δd/2}/12⌋₊`), given the shared constraints `1 - 10δ⁴ ≤ u ≤ 2`,
`2·10^10/((d+1)δ⁴) ≤ κ`, `sX ≤ 2^{d - δd/2}/24` (**`sn_class`**), and for the reserve
(`ρ = δ^40`, `kt = (d+1-D) + ⌈20 (d+1) ρ⌉₊ + ⌈δ^{-2}⌉₊`), given `6 ≤ D ≤ d` and
`(d+1) - 2(d+1)δ^20 ≤ D` (**`sn_reserve`**).
-/

set_option maxRecDepth 100000

namespace X1362

open Real

namespace SNctx

variable {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d)
include h

lemma S_le' : 1 / (ε * δ) ≤ 1 / (10 ^ 100 * δ ^ 2) := by
  have hδ0 := h.δ0; have hε0 := h.ε0
  apply one_div_le_one_div_of_le (by positivity)
  have : 10 ^ 100 * δ ≤ ε := by have := h.δs; rw [le_div_iff₀ (by norm_num)] at this; linarith
  have e : 10 ^ 100 * δ ^ 2 = (10 ^ 100 * δ) * δ := by ring
  rw [e]; exact mul_le_mul_of_nonneg_right this hδ0.le

lemma two_rpow_mono {a b : ℝ} (hab : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) hab

end SNctx

set_option maxHeartbeats 4000000 in
/-- **The class-minimizer numerics.** -/
theorem sn_class {ε δ : ℝ} {d k : ℕ} (h : SNctx ε δ d) (hk1 : ((d : ℝ) + 1) / 128 < k)
    (hk2 : (k : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) + 1) - ((d : ℝ) + 1) * δ)) {sm : ℝ} {q : ℕ}
    (hsm0 : 0 ≤ sm) (hqs : (q : ℝ) * sm + 1 ≤ 269 * k / δ ^ 13) {u κ : ℝ} {sX : ℕ}
    (hu1 : 1 - 10 * δ ^ 4 ≤ u) (hu2 : u ≤ 2) (hκ : 2 * 10 ^ 10 / (((d : ℝ) + 1) * δ ^ 4) ≤ κ)
    (hsX : (sX : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) - δ * d / 2) / 24) :
    let sBig : ℕ := ⌊(2 : ℝ) ^ ((d : ℝ) - δ * d / 2) / 12⌋₊
    logb 2 (sBig * (1 + (1 + 8 * δ ^ 4) / u)) ≤ d - δ * d / 2 ∧
    1 + 8 * δ ^ 4 ≤ κ * (d - (1 + (1 + 8 * δ ^ 4) / u) * (d - δ * d / 2) / 2) ∧
    u * (2 * (q * sm + 1) + 2 * (100 * δ ^ 16 * k) + (d + 1) * (2 * k)) / (4 * δ ^ 4) + sX ≤ sBig ∧
    logb 2 (3 * (4 * sBig)) ≤ d - δ * d / 2 := by
  intro sBig
  have hδ0 := h.δ0
  have hδ1 := h.δle1
  set N : ℝ := (d : ℝ) + 1 with hNdef
  have hN := h.N_ge
  have hd := h.dr
  have hk : (1 : ℝ) ≤ k := by nlinarith
  set a : ℝ := (d : ℝ) - δ * d / 2 with ha
  set T : ℝ := (2 : ℝ) ^ a with hT
  have hT0 : 0 < T := by positivity
  have hδ4 : 10 * δ ^ 4 ≤ 1 / 100 := by
    have := h.small 0 4 (by norm_num) (C := 1000) (by norm_num) (by norm_num); simp at this; linarith
  have hu0 : 0 < u := by linarith
  -- `r = (1 + 8δ⁴)/u ≤ 1 + 20 δ⁴ ≤ 2`
  have hr : (1 + 8 * δ ^ 4) / u ≤ 1 + 20 * δ ^ 4 := by
    rw [div_le_iff₀ hu0]
    have : 0 ≤ δ ^ 4 := by positivity
    have h8 : 200 * δ ^ 8 ≤ 2 * δ ^ 4 := by
      have := h.small 4 8 (by norm_num) (C := 100) (by norm_num) (by norm_num); linarith
    nlinarith
  have hr0 : 0 ≤ (1 + 8 * δ ^ 4) / u := by positivity
  -- `T` against `k`
  have hexp : (N - N * δ) + N * δ ^ 2 + 5 ≤ a := by
    have h1 : δ * d ≤ δ * N := by nlinarith
    have h2 : N * δ ^ 2 ≤ N * δ / 4 := by
      have : δ ^ 2 ≤ δ / 4 := by
        have := h.small 1 2 (by norm_num) (C := 4) (by norm_num) (by norm_num); rw [pow_one] at this; linarith
      nlinarith
    have h3 : 24 ≤ N * δ := by
      have := h.big 1 (by norm_num); have := h.S_ge
      rw [pow_one] at *
      have h4 : 10 ^ 100 ≤ 10 ^ 100 / (ε * δ) := by
        rw [le_div_iff₀ (by have := h.ε0; positivity)]
        have : ε * δ ≤ 1 := by have := h.ε1; nlinarith
        nlinarith
      linarith
    simp only [ha]; nlinarith
  have hTk : (k : ℝ) * (2 : ℝ) ^ (N * δ ^ 2) * 32 ≤ T := by
    have e : (2 : ℝ) ^ ((N - N * δ) + N * δ ^ 2 + 5) =
        (2 : ℝ) ^ (N - N * δ) * (2 : ℝ) ^ (N * δ ^ 2) * 32 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; norm_num
    have := h.two_rpow_mono hexp
    rw [e] at this
    have h2 : (k : ℝ) * (2 : ℝ) ^ (N * δ ^ 2) * 32 ≤ (2 : ℝ) ^ (N - N * δ) * (2 : ℝ) ^ (N * δ ^ 2) * 32 := by
      apply mul_le_mul_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_right hk2 (by positivity)
    linarith
  have hpoly := sn_poly_le_two h 2 (by norm_num) (C := 100) (by
    have h2 : (2.7 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
    have : exp 9 = exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (100 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 9) (by norm_num) 2 (by norm_num)
  -- `T ≥ 3200 k N²`
  have hTbig : 3200 * k * N ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ 32 * k by positivity)
    nlinarith
  have hT12 : 24 ≤ T := by nlinarith
  have hsB1 : T / 12 - 1 ≤ sBig := by
    have := Nat.lt_floor_add_one (T / 12); simp only [sBig]; linarith
  have hsB2 : (sBig : ℝ) ≤ T / 12 := Nat.floor_le (by positivity)
  have hsB0 : (1 : ℝ) ≤ sBig := by linarith
  have hlogT : logb 2 T = a := by rw [hT, Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hlogT]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (sBig : ℝ) * (1 + (1 + 8 * δ ^ 4) / u) ≤ T / 12 * 3 :=
      mul_le_mul hsB2 (by linarith) (by positivity) (by positivity)
    linarith
  · have hdpos : (0 : ℝ) ≤ d - δ * d / 2 := by nlinarith
    have h1 : (1 + (1 + 8 * δ ^ 4) / u) * (d - δ * d / 2) / 2 ≤ (1 + 10 * δ ^ 4) * (d - δ * d / 2) := by
      have := mul_le_mul_of_nonneg_right (show 1 + (1 + 8 * δ ^ 4) / u ≤ 2 + 20 * δ ^ 4 by linarith) hdpos
      linarith
    have h2 : δ * d / 4 ≤ d - (1 + 10 * δ ^ 4) * (d - δ * d / 2) := by
      have : 10 * δ ^ 4 ≤ δ / 8 := by
        have := h.small 1 4 (by norm_num) (C := 80) (by norm_num) (by norm_num); rw [pow_one] at this; linarith
      have : 0 ≤ δ ^ 5 * d := by positivity
      nlinarith
    have h3 : 2 ≤ κ * (δ * d / 4) := by
      have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
      have : 2 * 10 ^ 10 / (N * δ ^ 4) * (δ * d / 4) ≤ κ * (δ * d / 4) :=
        mul_le_mul_of_nonneg_right hκ (by positivity)
      have e : 2 * 10 ^ 10 / (N * δ ^ 4) * (δ * d / 4) = 5 * 10 ^ 9 * (d / N) / δ ^ 3 := by
        field_simp <;> ring
      have h4 : (1 : ℝ) / 2 ≤ d / N := by rw [le_div_iff₀ (by positivity)]; linarith
      have h5 : 1 ≤ 1 / δ ^ 3 := h.inv_pow_ge 3 (by norm_num) (by norm_num)
      have : 5 * 10 ^ 9 * (d / N) / δ ^ 3 = 5 * 10 ^ 9 * (d / N) * (1 / δ ^ 3) := by ring
      nlinarith
    have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
    have h8 : 1 + 8 * δ ^ 4 ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : d - (1 + 10 * δ ^ 4) * (d - δ * d / 2) ≤
      d - (1 + (1 + 8 * δ ^ 4) / u) * (d - δ * d / 2) / 2)) hκ0.le
    calc 1 + 8 * δ ^ 4 ≤ 2 := h8
      _ ≤ κ * (δ * d / 4) := h3
      _ ≤ _ := this
  · -- `u Tb / (4δ⁴) + sX ≤ sBig`
    have hTb : 2 * ((q : ℝ) * sm + 1) + 2 * (100 * δ ^ 16 * k) + ((d : ℝ) + 1) * (2 * k) ≤ 3 * N * k := by
      have h1 : 2 * (269 * (k : ℝ) / δ ^ 13) + 200 * k ≤ N * k := by
        have hN13 : 1000 / δ ^ 13 ≤ N := by
          have := h.pow_big 13 (by norm_num)
          have h2 : 1000 / δ ^ 13 ≤ 1 / δ ^ 387 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have := h.small 13 387 (by norm_num) (C := 1000) (by norm_num) (by norm_num); linarith
          have h3 : N * δ ^ 13 ≤ N := by
            have : δ ^ 13 ≤ 1 := pow_le_one₀ hδ0.le hδ1
            nlinarith
          linarith
        have e : 2 * (269 * (k : ℝ) / δ ^ 13) + 200 * k = (538 / δ ^ 13 + 200) * k := by ring
        rw [e]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : 200 ≤ 462 / δ ^ 13 := by
          have := h.inv_pow_ge 13 (by norm_num) (C := 1) (by norm_num)
          rw [le_div_iff₀ (by positivity)] at this ⊢; nlinarith
        have e2 : (1000 : ℝ) / δ ^ 13 = 538 / δ ^ 13 + 462 / δ ^ 13 := by ring
        linarith
      have h16 : δ ^ 16 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      have : 2 * (100 * δ ^ 16 * (k : ℝ)) ≤ 200 * k := by nlinarith
      nlinarith
    have hbound : u * (2 * ((q : ℝ) * sm + 1) + 2 * (100 * δ ^ 16 * k) + ((d : ℝ) + 1) * (2 * k)) / (4 * δ ^ 4) ≤
        3 * N * k / (2 * δ ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hTb0 : 0 ≤ 2 * ((q : ℝ) * sm + 1) + 2 * (100 * δ ^ 16 * k) + ((d : ℝ) + 1) * (2 * k) := by
        positivity
      have := mul_le_mul hu2 hTb hTb0 (by norm_num)
      have : 0 < δ ^ 4 := by positivity
      nlinarith
    -- `3Nk/(2δ⁴) + 1 ≤ T/24`
    have hNδ4 : 1 / δ ^ 4 ≤ N := by
      have := h.pow_big 4 (by norm_num)
      have h2 : 1 / δ ^ 4 ≤ 1 / δ ^ 396 := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
      have h3 : N * δ ^ 4 ≤ N := by
        have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
        nlinarith
      linarith
    have hfin : 3 * N * k / (2 * δ ^ 4) + 1 ≤ T / 24 := by
      have e : 3 * N * k / (2 * δ ^ 4) = 3 / 2 * N * k * (1 / δ ^ 4) := by ring
      rw [e]
      have : 3 / 2 * N * k * (1 / δ ^ 4) ≤ 3 / 2 * N * k * N := by
        apply mul_le_mul_of_nonneg_left hNδ4 (by positivity)
      nlinarith
    linarith
  · rw [← hlogT]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith

set_option maxHeartbeats 4000000 in
/-- **The reserve numerics.** -/
theorem sn_reserve {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {D : ℕ} (hD6 : 6 ≤ D) (hDd : D ≤ d)
    (hDlo : ((d : ℝ) + 1) - 2 * ((d : ℝ) + 1) * δ ^ 20 ≤ D) :
    let ρ : ℝ := δ ^ 40
    let kt : ℕ := (d + 1 - D) + ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ + ⌈1 / δ ^ 2⌉₊
    let q₁ : ℝ := max (2 * Real.exp (-(ρ ^ 2 * D / 2))) (Real.exp (-((((D : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * D)))
    let q₂ : ℝ := (((2 * (d + 1 + 1)).choose kt : ℕ) : ℝ) * ρ ^ kt
    2 * q₁ < 1 ∧ 2 * q₂ < 1 ∧
    2 * q₁ * (((4 * D + 2 * (d + 1 + 1)) * (D + 3 * D ^ 3 + 4 * D ^ 4) : ℕ) : ℝ) +
      2 * q₂ * (((4 * D + 2 * (d + 1 + 1)) * (2 ^ (d + 1 - D) * ((d + 1 + 1) * (d + 1 + 1))) : ℕ) : ℝ) ≤ 1 / 2 := by
  intro ρ kt q₁ q₂
  have hδ0 := h.δ0
  have hδ1 := h.δle1
  set N : ℝ := (d : ℝ) + 1 with hNdef
  have hN := h.N_ge
  have hDr : (6 : ℝ) ≤ D := by exact_mod_cast hD6
  have hDN : (D : ℝ) ≤ N := by have : (D : ℝ) ≤ d := by exact_mod_cast hDd
                               linarith
  have hδ20 : 2 * δ ^ 20 ≤ 1 / 2 := by
    have := h.small 0 20 (by norm_num) (C := 4) (by norm_num) (by norm_num); simp at this; linarith
  have hDN2 : N / 2 ≤ D := by nlinarith
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := pow_le_one₀ hδ0.le hδ1
  -- `q₁ ≤ 2 exp(-N δ^320 / 64)`
  have hρ8 : ρ ^ 8 = δ ^ 320 := by simp only [ρ]; ring
  have hq1b : q₁ ≤ 2 * exp (-(N * δ ^ 320 / 64)) := by
    apply max_le
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply exp_le_exp.mpr
      have h1 : ρ ^ 8 ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0.le hρ1 (by norm_num)
      rw [← hρ8]
      have : 0 ≤ ρ ^ 8 := by positivity
      nlinarith
    · have hD0 : (0 : ℝ) < D := by linarith
      have e : -((((D : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * D) = -(((D : ℝ) - 3) ^ 2 * ρ ^ 8 / (8 * D)) := by
        field_simp; ring
      rw [e]
      have h1 : N * δ ^ 320 / 64 ≤ ((D : ℝ) - 3) ^ 2 * ρ ^ 8 / (8 * D) := by
        rw [hρ8, div_le_div_iff₀ (by norm_num) (by positivity)]
        have hD2 : (D : ℝ) ^ 2 / 4 ≤ ((D : ℝ) - 3) ^ 2 := by nlinarith
        have h320 : 0 ≤ δ ^ 320 := by positivity
        have a1 : N * (δ ^ 320 * (8 * D)) ≤ 2 * D * (δ ^ 320 * (8 * D)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have a2 := mul_le_mul_of_nonneg_right hD2 (show 0 ≤ 64 * δ ^ 320 by positivity)
        nlinarith
      calc exp (-(((D : ℝ) - 3) ^ 2 * ρ ^ 8 / (8 * D))) ≤ exp (-(N * δ ^ 320 / 64)) :=
            exp_le_exp.mpr (by linarith)
        _ ≤ 2 * exp (-(N * δ ^ 320 / 64)) := by linarith [exp_pos (-(N * δ ^ 320 / 64))]
  -- `N^5 · 896 ≤ exp(N δ^320 / 64) / 8`
  have hNe := h.N_exp
  have hS := h.S_le'
  set S := 1 / (ε * δ) with hSdef
  have hx : 10 + 5 * S ≤ N * δ ^ 320 / 64 := by
    have h1 := h.pow_big 320 (by norm_num)
    have h2 : 64 * (10 + 5 * (1 / (10 ^ 100 * δ ^ 2))) ≤ 1 / δ ^ 80 := by
      have a1 : 640 ≤ 1 / δ ^ 80 / 2 := by
        have := h.inv_pow_ge 80 (by norm_num) (C := 1280) (by norm_num); linarith
      have a2 : 320 * (1 / (10 ^ 100 * δ ^ 2)) ≤ 1 / δ ^ 80 / 2 := by
        rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : δ ^ 80 * 2 * 320 ≤ 10 ^ 100 * δ ^ 2 := by
          have := h.small 2 80 (by norm_num) (C := 640 / 10 ^ 100) (by norm_num) (by norm_num)
          nlinarith
        linarith
      linarith
    have : (400 - 320 : ℕ) = 80 := by norm_num
    rw [this] at h1
    nlinarith
  have hM1 : (((4 * D + 2 * (d + 1 + 1)) * (D + 3 * D ^ 3 + 4 * D ^ 4) : ℕ) : ℝ) ≤ 64 * N ^ 5 := by
    push_cast
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have h1 : 4 * (D : ℝ) + 2 * ((d : ℝ) + 1 + 1) ≤ 8 * N := by simp only [hNdef] at hDN ⊢; linarith
    have h2 : (D : ℝ) + 3 * D ^ 3 + 4 * D ^ 4 ≤ 8 * N ^ 4 := by
      have : (D : ℝ) ^ 3 ≤ N ^ 3 := pow_le_pow_left₀ (by linarith) hDN 3
      have : (D : ℝ) ^ 4 ≤ N ^ 4 := pow_le_pow_left₀ (by linarith) hDN 4
      have : N ≤ N ^ 4 := by nlinarith [pow_le_pow_right₀ hN1 (show 1 ≤ 4 by norm_num)]
      have : N ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
      linarith
    calc (4 * (D : ℝ) + 2 * ((d : ℝ) + 1 + 1)) * ((D : ℝ) + 3 * D ^ 3 + 4 * D ^ 4) ≤ 8 * N * (8 * N ^ 4) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 64 * N ^ 5 := by ring
  have hterm1 : 2 * q₁ * (((4 * D + 2 * (d + 1 + 1)) * (D + 3 * D ^ 3 + 4 * D ^ 4) : ℕ) : ℝ) ≤ 1 / 4 := by
    have hq0 : 0 ≤ q₁ := le_trans (by positivity) (le_max_left _ _)
    have h1 : 2 * q₁ * (((4 * D + 2 * (d + 1 + 1)) * (D + 3 * D ^ 3 + 4 * D ^ 4) : ℕ) : ℝ) ≤
        2 * (2 * exp (-(N * δ ^ 320 / 64))) * (64 * N ^ 5) :=
      mul_le_mul (by linarith) hM1 (Nat.cast_nonneg _) (by positivity)
    have h2 : N ^ 5 ≤ exp (5 * S) := by
      calc N ^ 5 ≤ exp S ^ 5 := pow_le_pow_left₀ (by positivity) hNe 5
        _ = exp (5 * S) := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : 2 * (2 * exp (-(N * δ ^ 320 / 64))) * (64 * N ^ 5) ≤ 256 * exp (5 * S - N * δ ^ 320 / 64) := by
      rw [sub_eq_add_neg, exp_add]
      have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 256 * exp (-(N * δ ^ 320 / 64)) by positivity)
      nlinarith
    have h4 : exp (5 * S - N * δ ^ 320 / 64) ≤ exp (-10) := exp_le_exp.mpr (by linarith)
    have h5 : exp (-10) ≤ 1 / 1024 := by
      have : (1024 : ℝ) ≤ exp 10 := by
        have h2 : (2.7 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
        have : exp 10 = exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (1024 : ℝ) ≤ 2.7 ^ 10 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 10
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]; linarith
    linarith
  -- `q₂ ≤ (1/2)^kt`
  have hkt1 : 20 * N * δ ^ 40 ≤ (kt : ℝ) := by
    have := Nat.le_ceil (20 * N * δ ^ 40)
    simp only [kt]; push_cast; have : (0 : ℝ) ≤ ((d + 1 - D : ℕ) : ℝ) := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (⌈1 / δ ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hkt0 : 0 < kt := by
    have : 0 < ⌈1 / δ ^ 2⌉₊ := Nat.ceil_pos.mpr (by positivity)
    simp only [kt]; omega
  have hktr : (0 : ℝ) < kt := by exact_mod_cast hkt0
  have hq2b : q₂ ≤ (1 / 2) ^ kt := by
    refine (choose_mul_pow_le _ _ hkt0 hρ0.le).trans (pow_le_pow_left₀ (by positivity) ?_ kt)
    rw [div_le_iff₀ hktr]
    have he : exp 1 ≤ 2.72 := by have := Real.exp_one_lt_d9; linarith
    have hM : (((2 * (d + 1 + 1) : ℕ)) : ℝ) ≤ 3 * N := by push_cast; simp only [hNdef]; linarith
    have hρN : 0 ≤ ρ := hρ0.le
    have : exp 1 * ((2 * (d + 1 + 1) : ℕ) : ℝ) * ρ ≤ 2.72 * (3 * N) * ρ := by
      apply mul_le_mul_of_nonneg_right _ hρN
      exact mul_le_mul he hM (Nat.cast_nonneg _) (by norm_num)
    have : 2.72 * (3 * N) * ρ ≤ 1 / 2 * (20 * N * δ ^ 40) := by simp only [ρ]; nlinarith [pow_pos hδ0 40]
    nlinarith
  set c := ⌈1 / δ ^ 2⌉₊ with hc
  have hc1 : 1 / δ ^ 2 ≤ (c : ℝ) := Nat.le_ceil _
  have hc2 : (2 : ℝ) ≤ c := le_trans (h.inv_pow_ge 2 (by norm_num) (by norm_num)) hc1
  have hkt2 : 2 ≤ kt := by
    have : 2 ≤ c := by exact_mod_cast hc2
    simp only [kt]; omega
  have hq2' : q₂ ≤ 1 / 4 := by
    refine hq2b.trans ?_
    calc (1 / 2 : ℝ) ^ kt ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hkt2
      _ = 1 / 4 := by norm_num
  have hq20 : 0 ≤ q₂ := by positivity
  have hq10 : 0 ≤ q₁ := le_trans (by positivity) (le_max_left _ _)
  have hq1s : q₁ ≤ 1 / 8 := by
    refine hq1b.trans ?_
    have : exp (-(N * δ ^ 320 / 64)) ≤ exp (-10) := exp_le_exp.mpr (by
      have : 0 ≤ S := by simp only [hSdef]; have := h.ε0; positivity
      linarith)
    have h5 : exp (-10) ≤ 1 / 16 := by
      have : (16 : ℝ) ≤ exp 10 := by
        have h5 := add_one_le_exp 5
        have e : exp 10 = exp 5 * exp 5 := by rw [← exp_add]; norm_num
        nlinarith
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]; linarith
    linarith
  -- the second term
  have hM2 : (((4 * D + 2 * (d + 1 + 1)) * (2 ^ (d + 1 - D) * ((d + 1 + 1) * (d + 1 + 1))) : ℕ) : ℝ) ≤
      32 * N ^ 3 * 2 ^ (d + 1 - D) := by
    push_cast
    have h1 : 4 * (D : ℝ) + 2 * ((d : ℝ) + 1 + 1) ≤ 8 * N := by simp only [hNdef] at hDN ⊢; linarith
    have h2 : ((d : ℝ) + 1 + 1) * ((d : ℝ) + 1 + 1) ≤ 4 * N ^ 2 := by simp only [hNdef]; nlinarith
    have h3 : (0 : ℝ) ≤ 2 ^ (d + 1 - D) := by positivity
    calc (4 * (D : ℝ) + 2 * ((d : ℝ) + 1 + 1)) * (2 ^ (d + 1 - D) * (((d : ℝ) + 1 + 1) * ((d : ℝ) + 1 + 1)))
        ≤ 8 * N * (2 ^ (d + 1 - D) * (4 * N ^ 2)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 h3) (by positivity) (by positivity)
      _ = 32 * N ^ 3 * 2 ^ (d + 1 - D) := by ring
  have hq2c : q₂ * 2 ^ (d + 1 - D) ≤ (1 / 2) ^ c := by
    have e : (1 / 2 : ℝ) ^ kt = (1 / 2) ^ (d + 1 - D) * (1 / 2) ^ ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ * (1 / 2) ^ c := by
      rw [show kt = (d + 1 - D) + ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ + c from rfl, pow_add, pow_add]
    have h1 : q₂ * 2 ^ (d + 1 - D) ≤ (1 / 2) ^ kt * 2 ^ (d + 1 - D) :=
      mul_le_mul_of_nonneg_right hq2b (by positivity)
    rw [e] at h1
    have h2 : (1 / 2 : ℝ) ^ (d + 1 - D) * 2 ^ (d + 1 - D) = 1 := by
      rw [← mul_pow]; norm_num
    have h3 : (1 / 2 : ℝ) ^ ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (1 / 2 : ℝ) ^ (d + 1 - D) * (1 / 2) ^ ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ * (1 / 2) ^ c * 2 ^ (d + 1 - D) =
        (1 / 2) ^ ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ * (1 / 2) ^ c := by
      have : (1 / 2 : ℝ) ^ (d + 1 - D) * (1 / 2) ^ ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ * (1 / 2) ^ c * 2 ^ (d + 1 - D) =
          ((1 / 2 : ℝ) ^ (d + 1 - D) * 2 ^ (d + 1 - D)) * ((1 / 2) ^ ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ * (1 / 2) ^ c) := by ring
      rw [this, h2, one_mul]
    rw [this] at h1
    have h4 : (1 / 2 : ℝ) ^ ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ * (1 / 2) ^ c ≤ (1 / 2) ^ c := by
      have : (0 : ℝ) ≤ (1 / 2) ^ c := by positivity
      nlinarith
    linarith
  have hc3 : 256 * N ^ 3 ≤ 2 ^ c := by
    have h1 : exp ((c : ℝ) / 2) ≤ (2 : ℝ) ^ c := by
      have := exp_half_le_two_rpow (x := (c : ℝ)) (Nat.cast_nonneg c)
      rwa [Real.rpow_natCast] at this
    have h2 : N ^ 3 ≤ exp (3 * S) := by
      calc N ^ 3 ≤ exp S ^ 3 := pow_le_pow_left₀ (by positivity) hNe 3
        _ = exp (3 * S) := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (256 : ℝ) ≤ exp 6 := by
      have h2 : (2.7 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
      have : exp 6 = exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (256 : ℝ) ≤ 2.7 ^ 6 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 6
    have h4 : 6 + 3 * S ≤ (c : ℝ) / 2 := by
      have a1 : 12 ≤ 1 / δ ^ 2 / 2 := by
        have := h.inv_pow_ge 2 (by norm_num) (C := 24) (by norm_num); linarith
      have a2 : 3 * (1 / (10 ^ 100 * δ ^ 2)) ≤ 1 / δ ^ 2 / 4 := by
        rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < δ ^ 2 := by positivity
        nlinarith
      linarith
    calc 256 * N ^ 3 ≤ exp 6 * exp (3 * S) := mul_le_mul h3 h2 (by positivity) (exp_pos _).le
      _ = exp (6 + 3 * S) := (exp_add _ _).symm
      _ ≤ exp ((c : ℝ) / 2) := exp_le_exp.mpr h4
      _ ≤ _ := h1
  have hterm2 : 2 * q₂ * (((4 * D + 2 * (d + 1 + 1)) * (2 ^ (d + 1 - D) * ((d + 1 + 1) * (d + 1 + 1))) : ℕ) : ℝ) ≤
      1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hM2 (show 0 ≤ 2 * q₂ by positivity)
    have h2 : 2 * q₂ * (32 * N ^ 3 * 2 ^ (d + 1 - D)) = 64 * N ^ 3 * (q₂ * 2 ^ (d + 1 - D)) := by ring
    have h3 : 64 * N ^ 3 * (q₂ * 2 ^ (d + 1 - D)) ≤ 64 * N ^ 3 * (1 / 2) ^ c :=
      mul_le_mul_of_nonneg_left hq2c (by positivity)
    have h4 : 64 * N ^ 3 * (1 / 2 : ℝ) ^ c ≤ 1 / 4 := by
      have e : (1 / 2 : ℝ) ^ c = 1 / 2 ^ c := by rw [one_div_pow]
      rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  refine ⟨by linarith, by linarith, by linarith⟩

end X1362
