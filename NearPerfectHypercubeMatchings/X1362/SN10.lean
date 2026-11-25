import X1362.SN9

/-!
# Survivor numerics, X: the finish-side coordinates

With the shared regime of `RX2` (`m = ⌈Cm log₂(1/δ)⌉₊`, `t = 2⌊nδ^24/2⌋₊`, `D = n - m - t`,
`b = ⌈δ^250 n⌉₊ + m`, `sc = ⌊2^{n - δn/2}⌋₊`, `sX = ⌈2^{n - δn/2}⌉₊`): the coordinate sizes
(**`sn_mt`**) and the class minimizers with
the nominal-assignment exponent `δN = 2·10^8 δ²` (**`sn_class2`**), so that
`sBig = ⌊2^{d - δN d/2}/12⌋₊` dominates `sX` and the class sizes.
-/

set_option maxRecDepth 100000

namespace X1362

open Real

/-- `log₂(1/δ) ≤ 2/δ`. -/
lemma logb_inv_le {δ : ℝ} (hδ0 : 0 < δ) : logb 2 (1 / δ) ≤ 2 / δ := by
  unfold logb
  have h1 : log (1 / δ) ≤ 1 / δ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / δ by positivity); linarith
  have h2 : (1 : ℝ) / 2 ≤ log 2 := by have := Real.log_two_gt_d9; linarith
  have h3 : 0 ≤ 1 / δ := by positivity
  rw [div_le_iff₀ (by linarith)]
  have : 1 / δ * 1 ≤ 2 / δ * log 2 := by
    have e : 2 / δ * log 2 = 1 / δ * (2 * log 2) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) h3
  linarith

set_option maxHeartbeats 2000000 in
/-- **The coordinate sizes.** -/
theorem sn_mt {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {Cm : ℝ} (hCm : 0 < Cm) (hδC : δ * (Cm + 1) ≤ 1) :
    let m : ℕ := ⌈Cm * logb 2 (1 / δ)⌉₊
    let t : ℕ := 2 * ⌊((d + 1 : ℕ) : ℝ) * δ ^ 24 / 2⌋₊
    1 ≤ m ∧ (m : ℝ) ≤ 2 * Cm / δ + 1 ∧ ((m + t : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * δ ^ 20 ∧ m + t ≤ d := by
  intro m t
  have hδ0 := h.δ0
  have hδ1 := h.δle1
  have hN := h.N_ge
  have hl : 0 < logb 2 (1 / δ) := Real.logb_pos (by norm_num) (by
    rw [lt_div_iff₀ hδ0]; have := h.δ1; linarith [show (1 : ℝ) / 10 ^ 100 < 1 by norm_num])
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    simp only [m]; rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have hm2 : (m : ℝ) ≤ 2 * Cm / δ + 1 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ Cm * logb 2 (1 / δ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left (logb_inv_le hδ0) hCm.le
    have e : Cm * (2 / δ) = 2 * Cm / δ := by ring
    simp only [m]; linarith
  have ht : (t : ℝ) ≤ ((d : ℝ) + 1) * δ ^ 24 := by
    have := Nat.floor_le (show 0 ≤ ((d + 1 : ℕ) : ℝ) * δ ^ 24 / 2 by positivity)
    simp only [t]; push_cast at this ⊢; linarith
  have hCδ : Cm ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
  have hmt : ((m + t : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * δ ^ 20 := by
    push_cast
    have a1 : 2 * Cm / δ + 1 ≤ 3 / δ ^ 2 := by
      have : 2 * Cm / δ ≤ 2 / δ ^ 2 := by
        rw [div_le_div_iff₀ hδ0 (by positivity)]
        have := mul_le_mul_of_nonneg_right hCδ (show 0 ≤ 2 * δ ^ 2 by positivity)
        have e : 1 / δ * (2 * δ ^ 2) = 2 * δ := by field_simp
        nlinarith
      have : 1 ≤ 1 / δ ^ 2 := h.inv_pow_ge 2 (by norm_num) (by norm_num)
      have e : (3 : ℝ) / δ ^ 2 = 2 / δ ^ 2 + 1 / δ ^ 2 := by ring
      linarith
    have a2 : 3 / δ ^ 2 ≤ ((d : ℝ) + 1) * δ ^ 20 / 2 := by
      have b1 : 1 / δ ^ 380 ≤ ((d : ℝ) + 1) * δ ^ 20 := h.pow_big 20 (by norm_num)
      have b2 : 6 / δ ^ 2 ≤ 1 / δ ^ 380 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have := h.small 2 380 (by norm_num) (C := 6) (by norm_num) (by norm_num); linarith
      have e : (6 : ℝ) / δ ^ 2 = 2 * (3 / δ ^ 2) := by ring
      linarith
    have a3 : ((d : ℝ) + 1) * δ ^ 24 ≤ ((d : ℝ) + 1) * δ ^ 20 / 2 := by
      have := h.small 20 24 (by norm_num) (C := 2) (by norm_num) (by norm_num)
      have : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
      nlinarith
    linarith
  refine ⟨hm1, hm2, hmt, ?_⟩
  have : ((m + t : ℕ) : ℝ) ≤ d := by
    have : ((d : ℝ) + 1) * δ ^ 20 ≤ ((d : ℝ) + 1) * (1 / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := h.small 0 20 (by norm_num) (C := 2) (by norm_num) (by norm_num); simp at this; linarith
    have := h.dr
    linarith
  exact_mod_cast this

set_option maxHeartbeats 4000000 in
/-- **The class-minimizer numerics** with `δN = 2·10^8 δ²`. -/
theorem sn_class2 {ε δ : ℝ} {d k : ℕ} (h : SNctx ε δ d) (hk1 : ((d : ℝ) + 1) / 128 < k)
    (hk2 : (k : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) + 1) - ((d : ℝ) + 1) * δ)) {sm : ℝ} {q : ℕ}
    (hsm0 : 0 ≤ sm) (hqs : (q : ℝ) * sm + 1 ≤ 269 * k / δ ^ 13) {u κ : ℝ} {sX : ℕ}
    (hu1 : 1 - 10 * δ ^ 4 ≤ u) (hu2 : u ≤ 2) (hκ : 2 * 10 ^ 10 / (((d : ℝ) + 1) * δ ^ 4) ≤ κ)
    (hsX : (sX : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) + 1) - δ * ((d : ℝ) + 1) / 2) + 1) :
    let sBig : ℕ := ⌊(2 : ℝ) ^ ((d : ℝ) - 2 * 10 ^ 8 * δ ^ 2 * d / 2) / 12⌋₊
    logb 2 (sBig * (1 + (1 + 8 * δ ^ 4) / u)) ≤ d - 2 * 10 ^ 8 * δ ^ 2 * d / 2 ∧
    1 + 8 * δ ^ 4 ≤ κ * (d - (1 + (1 + 8 * δ ^ 4) / u) * (d - 2 * 10 ^ 8 * δ ^ 2 * d / 2) / 2) ∧
    u * (2 * (q * sm + 1) + 2 * (100 * δ ^ 16 * k) + (d + 1) * (2 * k)) / (4 * δ ^ 4) + sX ≤ sBig ∧
    logb 2 (3 * (4 * sBig)) ≤ d - 2 * 10 ^ 8 * δ ^ 2 * d / 2 := by
  intro sBig
  have hδ0 := h.δ0
  have hδ1 := h.δle1
  set N : ℝ := (d : ℝ) + 1 with hNdef
  have hN := h.N_ge
  have hd := h.dr
  have hk : (1 : ℝ) ≤ k := by nlinarith
  set a : ℝ := (d : ℝ) - 2 * 10 ^ 8 * δ ^ 2 * d / 2 with ha
  set x : ℝ := N - δ * N / 2 with hx
  set T : ℝ := (2 : ℝ) ^ a with hT
  have hT0 : 0 < T := by positivity
  have hδ4 : 10 * δ ^ 4 ≤ 1 / 100 := by
    have := h.small 0 4 (by norm_num) (C := 1000) (by norm_num) (by norm_num); simp at this; linarith
  have hu0 : 0 < u := by linarith
  have hr : (1 + 8 * δ ^ 4) / u ≤ 1 + 20 * δ ^ 4 := by
    rw [div_le_iff₀ hu0]
    have : 0 ≤ δ ^ 4 := by positivity
    have h8 : 200 * δ ^ 8 ≤ 2 * δ ^ 4 := by
      have := h.small 4 8 (by norm_num) (C := 100) (by norm_num) (by norm_num); linarith
    nlinarith
  have hr0 : 0 ≤ (1 + 8 * δ ^ 4) / u := by positivity
  have hNδ : 24 ≤ N * δ := by
    have b1 : 1 / δ ^ 399 ≤ N * δ ^ 1 := h.pow_big 1 (by norm_num)
    rw [pow_one] at b1
    have := h.inv_pow_ge 399 (by norm_num) (C := 24) (by norm_num); linarith
  have hδ2 : N * δ ^ 2 ≤ N * δ / 4 := by
    have : δ ^ 2 ≤ δ / 4 := by
      have := h.small 1 2 (by norm_num) (C := 4) (by norm_num) (by norm_num); rw [pow_one] at this; linarith
    nlinarith
  have hδ8 : 2 * 10 ^ 8 * δ ^ 2 * N ≤ δ * N / 8 := by
    have : 2 * 10 ^ 8 * δ ^ 2 ≤ δ / 8 := by
      have := h.small 1 2 (by norm_num) (C := 16 * 10 ^ 8) (by norm_num) (by norm_num)
      rw [pow_one] at this; linarith
    nlinarith
  have hx0 : 0 ≤ x := by simp only [hx]; nlinarith
  -- `a ≥ x + N δ²`
  have hax : x + N * δ ^ 2 ≤ a := by
    have : 2 * 10 ^ 8 * δ ^ 2 * (d : ℝ) ≤ 2 * 10 ^ 8 * δ ^ 2 * N := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    simp only [hx, ha]; nlinarith
  have hpoly := sn_poly_le_two h 2 (by norm_num) (C := 100) (by
    have h2 : (2.7 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
    have : exp 9 = exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (100 : ℝ) ≤ 2.7 ^ 9 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 9) (by norm_num) 2 (by norm_num)
  rw [← hNdef] at hpoly
  have h2x : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow (by norm_num) hx0
  have hTx : (2 : ℝ) ^ x * (100 * N ^ 2) ≤ T := by
    have e : (2 : ℝ) ^ (x + N * δ ^ 2) = (2 : ℝ) ^ x * (2 : ℝ) ^ (N * δ ^ 2) := Real.rpow_add (by norm_num) _ _
    have := h.two_rpow_mono hax
    rw [e] at this
    have := mul_le_mul_of_nonneg_left hpoly (show (0 : ℝ) ≤ (2 : ℝ) ^ x by positivity)
    linarith
  -- `k N² ≤ 2^x`
  have hkx : (k : ℝ) * (100 * N ^ 2) ≤ (2 : ℝ) ^ x := by
    have h1 : (2 : ℝ) ^ (N - N * δ + N * δ ^ 2) ≤ (2 : ℝ) ^ x := h.two_rpow_mono (by simp only [hx]; nlinarith)
    have e : (2 : ℝ) ^ (N - N * δ + N * δ ^ 2) = (2 : ℝ) ^ (N - N * δ) * (2 : ℝ) ^ (N * δ ^ 2) :=
      Real.rpow_add (by norm_num) _ _
    rw [e] at h1
    have := mul_le_mul hk2 hpoly (by positivity) (by positivity)
    linarith
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have hT12 : 8 * (2 : ℝ) ^ x + 12 ≤ T / 12 := by nlinarith
  have hsB1 : T / 12 - 1 ≤ sBig := by
    have := Nat.lt_floor_add_one (T / 12)
    have e : (sBig : ℝ) = (⌊T / 12⌋₊ : ℝ) := rfl
    rw [e]; linarith
  have hsB2 : (sBig : ℝ) ≤ T / 12 := Nat.floor_le (by positivity)
  have hsB0 : (1 : ℝ) ≤ sBig := by linarith
  have hlogT : logb 2 T = a := by rw [hT, Real.logb_rpow (by norm_num) (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hlogT]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (sBig : ℝ) * (1 + (1 + 8 * δ ^ 4) / u) ≤ T / 12 * 3 :=
      mul_le_mul hsB2 (by linarith) (by positivity) (by positivity)
    linarith
  · set γ : ℝ := 2 * 10 ^ 8 * δ ^ 2 * d / 2 with hγ
    have hγd : γ ≤ d := by
      have : 2 * 10 ^ 8 * δ ^ 2 * (d : ℝ) ≤ 2 * 10 ^ 8 * δ ^ 2 * N := by
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      simp only [hγ]; nlinarith
    have hdpos : (0 : ℝ) ≤ d - γ := by linarith
    have h1 : (1 + (1 + 8 * δ ^ 4) / u) * (d - γ) / 2 ≤ (1 + 10 * δ ^ 4) * (d - γ) := by
      have := mul_le_mul_of_nonneg_right (show 1 + (1 + 8 * δ ^ 4) / u ≤ 2 + 20 * δ ^ 4 by linarith) hdpos
      linarith
    have h2 : γ / 2 ≤ d - (1 + 10 * δ ^ 4) * (d - γ) := by
      have : 10 * δ ^ 4 * (d : ℝ) ≤ γ / 2 := by
        have : 10 * δ ^ 4 ≤ 10 ^ 8 * δ ^ 2 / 2 := by
          have := h.small 2 4 (by norm_num) (C := 20) (by norm_num) (by norm_num); nlinarith
        simp only [hγ]; nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      have : 0 ≤ δ ^ 4 * γ := by simp only [hγ]; positivity
      nlinarith
    have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
    have h3 : 2 ≤ κ * (γ / 2) := by
      have : 2 * 10 ^ 10 / (N * δ ^ 4) * (γ / 2) ≤ κ * (γ / 2) :=
        mul_le_mul_of_nonneg_right hκ (by simp only [hγ]; positivity)
      have e : 2 * 10 ^ 10 / (N * δ ^ 4) * (γ / 2) = 10 ^ 18 * (d / N) / δ ^ 2 := by
        simp only [hγ]; field_simp <;> ring
      have h4 : (1 : ℝ) / 2 ≤ d / N := by rw [le_div_iff₀ (by positivity)]; linarith
      have h5 : 1 ≤ 1 / δ ^ 2 := h.inv_pow_ge 2 (by norm_num) (by norm_num)
      have : 10 ^ 18 * (d / N) / δ ^ 2 = 10 ^ 18 * (d / N) * (1 / δ ^ 2) := by ring
      nlinarith
    have h8 : 1 + 8 * δ ^ 4 ≤ 2 := by linarith
    have := mul_le_mul_of_nonneg_left (h2.trans (by linarith : d - (1 + 10 * δ ^ 4) * (d - γ) ≤
      d - (1 + (1 + 8 * δ ^ 4) / u) * (d - γ) / 2)) hκ0.le
    calc 1 + 8 * δ ^ 4 ≤ 2 := h8
      _ ≤ κ * (γ / 2) := h3
      _ ≤ _ := this
  · have hTb : 2 * ((q : ℝ) * sm + 1) + 2 * (100 * δ ^ 16 * k) + ((d : ℝ) + 1) * (2 * k) ≤ 3 * N * k := by
      have h1 : 2 * (269 * (k : ℝ) / δ ^ 13) + 200 * k ≤ N * k := by
        have hN13 : 1000 / δ ^ 13 ≤ N := by
          have b1 : 1 / δ ^ 387 ≤ N * δ ^ 13 := h.pow_big 13 (by norm_num)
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
    have hNδ4 : 1 / δ ^ 4 ≤ N := by
      have b1 : 1 / δ ^ 396 ≤ N * δ ^ 4 := h.pow_big 4 (by norm_num)
      have h2 : 1 / δ ^ 4 ≤ 1 / δ ^ 396 := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
      have h3 : N * δ ^ 4 ≤ N := by
        have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
        nlinarith
      linarith
    have hfin : 3 * N * k / (2 * δ ^ 4) ≤ (2 : ℝ) ^ x := by
      have e : 3 * N * k / (2 * δ ^ 4) = 3 / 2 * N * k * (1 / δ ^ 4) := by ring
      rw [e]
      have : 3 / 2 * N * k * (1 / δ ^ 4) ≤ 3 / 2 * N * k * N := by
        apply mul_le_mul_of_nonneg_left hNδ4 (by positivity)
      nlinarith
    have hsX' : (sX : ℝ) ≤ (2 : ℝ) ^ x + 1 := hsX
    linarith
  · rw [← hlogT]
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    linarith

end X1362
