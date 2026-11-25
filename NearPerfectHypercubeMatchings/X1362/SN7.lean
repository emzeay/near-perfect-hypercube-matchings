import X1362.SN6

set_option maxRecDepth 100000

/-!
# Survivor numerics, VII: the local lemma

With `tw = δ⁴`, `th = dβ/8`, `tg = λk/2`, `p = 2 exp(-Y)` for `Y = (d+1) δ^25 / 10^44`,
`xg = 1/4` and `pg` the McDiarmid bound of the global test on `ng ≤ 1080 k/δ^13` seeds, the
conditions `hT1`, `hT2`, `hp4`, `h1`, `h2` of `survReady_main'` hold (**`sn_lll`**).
-/

namespace X1362

open Real

namespace SNctx

variable {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d)
include h

lemma pow_big (j : ℕ) (hj : j ≤ 400) : 1 / δ ^ (400 - j) ≤ ((d : ℝ) + 1) * δ ^ j := by
  have hδ0 := h.δ0
  have hsplit : δ ^ 400 = δ ^ j * δ ^ (400 - j) := by rw [← pow_add]; congr 1; omega
  rw [div_le_iff₀ (by positivity)]
  have := h.Nδ
  rw [hsplit] at this; linarith

lemma S_le : 1 / (ε * δ) ≤ 1 / δ ^ 2 := by
  have hδ0 := h.δ0; have hε0 := h.ε0
  apply one_div_le_one_div_of_le (by positivity)
  have : δ ≤ ε := h.δs.trans (by have := h.ε0; linarith [div_le_self hε0.le (show (1:ℝ) ≤ 10 ^ 100 by norm_num)])
  nlinarith

lemma N_exp2 : (d : ℝ) + 1 ≤ exp (1 / δ ^ 2) := h.N_exp.trans (exp_le_exp.mpr h.S_le)

lemma inv_le_exp : 1 / δ ≤ exp (1 / δ) := by linarith [add_one_le_exp (1 / δ)]

/-- `1/δ^a ≥ C` for `C ≤ 10^100` and `a ≥ 1`. -/
lemma inv_pow_ge (a : ℕ) (ha : 1 ≤ a) {C : ℝ} (hC : C ≤ 10 ^ 100) : C ≤ 1 / δ ^ a := by
  have hδ0 := h.δ0
  have h1 : δ ^ a ≤ δ := by
    calc δ ^ a ≤ δ ^ 1 := pow_le_pow_of_le_one hδ0.le h.δle1 ha
      _ = δ := pow_one δ
  have h2 : 10 ^ 100 * δ ≤ 1 := by have := h.δ1; rw [le_div_iff₀ (by norm_num)] at this; linarith
  rw [le_div_iff₀ (by positivity)]
  rcases le_or_gt C 0 with hc | hc
  · nlinarith [pow_pos hδ0 a]
  · nlinarith

end SNctx

/-- The sizes `A = 8(L+1)+8`, `B = 4(L+1)+4`. -/
lemma sn_AB {δ : ℝ} (hδ0 : 0 < δ) {L : ℕ} (hL : (L : ℝ) + 1 ≤ 4 * 10 ^ 6 / δ ^ 3) :
    16 ≤ 8 * ((L + 1 : ℕ) : ℝ) + 8 ∧ 8 ≤ 4 * ((L + 1 : ℕ) : ℝ) + 4 ∧
    ((8 * ((L + 1 : ℕ) : ℝ) + 8) * δ ^ 3) ^ 2 * ((4 * ((L + 1 : ℕ) : ℝ) + 4) * δ ^ 3) ≤ 131072 * 10 ^ 18 ∧
    (4 * ((L + 1 : ℕ) : ℝ) + 4) * δ ^ 3 ≤ 4 * 10 ^ 7 ∧
    ((4 * (L + 1) + 3 : ℕ) : ℝ) ≤ 3 * 10 ^ 7 / δ ^ 3 := by
  have hL1 : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos L
  have hLc : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
  set A := 8 * ((L + 1 : ℕ) : ℝ) + 8
  set B := 4 * ((L + 1 : ℕ) : ℝ) + 4
  have h2 : ((L : ℝ) + 1) * δ ^ 3 ≤ 4 * 10 ^ 6 := by
    rw [le_div_iff₀ (by positivity)] at hL; linarith
  have hAδ : A * δ ^ 3 ≤ 64 * 10 ^ 6 := by
    have : A ≤ 16 * ((L : ℝ) + 1) := by simp only [A]; rw [hLc]; linarith
    nlinarith [pow_pos hδ0 3]
  have hBδ : B * δ ^ 3 ≤ 32 * 10 ^ 6 := by
    have : B ≤ 8 * ((L : ℝ) + 1) := by simp only [B]; rw [hLc]; linarith
    nlinarith [pow_pos hδ0 3]
  have hAδ0 : 0 ≤ A * δ ^ 3 := by have := pow_pos hδ0 3; simp only [A]; positivity
  have hBδ0 : 0 ≤ B * δ ^ 3 := by have := pow_pos hδ0 3; simp only [B]; positivity
  refine ⟨by simp only [A]; linarith, by simp only [B]; linarith, ?_, by linarith, ?_⟩
  · have h1 : (A * δ ^ 3) ^ 2 ≤ (64 * 10 ^ 6) ^ 2 := pow_le_pow_left₀ hAδ0 hAδ 2
    calc (A * δ ^ 3) ^ 2 * (B * δ ^ 3) ≤ (64 * 10 ^ 6) ^ 2 * (32 * 10 ^ 6) :=
          mul_le_mul h1 hBδ hBδ0 (by norm_num)
      _ = 131072 * 10 ^ 18 := by norm_num
  · push_cast
    have : (4 : ℝ) * ((L : ℝ) + 1) + 3 ≤ 7 * ((L : ℝ) + 1) := by
      have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
    have e : (3 * 10 ^ 7 : ℝ) / δ ^ 3 = 7 * (4 * 10 ^ 6 / δ ^ 3) + 2 * 10 ^ 6 / δ ^ 3 := by ring
    have : (0 : ℝ) ≤ 2 * 10 ^ 6 / δ ^ 3 := by positivity
    linarith

/-- The exponent `Y = (d+1) δ^25 / 10^44`. -/
lemma sn_Y {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) :
    2 * (5 * 10 ^ 8 / δ ^ 4) + 10 ≤ ((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44 ∧
    exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44)) ≤ 1 / 16 := by
  have hδ0 := h.δ0
  set Y := ((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44
  have hYbig : 1 / δ ^ 375 / 10 ^ 44 ≤ Y := by
    have := h.pow_big 25 (by norm_num)
    simp only [Y]; norm_num at this ⊢; linarith
  have hY4 : 10 ^ 50 / δ ^ 4 ≤ Y := by
    refine le_trans ?_ hYbig
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : δ ^ 375 * (10 ^ 44 * 10 ^ 50) ≤ δ ^ 4 := by
      have := h.small 4 375 (by norm_num) (C := 10 ^ 94) (by norm_num) (by norm_num); linarith
    linarith
  have a1 : 10 ≤ 10 ^ 40 / δ ^ 4 := by
    have := h.inv_pow_ge 4 (by norm_num) (C := 1) (by norm_num)
    rw [le_div_iff₀ (by positivity)] at this ⊢; nlinarith
  refine ⟨?_, ?_⟩
  · have e : (10 : ℝ) ^ 50 / δ ^ 4 = 10 ^ 40 / δ ^ 4 + (10 ^ 50 - 10 ^ 40) / δ ^ 4 := by ring
    have a2 : 2 * (5 * 10 ^ 8 / δ ^ 4) ≤ (10 ^ 50 - 10 ^ 40) / δ ^ 4 := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  · have a3 : (15 : ℝ) ≤ 10 ^ 50 / δ ^ 4 := by
      have := h.inv_pow_ge 4 (by norm_num) (C := 1) (by norm_num)
      rw [le_div_iff₀ (by positivity)] at this ⊢; nlinarith
    have h4 : (15 : ℝ) ≤ Y := by linarith
    have : (16 : ℝ) ≤ exp Y := by linarith [add_one_le_exp Y]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]; linarith

set_option maxHeartbeats 1000000 in
lemma sn_T1 {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {gm A B : ℝ} (hgm0 : 0 < gm)
    (hgm : gm ≤ 2 * 10 ^ 10 / (((d : ℝ) + 1) * δ ^ 4)) (hA0 : 16 ≤ A) (hB0 : 8 ≤ B)
    (hAB : (A * δ ^ 3) ^ 2 * (B * δ ^ 3) ≤ 131072 * 10 ^ 18) :
    2 * exp (-2 * (δ ^ 4) ^ 2 / (gm ^ 2 * A ^ 2 * ((d : ℝ) * B))) ≤
      2 * exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44)) := by
  have hδ0 := h.δ0
  have hd := h.dr
  set N : ℝ := (d : ℝ) + 1 with hNdef
  have hgN : gm * N * δ ^ 4 ≤ 2 * 10 ^ 10 := by
    rw [le_div_iff₀ (by positivity)] at hgm; linarith
  have hgN0 : 0 ≤ gm * N * δ ^ 4 := by positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hden : 0 < gm ^ 2 * A ^ 2 * ((d : ℝ) * B) := by
    have : (0 : ℝ) < d := by linarith
    positivity
  have e : -2 * (δ ^ 4) ^ 2 / (gm ^ 2 * A ^ 2 * ((d : ℝ) * B)) =
      -(2 * (δ ^ 4) ^ 2 / (gm ^ 2 * A ^ 2 * ((d : ℝ) * B))) := by ring
  rw [e, neg_le_neg_iff, le_div_iff₀ hden]
  have eY : N * δ ^ 25 / 10 ^ 44 * (gm ^ 2 * A ^ 2 * (N * B)) =
      δ ^ 8 * ((gm * N * δ ^ 4) ^ 2 * ((A * δ ^ 3) ^ 2 * (B * δ ^ 3))) / 10 ^ 44 := by ring
  have h1 : (gm * N * δ ^ 4) ^ 2 ≤ (2 * 10 ^ 10) ^ 2 := pow_le_pow_left₀ hgN0 hgN 2
  have h2 : (gm * N * δ ^ 4) ^ 2 * ((A * δ ^ 3) ^ 2 * (B * δ ^ 3)) ≤
      (2 * 10 ^ 10) ^ 2 * (131072 * 10 ^ 18) :=
    mul_le_mul h1 hAB (by positivity) (by positivity)
  have h3 : N * δ ^ 25 / 10 ^ 44 * (gm ^ 2 * A ^ 2 * ((d : ℝ) * B)) ≤
      N * δ ^ 25 / 10 ^ 44 * (gm ^ 2 * A ^ 2 * (N * B)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  rw [eY] at h3
  have h4 : δ ^ 8 * ((gm * N * δ ^ 4) ^ 2 * ((A * δ ^ 3) ^ 2 * (B * δ ^ 3))) / 10 ^ 44 ≤
      δ ^ 8 * ((2 * 10 ^ 10) ^ 2 * (131072 * 10 ^ 18)) / 10 ^ 44 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h5 : δ ^ 8 * ((2 * 10 ^ 10) ^ 2 * (131072 * 10 ^ 18)) / 10 ^ 44 ≤ 2 * (δ ^ 4) ^ 2 := by
    have : (δ ^ 4) ^ 2 = δ ^ 8 := by ring
    rw [this]; have := pow_pos hδ0 8; nlinarith
  linarith

set_option maxHeartbeats 1000000 in
lemma sn_T2 {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {A B : ℝ} (hA0 : 16 ≤ A) (hB0 : 8 ≤ B)
    (hAB : (A * δ ^ 3) ^ 2 * (B * δ ^ 3) ≤ 131072 * 10 ^ 18) :
    2 * exp (-2 * ((d : ℝ) * (δ ^ 2 / 40000) / 8) ^ 2 / (A ^ 2 * (((d + 1 : ℕ) : ℝ) * B))) ≤
      2 * exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44)) := by
  have hδ0 := h.δ0
  have hd := h.dr
  set N : ℝ := (d : ℝ) + 1 with hNdef
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have hNc : (((d + 1 : ℕ) : ℝ)) = N := by push_cast; rfl
  rw [hNc]
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hden : 0 < A ^ 2 * (N * B) := by positivity
  have e : -2 * ((d : ℝ) * (δ ^ 2 / 40000) / 8) ^ 2 / (A ^ 2 * (N * B)) =
      -(2 * ((d : ℝ) * (δ ^ 2 / 40000) / 8) ^ 2 / (A ^ 2 * (N * B))) := by ring
  rw [e, neg_le_neg_iff, le_div_iff₀ hden]
  have eY : N * δ ^ 25 / 10 ^ 44 * (A ^ 2 * (N * B)) = N ^ 2 * δ ^ 16 * ((A * δ ^ 3) ^ 2 * (B * δ ^ 3)) / 10 ^ 44 := by
    ring
  rw [eY]
  have h1 : N ^ 2 * δ ^ 16 * ((A * δ ^ 3) ^ 2 * (B * δ ^ 3)) / 10 ^ 44 ≤
      N ^ 2 * δ ^ 16 * (131072 * 10 ^ 18) / 10 ^ 44 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hAB (by positivity)
  have hNd : N ^ 2 ≤ 2 * (d : ℝ) ^ 2 := by simp only [hNdef]; nlinarith
  have h12 : δ ^ 16 * (131072 * 10 ^ 18) / 10 ^ 44 * 2 ≤ 2 * (δ ^ 2 / 40000 / 8) ^ 2 := by
    have : (δ ^ 2 / 40000 / 8) ^ 2 = δ ^ 4 / (40000 * 8) ^ 2 := by ring
    rw [this]
    have := h.small 4 16 (by norm_num) (C := 10 ^ 20) (by norm_num) (by norm_num)
    nlinarith
  have h2 : 2 * ((d : ℝ) * (δ ^ 2 / 40000) / 8) ^ 2 = (d : ℝ) ^ 2 * (2 * (δ ^ 2 / 40000 / 8) ^ 2) := by ring
  rw [h2]
  have h3 : N ^ 2 * δ ^ 16 * (131072 * 10 ^ 18) / 10 ^ 44 ≤
      (d : ℝ) ^ 2 * (δ ^ 16 * (131072 * 10 ^ 18) / 10 ^ 44 * 2) := by
    have : N ^ 2 * δ ^ 16 * (131072 * 10 ^ 18) / 10 ^ 44 = N ^ 2 * (δ ^ 16 * (131072 * 10 ^ 18) / 10 ^ 44) := by ring
    rw [this]
    have : 0 ≤ δ ^ 16 * (131072 * 10 ^ 18) / 10 ^ 44 := by positivity
    nlinarith
  have h4 := mul_le_mul_of_nonneg_left h12 (sq_nonneg (d : ℝ))
  linarith

set_option maxHeartbeats 2000000 in
/-- The dependency counts. -/
lemma sn_tail {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {L q : ℕ} (hL : (L : ℝ) + 1 ≤ 4 * 10 ^ 6 / δ ^ 3)
    (hq : (q : ℝ) ≤ 2 / δ ^ 12) :
    (((4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ) ≤
      exp (45 * 10 ^ 7 / δ ^ 4) ∧
    ((d : ℝ) + 1) * exp (45 * 10 ^ 7 / δ ^ 4) ≤ exp (5 * 10 ^ 8 / δ ^ 4) := by
  have hδ0 := h.δ0
  have hδ1 := h.δle1
  set N : ℝ := (d : ℝ) + 1 with hNdef
  obtain ⟨-, -, -, hBδ, hm⟩ := sn_AB hδ0 hL
  have hq1 : ((q + 1 : ℕ) : ℝ) ≤ exp (13 / δ) := by
    push_cast
    have h1 : (q : ℝ) + 1 ≤ 3 / δ ^ 12 := by
      have := h.inv_pow_ge 12 (by norm_num) (C := 1) (by norm_num)
      have e : (3 : ℝ) / δ ^ 12 = 2 / δ ^ 12 + 1 / δ ^ 12 := by ring
      linarith
    have h2 : 3 / δ ^ 12 ≤ (1 / δ) ^ 13 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : δ ^ 13 = δ ^ 12 * δ := by ring
      rw [this]
      have : 3 * δ ≤ 1 := by have := h.δ1; linarith [show (1 : ℝ) / 10 ^ 100 ≤ 1 / 3 by norm_num]
      nlinarith [pow_pos hδ0 12]
    have h3 : (1 / δ) ^ 13 ≤ exp (1 / δ) ^ 13 := pow_le_pow_left₀ (by positivity) h.inv_le_exp 13
    have e : exp (1 / δ) ^ 13 = exp (13 / δ) := by rw [← Real.exp_nat_mul]; congr 1; ring
    linarith
  have hqm : (((q + 1) ^ (4 * (L + 1) + 3) : ℕ) : ℝ) ≤ exp (39 * 10 ^ 7 / δ ^ 4) := by
    have h1 : (((q + 1) ^ (4 * (L + 1) + 3) : ℕ) : ℝ) ≤ exp (13 / δ) ^ (4 * (L + 1) + 3) := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hq1) _
    have e : exp (13 / δ) ^ (4 * (L + 1) + 3) = exp (((4 * (L + 1) + 3 : ℕ) : ℝ) * (13 / δ)) := by
      rw [← Real.exp_nat_mul]
    rw [e] at h1
    refine h1.trans (exp_le_exp.mpr ?_)
    have := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ 13 / δ by positivity)
    have e2 : 3 * 10 ^ 7 / δ ^ 3 * (13 / δ) = 39 * 10 ^ 7 / δ ^ 4 := by field_simp; ring
    linarith
  have hNe := h.N_exp2
  have hδ42 : 1 / δ ^ 2 ≤ 1 / δ ^ 4 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
  have hrest : ((4 * (L + 1) + 4 : ℕ) : ℝ) * ((2 * d + (d + 1) + 1 : ℕ) : ℝ) ≤ exp (6 * 10 ^ 7 / δ ^ 4) := by
    have h1 : ((4 * (L + 1) + 4 : ℕ) : ℝ) ≤ 4 * 10 ^ 7 / δ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]; push_cast at hBδ ⊢; linarith
    have h2 : ((2 * d + (d + 1) + 1 : ℕ) : ℝ) ≤ 3 * N := by push_cast; simp only [hNdef]; linarith
    have h3 : 4 * 10 ^ 7 / δ ^ 3 ≤ exp (4 * 10 ^ 7 / δ ^ 3) := by
      linarith [add_one_le_exp (4 * 10 ^ 7 / δ ^ 3)]
    have h4 : 3 * N ≤ exp (2 + 1 / δ ^ 2) := by
      rw [exp_add]
      have : (3 : ℝ) ≤ exp 2 := by have := add_one_le_exp 2; linarith
      exact mul_le_mul this hNe (by positivity) (exp_pos _).le
    have h5 : 4 * 10 ^ 7 / δ ^ 3 + (2 + 1 / δ ^ 2) ≤ 6 * 10 ^ 7 / δ ^ 4 := by
      have a1 : 4 * 10 ^ 7 / δ ^ 3 ≤ 4 * 10 ^ 7 / δ ^ 4 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        exact pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
      have a2 : 2 ≤ 1 / δ ^ 4 := h.inv_pow_ge 4 (by norm_num) (by norm_num)
      have e : (6 * 10 ^ 7 : ℝ) / δ ^ 4 = 4 * 10 ^ 7 / δ ^ 4 + 2 * 10 ^ 7 * (1 / δ ^ 4) := by ring
      nlinarith
    calc ((4 * (L + 1) + 4 : ℕ) : ℝ) * ((2 * d + (d + 1) + 1 : ℕ) : ℝ)
        ≤ exp (4 * 10 ^ 7 / δ ^ 3) * exp (2 + 1 / δ ^ 2) :=
          mul_le_mul (h1.trans h3) (h2.trans h4) (by positivity) (exp_pos _).le
      _ = exp (4 * 10 ^ 7 / δ ^ 3 + (2 + 1 / δ ^ 2)) := (exp_add _ _).symm
      _ ≤ _ := exp_le_exp.mpr h5
  have htail : (((4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ) ≤
      exp (45 * 10 ^ 7 / δ ^ 4) := by
    have e : (((4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ) =
        (((q + 1) ^ (4 * (L + 1) + 3) : ℕ) : ℝ) *
          (((4 * (L + 1) + 4 : ℕ) : ℝ) * ((2 * d + (d + 1) + 1 : ℕ) : ℝ)) := by push_cast; ring
    rw [e]
    calc _ ≤ exp (39 * 10 ^ 7 / δ ^ 4) * exp (6 * 10 ^ 7 / δ ^ 4) :=
          mul_le_mul hqm hrest (by positivity) (exp_pos _).le
      _ = exp (45 * 10 ^ 7 / δ ^ 4) := by rw [← exp_add]; congr 1; ring
  refine ⟨htail, ?_⟩
  calc N * exp (45 * 10 ^ 7 / δ ^ 4) ≤ exp (1 / δ ^ 4) * exp (45 * 10 ^ 7 / δ ^ 4) :=
        mul_le_mul_of_nonneg_right (hNe.trans (exp_le_exp.mpr hδ42)) (exp_pos _).le
    _ = exp ((45 * 10 ^ 7 + 1) / δ ^ 4) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := by
        apply exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 2000000 in
/-- The global exponent. -/
lemma sn_X3 {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {k ng : ℕ} (hk1 : ((d : ℝ) + 1) / 128 < k)
    (hng1 : 1 ≤ ng) (hng : (ng : ℝ) ≤ 1080 * k / δ ^ 13) {A B : ℝ} (hA0 : 16 ≤ A) (hB0 : 8 ≤ B)
    (hAB : (A * δ ^ 3) ^ 2 * (B * δ ^ 3) ≤ 131072 * 10 ^ 18) :
    16 * ng / (((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44) + 3 ≤
      2 * (δ ^ 16 * k / 2) ^ 2 / ((1 : ℝ) ^ 2 * A ^ 2 * ((ng : ℝ) * B)) := by
  have hδ0 := h.δ0
  have hN := h.N_ge
  set N : ℝ := (d : ℝ) + 1 with hNdef
  have hng0 : (1 : ℝ) ≤ ng := by exact_mod_cast hng1
  have hk : (1 : ℝ) ≤ k := by nlinarith
  have hA : 0 < A := by linarith
  have hB : 0 < B := by linarith
  have hden : 0 < (1 : ℝ) ^ 2 * A ^ 2 * ((ng : ℝ) * B) := by positivity
  have hngδ : (ng : ℝ) * δ ^ 13 ≤ 1080 * k := by
    rw [le_div_iff₀ (by positivity)] at hng; linarith
  have hX3b : k * δ ^ 54 / 10 ^ 27 ≤ 2 * (δ ^ 16 * k / 2) ^ 2 / ((1 : ℝ) ^ 2 * A ^ 2 * ((ng : ℝ) * B)) := by
    rw [le_div_iff₀ hden]
    have e : k * δ ^ 54 / 10 ^ 27 * ((1 : ℝ) ^ 2 * A ^ 2 * ((ng : ℝ) * B)) =
        (k : ℝ) * δ ^ 32 * (((A * δ ^ 3) ^ 2 * (B * δ ^ 3)) * ((ng : ℝ) * δ ^ 13)) / 10 ^ 27 := by ring
    rw [e]
    have h1 : ((A * δ ^ 3) ^ 2 * (B * δ ^ 3)) * ((ng : ℝ) * δ ^ 13) ≤ (131072 * 10 ^ 18) * (1080 * k) :=
      mul_le_mul hAB hngδ (by positivity) (by positivity)
    have h2 : (k : ℝ) * δ ^ 32 * (((A * δ ^ 3) ^ 2 * (B * δ ^ 3)) * ((ng : ℝ) * δ ^ 13)) / 10 ^ 27 ≤
        (k : ℝ) * δ ^ 32 * ((131072 * 10 ^ 18) * (1080 * k)) / 10 ^ 27 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (k : ℝ) * δ ^ 32 * ((131072 * 10 ^ 18) * (1080 * k)) / 10 ^ 27 ≤ 2 * (δ ^ 16 * k / 2) ^ 2 := by
      have : 2 * (δ ^ 16 * (k : ℝ) / 2) ^ 2 = (k : ℝ) * δ ^ 32 * (k / 2) := by ring
      rw [this]
      have : (k : ℝ) * δ ^ 32 * ((131072 * 10 ^ 18) * (1080 * k)) / 10 ^ 27 =
          (k : ℝ) * δ ^ 32 * (k * (131072 * 10 ^ 18 * 1080 / 10 ^ 27)) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : (131072 * 10 ^ 18 * 1080 / 10 ^ 27 : ℝ) ≤ 1 / 2 := by norm_num
      nlinarith
    linarith
  have hY0 : 0 < N * δ ^ 25 / 10 ^ 44 := by positivity
  have hYN : 16 * ng / (N * δ ^ 25 / 10 ^ 44) ≤ k * δ ^ 54 / 10 ^ 27 / 2 := by
    rw [div_le_iff₀ hY0]
    have hN92 : (10 : ℝ) ^ 76 ≤ N * δ ^ 92 :=
      le_trans (h.inv_pow_ge 308 (by norm_num) (by norm_num)) (h.pow_big 92 (by norm_num))
    have key : 16 * (ng : ℝ) * δ ^ 13 ≤ (k * δ ^ 54 / 10 ^ 27 / 2 * (N * δ ^ 25 / 10 ^ 44)) * δ ^ 13 := by
      have e : (k * δ ^ 54 / 10 ^ 27 / 2 * (N * δ ^ 25 / 10 ^ 44)) * δ ^ 13 =
          (k : ℝ) * (N * δ ^ 92) / (2 * 10 ^ 71) := by ring
      rw [e]
      have : (k : ℝ) * 10 ^ 76 ≤ (k : ℝ) * (N * δ ^ 92) := mul_le_mul_of_nonneg_left hN92 (by positivity)
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    exact le_of_mul_le_mul_right key (pow_pos hδ0 13)
  have h3 : 3 ≤ k * δ ^ 54 / 10 ^ 27 / 2 := by
    have h1 := h.pow_big 54 (by norm_num)
    have h2 : (10 : ℝ) ^ 40 ≤ 1 / δ ^ (400 - 54) := h.inv_pow_ge _ (by norm_num) (by norm_num)
    have : 0 < δ ^ 54 := by positivity
    have : N * δ ^ 54 ≤ 128 * (k * δ ^ 54) := by nlinarith
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by norm_num)]
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- **The local-lemma numerics.** -/
theorem sn_lll {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {k L q ng : ℕ}
    (hk1 : ((d : ℝ) + 1) / 128 < k) (hL : (L : ℝ) + 1 ≤ 4 * 10 ^ 6 / δ ^ 3)
    (hq : (q : ℝ) ≤ 2 / δ ^ 12) (hng1 : 1 ≤ ng) (hng : (ng : ℝ) ≤ 1080 * k / δ ^ 13)
    {gm : ℝ} (hgm0 : 0 < gm) (hgm : gm ≤ 2 * 10 ^ 10 / (((d : ℝ) + 1) * δ ^ 4)) :
    0 ≤ 2 * exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44)) ∧
    4 * (2 * exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44))) ≤ 1 ∧
    2 * exp (-2 * (δ ^ 4) ^ 2 / (gm ^ 2 * (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      ((d : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤ 2 * exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44)) ∧
    2 * exp (-2 * ((d : ℝ) * (δ ^ 2 / 40000) / 8) ^ 2 / ((8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      (((d + 1 : ℕ) : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤ 2 * exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44)) ∧
    2 * (2 * exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44))) *
      ((max d (d + 1) * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ) +
        1 / 4 ≤ 1 / 2 ∧
    2 * exp (-2 * (δ ^ 16 * k / 2) ^ 2 / ((1 : ℝ) ^ 2 * (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      ((ng : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤
      1 / 4 * (1 - 2 * (2 * exp (-(((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44)))) ^
        (ng * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1))) := by
  obtain ⟨hA0, hB0, hAB, -, -⟩ := sn_AB h.δ0 hL
  obtain ⟨hYΨ, hexpY⟩ := sn_Y h
  obtain ⟨htail, hNt⟩ := sn_tail h hL hq
  have hX3 := sn_X3 h hk1 hng1 hng hA0 hB0 hAB
  have hT1 := sn_T1 h hgm0 hgm hA0 hB0 hAB
  have hT2 := sn_T2 h hA0 hB0 hAB
  generalize ((d : ℝ) + 1) * δ ^ 25 / 10 ^ 44 = Y at hYΨ hexpY hX3 hT1 hT2 ⊢
  generalize hX : 2 * (δ ^ 16 * k / 2) ^ 2 / ((1 : ℝ) ^ 2 * (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      ((ng : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4))) = X3 at hX3
  have hΨ0 : 0 ≤ 5 * 10 ^ 8 / δ ^ 4 := by have := h.δ0; positivity
  generalize 5 * 10 ^ 8 / δ ^ 4 = Ψ at hYΨ hNt hΨ0
  generalize 45 * 10 ^ 7 / δ ^ 4 = Ψ' at htail hNt
  have hp0 : 0 ≤ 2 * exp (-Y) := by positivity
  have hp4 : 4 * (2 * exp (-Y)) ≤ 1 := by linarith
  have hY0 : 0 < Y := by linarith
  have hDl : ((max d (d + 1) * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ)
      ≤ exp Ψ := by
    have e : ((max d (d + 1) * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ) =
        ((max d (d + 1) : ℕ) : ℝ) *
          (((4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ) := by
      push_cast; ring
    have hmx : ((max d (d + 1) : ℕ) : ℝ) = (d : ℝ) + 1 := by
      rw [max_eq_right (Nat.le_succ d)]; push_cast; rfl
    rw [e, hmx]
    exact le_trans (mul_le_mul_of_nonneg_left htail (by positivity)) hNt
  have hDg : ((ng * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ)
      ≤ ng * exp Ψ := by
    have e : ((ng * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ) =
        (ng : ℝ) * (((4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ) := by
      push_cast; ring
    rw [e]
    have : exp Ψ' ≤ exp Ψ := by
      have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      nlinarith [exp_pos Ψ']
    exact mul_le_mul_of_nonneg_left (htail.trans this) (Nat.cast_nonneg _)
  generalize ((max d (d + 1) * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) : ℕ) : ℝ)
    = Dl at hDl ⊢
  generalize ng * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) = Dg at hDg ⊢
  refine ⟨hp0, hp4, hT1, hT2, ?_, ?_⟩
  · have h1 : 2 * (2 * exp (-Y)) * Dl ≤ 4 * exp (-Y) * exp Ψ := by
      have := mul_le_mul_of_nonneg_left hDl (show 0 ≤ 4 * exp (-Y) by positivity)
      linarith
    have h2 : 4 * exp (-Y) * exp Ψ ≤ 4 * exp (-10) := by
      rw [mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
    have h3 : exp (-10) ≤ 1 / 16 := by
      have : (16 : ℝ) ≤ exp 10 := by
        have h5 := add_one_le_exp 5
        have e : exp 10 = exp 5 * exp 5 := by rw [← exp_add]; norm_num
        nlinarith
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by norm_num)]; linarith
    linarith
  · have h4p : 4 * (2 * exp (-Y)) * Dg ≤ 8 * ng * exp (Ψ - Y) := by
      have := mul_le_mul_of_nonneg_left hDg (show 0 ≤ 8 * exp (-Y) by positivity)
      have e : 8 * exp (-Y) * (ng * exp Ψ) = 8 * ng * exp (Ψ - Y) := by
        rw [sub_eq_add_neg, exp_add]; ring
      linarith
    have hexpΨ : exp (Ψ - Y) ≤ 2 / Y := by
      have : Y / 2 ≤ exp (Y / 2) := by linarith [add_one_le_exp (Y / 2)]
      have h1 : exp (Ψ - Y) ≤ exp (-(Y / 2)) := exp_le_exp.mpr (by linarith)
      have h2 : exp (-(Y / 2)) ≤ 2 / Y := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) hY0]; linarith
      linarith
    have hfin : 4 * (2 * exp (-Y)) * Dg + 3 ≤ X3 := by
      have : 8 * (ng : ℝ) * exp (Ψ - Y) ≤ 8 * ng * (2 / Y) :=
        mul_le_mul_of_nonneg_left hexpΨ (by positivity)
      have e : 8 * (ng : ℝ) * (2 / Y) = 16 * ng / Y := by ring
      linarith
    have hl1 := exp_le_one_sub_pow hp0 hp4 Dg
    have h8 : (8 : ℝ) ≤ exp 3 := by
      have h2 : (2.7:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
      have : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3
    have e : -2 * (δ ^ 16 * k / 2) ^ 2 / ((1 : ℝ) ^ 2 * (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      ((ng : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4))) = -X3 := by rw [← hX]; ring
    rw [e]
    have : 8 * exp (-X3) ≤ exp (-(4 * (2 * exp (-Y)) * Dg)) := by
      calc 8 * exp (-X3) ≤ exp 3 * exp (-X3) := mul_le_mul_of_nonneg_right h8 (exp_pos _).le
        _ = exp (3 - X3) := by rw [← exp_add]; ring_nf
        _ ≤ _ := exp_le_exp.mpr (by linarith)
    have := mul_le_mul_of_nonneg_left hl1 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    linarith

end X1362
