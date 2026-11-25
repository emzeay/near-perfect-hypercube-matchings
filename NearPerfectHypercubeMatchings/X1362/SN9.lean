import X1362.SN8

/-!
# Survivor numerics, IX: the pools, the budget and the assignments

The numeric hypotheses of `survReady_main'` for the receiver pools and rearming
(`L0 = ⌊dβ/2⌋₊`, `ℓf = ⌈δ^{-9}⌉₊`, `tr = (d+1) δ^10`, `ξr = 1/ℓf + δ^10`), the switching
budget (**`sn_pools`**), and the assignments (`cf = 2`, `tw = eT = δ⁴`) given the shared
constraints `0 ≤ dem ≤ 1 + 3δ⁴`, `1 - 10δ⁴ ≤ u`, `2·10^10/((d+1)δ⁴) ≤ κ` and
`κ ((d+1-D) + sF + 1) ≤ δ⁴` (**`sn_assign`**); also `hJmax` from `2000 k/δ^13 ≤ Jmax`
(**`sn_Jmax`**).
-/

set_option maxRecDepth 100000

namespace X1362

open Real

set_option maxHeartbeats 4000000 in
/-- **The pools and the budget.** -/
theorem sn_pools {ε δ : ℝ} {d k : ℕ} (h : SNctx ε δ d) (hk1 : ((d : ℝ) + 1) / 128 < k) {D : ℕ}
    (hD6 : 6 ≤ D) (hDd : D ≤ d) (hDlo : ((d : ℝ) + 1) - 2 * ((d : ℝ) + 1) * δ ^ 20 ≤ D)
    {sm : ℝ} (hsm0 : 0 ≤ sm) (hqs : (⌈1 / δ ^ 12⌉₊ : ℝ) * sm + 1 ≤ 269 * k / δ ^ 13) :
    let q : ℕ := ⌈1 / δ ^ 12⌉₊
    let β : ℝ := δ ^ 2 / 40000
    let ρ : ℝ := δ ^ 40
    let kt : ℕ := (d + 1 - D) + ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ + ⌈1 / δ ^ 2⌉₊
    let L0 : ℕ := ⌊(d : ℝ) * β / 2⌋₊
    let ℓf : ℕ := ⌈1 / δ ^ 9⌉₊
    let tr : ℝ := ((d + 1 : ℕ) : ℝ) * δ ^ 10
    let ξr : ℝ := (((d + 1 : ℕ) : ℝ) / ℓf + tr) / ((d + 1 : ℕ) : ℝ)
    (L0 : ℝ) ≤ ((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * (β - 1 / q) - (d : ℝ) * β / 8 ∧
    0 < ℓf ∧ 0 < (d + 1 - D) + 2 * kt ∧
    ℓf * ((d + 1 - D) + 2 * kt) ≤ L0 - ((d + 1 - D) + ⌊2 * ρ * D⌋₊) ∧
    0 < tr ∧ ((d + 1 : ℕ) : ℝ) / ℓf + tr ≤ ξr * (d + 1 : ℕ) ∧
    Real.exp 1 * Real.exp (-2 * tr ^ 2 / (d + 1 : ℕ)) * (((d + 1) * ((d + 1 + 1) * (d + 1 + 1)) : ℕ) + 2) ≤ 1 ∧
    δ ^ 16 * k / 2 + 2 / q + 4 * (3 * 2 * ρ * (2 * (q * sm + 1) + 4 * (100 * δ ^ 16 * k))) +
      3 * 2 * ρ * (3 * (100 * δ ^ 16 * k)) + 1 ≤ ⌈δ ^ 16 * k⌉₊ := by
  intro q β ρ kt L0 ℓf tr ξr
  have hδ0 := h.δ0
  have hδ1 := h.δle1
  have hN := h.N_ge
  have hd := h.dr
  have hNc : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  set N : ℝ := (d : ℝ) + 1 with hNdef
  obtain ⟨hq1, hq2, hq0⟩ := sn_q h
  obtain ⟨-, -, -, -, hfl⟩ := sn_floor h
  have hk : (1 : ℝ) ≤ k := by nlinarith
  have hβ0 : 0 < β := by positivity
  -- `1/q ≤ β/10`
  have hq' : 1 / (q : ℝ) ≤ β / 10 := by
    have hqp : (0 : ℝ) < q := by exact_mod_cast hq0
    have h1 : 1 / (q : ℝ) ≤ δ ^ 12 := by
      rw [div_le_iff₀ hqp]
      have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ δ ^ 12 by positivity)
      have e : δ ^ 12 * (1 / δ ^ 12) = 1 := by field_simp
      linarith
    have h2 : δ ^ 12 ≤ δ ^ 2 / 400000 := by
      have := h.small 2 12 (by norm_num) (C := 400000) (by norm_num) (by norm_num); linarith
    simp only [β]; linarith
  have h3ξ : 3 * δ ^ 12 ≤ 1 / 10 := by
    have := h.small 0 12 (by norm_num) (C := 30) (by norm_num) (by norm_num); simp at this; linarith
  -- `D` facts
  have hDle : (((d + 1 - D : ℕ)) : ℝ) ≤ 2 * N * δ ^ 20 := by
    rw [Nat.cast_sub (by omega)]; push_cast; simp only [hNdef] at hDlo ⊢; linarith
  have hDr : (D : ℝ) ≤ N := by have : (D : ℝ) ≤ d := by exact_mod_cast hDd
                               linarith
  -- `kt ≤ 2Nδ^20 + 20Nδ^40 + 1/δ² + 2`
  have hkt : (kt : ℝ) ≤ 2 * N * δ ^ 20 + 20 * N * δ ^ 40 + 1 / δ ^ 2 + 2 := by
    simp only [kt]; push_cast
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ 20 * ((d : ℝ) + 1) * δ ^ 40 by positivity)
    have a2 := Nat.ceil_lt_add_one (show 0 ≤ 1 / δ ^ 2 by positivity)
    have : ((d + 1 - D : ℕ) : ℝ) ≤ 2 * N * δ ^ 20 := hDle
    push_cast at this
    linarith
  -- `ℓf ≤ 2/δ^9`
  have hℓf1 : 1 / δ ^ 9 ≤ (ℓf : ℝ) := Nat.le_ceil _
  have hℓf2 : (ℓf : ℝ) ≤ 2 / δ ^ 9 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 1 / δ ^ 9 by positivity)
    have h1 : 1 ≤ 1 / δ ^ 9 := h.inv_pow_ge 9 (by norm_num) (by norm_num)
    have e : (2 : ℝ) / δ ^ 9 = 1 / δ ^ 9 + 1 / δ ^ 9 := by ring
    simp only [ℓf]; linarith
  have hℓf0 : 0 < ℓf := by
    have : (0 : ℝ) < ℓf := lt_of_lt_of_le (by positivity) hℓf1
    exact_mod_cast this
  refine ⟨?_, hℓf0, by omega, ?_, by simp only [tr]; positivity, ?_, ?_, ?_⟩
  · -- `hL0`
    have hL0r : (L0 : ℝ) ≤ (d : ℝ) * β / 2 := Nat.floor_le (by positivity)
    have hb : 9 / 10 * β ≤ β - 1 / q := by linarith
    have hdd : 9 / 10 * (d : ℝ) ≤ ((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) := by nlinarith
    have : 9 / 10 * (d : ℝ) * (9 / 10 * β) ≤ ((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * (β - 1 / q) :=
      mul_le_mul hdd hb (by positivity) (by positivity)
    nlinarith
  · -- `hCc`
    have hL0r : (d : ℝ) * β / 2 - 1 ≤ L0 := by
      have := Nat.lt_floor_add_one ((d : ℝ) * β / 2); simp only [L0]; linarith
    have hρD : (⌊2 * ρ * D⌋₊ : ℝ) ≤ 2 * N * δ ^ 40 := by
      have := Nat.floor_le (show 0 ≤ 2 * ρ * (D : ℝ) by simp only [ρ]; positivity)
      have : 2 * ρ * (D : ℝ) ≤ 2 * δ ^ 40 * N := by
        simp only [ρ]; exact mul_le_mul_of_nonneg_left hDr (by positivity)
      linarith
    have hX : (((d + 1 - D) + 2 * kt : ℕ) : ℝ) ≤ 7 * N * δ ^ 20 + 3 / δ ^ 2 := by
      push_cast
      have : ((d + 1 - D : ℕ) : ℝ) ≤ 2 * N * δ ^ 20 := hDle
      push_cast at this
      have h40 : 40 * N * δ ^ 40 ≤ N * δ ^ 20 := by
        have := h.small 20 40 (by norm_num) (C := 40) (by norm_num) (by norm_num)
        nlinarith
      have h4 : 4 ≤ 1 / δ ^ 2 := h.inv_pow_ge 2 (by norm_num) (by norm_num)
      have e : (3 : ℝ) / δ ^ 2 = 2 * (1 / δ ^ 2) + 1 / δ ^ 2 := by ring
      linarith
    have hX0 : (0 : ℝ) ≤ (((d + 1 - D) + 2 * kt : ℕ) : ℝ) := Nat.cast_nonneg _
    have hprod : (ℓf : ℝ) * (((d + 1 - D) + 2 * kt : ℕ) : ℝ) ≤ 14 * N * δ ^ 11 + 6 / δ ^ 11 := by
      have := mul_le_mul hℓf2 hX hX0 (by positivity)
      have e : 2 / δ ^ 9 * (7 * N * δ ^ 20 + 3 / δ ^ 2) = 14 * N * δ ^ 11 + 6 / δ ^ 11 := by
        field_simp <;> ring
      linarith
    have hkey : 14 * N * δ ^ 11 + 6 / δ ^ 11 + 2 * N * δ ^ 20 + 2 * N * δ ^ 40 ≤ (d : ℝ) * β / 2 - 1 := by
      have hdN : N / 2 ≤ (d : ℝ) := by simp only [hNdef]; linarith
      have hb : N * δ ^ 2 / 160000 ≤ (d : ℝ) * β / 2 := by
        simp only [β]; nlinarith [pow_pos hδ0 2]
      have a1 : 14 * N * δ ^ 11 + 2 * N * δ ^ 20 + 2 * N * δ ^ 40 ≤ N * δ ^ 2 / 320000 := by
        have b1 := h.small 2 11 (by norm_num) (C := 18 * 320000) (by norm_num) (by norm_num)
        have b2 : δ ^ 20 ≤ δ ^ 11 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
        have b3 : δ ^ 40 ≤ δ ^ 11 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
        have : 0 ≤ N := by linarith
        nlinarith
      have a2 : 6 / δ ^ 11 + 1 ≤ N * δ ^ 2 / 320000 := by
        have b1 : 1 / δ ^ 398 ≤ N * δ ^ 2 := h.pow_big 2 (by norm_num)
        have b2 : 7 * 320000 / δ ^ 11 ≤ 1 / δ ^ 398 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := h.small 11 398 (by norm_num) (C := 7 * 320000) (by norm_num) (by norm_num)
          linarith
        have b3 : 1 ≤ 1 / δ ^ 11 := h.inv_pow_ge 11 (by norm_num) (by norm_num)
        have e : 7 * 320000 / δ ^ 11 = 320000 * (6 / δ ^ 11 + 1 / δ ^ 11) := by ring
        rw [le_div_iff₀ (by norm_num)]
        linarith
      linarith
    have hreal : (ℓf : ℝ) * (((d + 1 - D) + 2 * kt : ℕ) : ℝ) + (((d + 1 - D : ℕ) : ℝ) + ⌊2 * ρ * D⌋₊) ≤ L0 := by
      have : ((d + 1 - D : ℕ) : ℝ) ≤ 2 * N * δ ^ 20 := hDle
      linarith
    have hnat : ℓf * ((d + 1 - D) + 2 * kt) + ((d + 1 - D) + ⌊2 * ρ * D⌋₊) ≤ L0 := by
      exact_mod_cast hreal
    omega
  · -- `hξr`
    have hNp : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by rw [hNc]; linarith
    simp only [ξr]; rw [div_mul_cancel₀ _ hNp.ne']
  · -- `hLr`
    have hS := h.S_ge
    have hNe := h.N_exp
    set S := 1 / (ε * δ)
    have hb := h.big 20 (by norm_num)
    rw [← hNdef] at hb hNe
    have e10 : 10 ^ 100 / (ε * δ) = 10 ^ 100 * S := by simp only [S]; ring
    rw [e10] at hb
    have hc : (((d + 1) * ((d + 1 + 1) * (d + 1 + 1)) : ℕ) : ℝ) + 2 ≤ 8 * N ^ 3 := by
      push_cast; simp only [hNdef]; nlinarith
    have h8 : 8 * N ^ 3 ≤ exp (3 + 3 * S) := by
      rw [exp_add]
      have : (8 : ℝ) ≤ exp 3 := by
        have h2 : (2.7:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
        have : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]
        calc (8 : ℝ) ≤ 2.7 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3
      have h3 : N ^ 3 ≤ exp (3 * S) := by
        calc N ^ 3 ≤ exp S ^ 3 := pow_le_pow_left₀ (by positivity) hNe 3
          _ = exp (3 * S) := by rw [← Real.exp_nat_mul]; norm_num
      exact mul_le_mul this h3 (by positivity) (exp_pos _).le
    have htr : -2 * tr ^ 2 / ((d + 1 : ℕ) : ℝ) = -(2 * N * δ ^ 20) := by
      simp only [tr]; rw [hNc]; field_simp <;> ring
    rw [htr]
    calc exp 1 * exp (-(2 * N * δ ^ 20)) * ((((d + 1) * ((d + 1 + 1) * (d + 1 + 1)) : ℕ) : ℝ) + 2)
        ≤ exp 1 * exp (-(2 * N * δ ^ 20)) * exp (3 + 3 * S) := by
          apply mul_le_mul_of_nonneg_left (hc.trans h8) (by positivity)
      _ = exp (1 + -(2 * N * δ ^ 20) + (3 + 3 * S)) := by rw [← exp_add, ← exp_add]
      _ ≤ exp 0 := exp_le_exp.mpr (by nlinarith)
      _ = 1 := exp_zero
  · -- `hbud`
    have hlk : δ ^ 16 * (k : ℝ) ≤ ⌈δ ^ 16 * k⌉₊ := Nat.le_ceil _
    have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    have h2q : 2 / (q : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hqs' : (q : ℝ) * sm + 1 ≤ 269 * k / δ ^ 13 := hqs
    have h16 : δ ^ 16 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have hA : 4 * (3 * 2 * ρ * (2 * ((q : ℝ) * sm + 1) + 4 * (100 * δ ^ 16 * k))) +
        3 * 2 * ρ * (3 * (100 * δ ^ 16 * k)) ≤ δ ^ 16 * k / 4 := by
      have hρ : ρ = δ ^ 40 := rfl
      have a1 : 2 * ((q : ℝ) * sm + 1) + 4 * (100 * δ ^ 16 * k) ≤ 938 * k / δ ^ 13 := by
        have : 400 * δ ^ 16 * (k : ℝ) ≤ 400 * k / δ ^ 13 := by
          rw [le_div_iff₀ (by positivity)]
          have : δ ^ 16 * δ ^ 13 ≤ 1 := by
            rw [← pow_add]; exact pow_le_one₀ hδ0.le hδ1
          nlinarith
        have e : (938 : ℝ) * k / δ ^ 13 = 2 * (269 * k / δ ^ 13) + 400 * k / δ ^ 13 := by ring
        linarith
      have a2 : 24 * ρ * (938 * k / δ ^ 13) ≤ δ ^ 16 * k / 8 := by
        have e : 24 * ρ * (938 * (k : ℝ) / δ ^ 13) = 22512 * δ ^ 27 * k := by
          rw [hρ]; field_simp <;> ring
        rw [e]
        have := h.small 16 27 (by norm_num) (C := 22512 * 8) (by norm_num) (by norm_num)
        nlinarith
      have a3 : 1800 * ρ * δ ^ 16 * k ≤ δ ^ 16 * k / 8 := by
        have := h.small 16 56 (by norm_num) (C := 1800 * 8) (by norm_num) (by norm_num)
        have e : 1800 * ρ * δ ^ 16 * (k : ℝ) = 1800 * δ ^ 56 * k := by rw [hρ]; ring
        rw [e]; nlinarith
      have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
      have := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 24 * ρ by positivity)
      nlinarith
    have h3 : 3 ≤ δ ^ 16 * k / 4 := by
      have := h.pow_big 16 (by norm_num)
      have h2 : (10 : ℝ) ^ 4 ≤ 1 / δ ^ (400 - 16) := h.inv_pow_ge _ (by norm_num) (by norm_num)
      have : 0 < δ ^ 16 := by positivity
      have : N * δ ^ 16 ≤ 128 * (k * δ ^ 16) := by nlinarith
      nlinarith
    linarith

set_option maxHeartbeats 4000000 in
/-- **The assignment numerics.** -/
theorem sn_assign {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {ℓ2 ℓa : ℕ}
    (hℓ2 : (ℓ2 : ℝ) ≤ 2 * ((d : ℝ) + 1) * δ ^ 9 + 3 / δ ^ 2)
    {dem u κ : ℝ} (hdem : dem ≤ 1 + 3 * δ ^ 4) (hu1 : 1 - 10 * δ ^ 4 ≤ u)
    (hκ : 2 * 10 ^ 10 / (((d : ℝ) + 1) * δ ^ 4) ≤ κ) (hκa : κ * ℓa ≤ δ ^ 4) :
    let q : ℕ := ⌈1 / δ ^ 12⌉₊
    let β : ℝ := δ ^ 2 / 40000
    let gm : ℝ := max (8 / d / β ^ 2) (2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * β))
    let dZ0 : ℝ := 1 + 16 * δ ^ 4 - δ ^ 4 - 1 / q * (d * (8 / d / β ^ 2))
    let u0 : ℝ := 1 - 16 * δ ^ 4 + δ ^ 4 + 1 / q * (d * (8 / d / β ^ 2)) +
      ⌊3 * δ ^ 12 * d⌋₊ * (2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * β))
    gm ≤ κ ∧ dZ0 ≤ 2 * (1 - 1 / (q * β)) - δ ^ 4 ∧ 0 ≤ u0 ∧
    dem ≤ dZ0 - gm * ((ℓ2 + ℓa : ℕ) : ℝ) ∧ dem ≤ 1 + 4 * δ ^ 4 - κ * ℓa ∧ u0 + gm * ℓ2 ≤ u := by
  intro q β gm dZ0 u0
  have hδ0 := h.δ0
  have hδ1 := h.δle1
  have hd := h.dr
  set N : ℝ := (d : ℝ) + 1 with hNdef
  obtain ⟨hgm1, hgm2, hgm3⟩ := sn_gm h
  obtain ⟨hq1, hq2, hq0⟩ := sn_q h
  obtain ⟨hfl1, hfl2, -, hfl4, -⟩ := sn_floor h
  have hqp : (0 : ℝ) < q := by exact_mod_cast hq0
  have hβ0 : 0 < β := by positivity
  have hgm0 : 0 < gm := lt_of_lt_of_le (by positivity) hgm1
  have hgmκ : gm ≤ κ := hgm2.trans hκ
  -- `1/q · (d · (8/d/β²)) ≤ δ⁴/4`
  have hq12 : 1 / (q : ℝ) ≤ δ ^ 12 := by
    rw [div_le_iff₀ hqp]
    have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ δ ^ 12 by positivity)
    have e : δ ^ 12 * (1 / δ ^ 12) = 1 := by field_simp
    linarith
  have hT8 : 1 / (q : ℝ) * ((d : ℝ) * (8 / d / β ^ 2)) ≤ δ ^ 4 / 4 := by
    have e1 : (d : ℝ) * (8 / d / β ^ 2) = 12800000000 / δ ^ 4 := by
      simp only [β]; field_simp <;> ring
    rw [e1]
    have h1 : 1 / (q : ℝ) * (12800000000 / δ ^ 4) ≤ δ ^ 12 * (12800000000 / δ ^ 4) :=
      mul_le_mul_of_nonneg_right hq12 (by positivity)
    have e2 : δ ^ 12 * (12800000000 / δ ^ 4) = 12800000000 * δ ^ 8 := by field_simp <;> ring
    have h2 := h.small 4 8 (by norm_num) (C := 4 * 12800000000) (by norm_num) (by norm_num)
    linarith
  have hT8' : 0 ≤ 1 / (q : ℝ) * ((d : ℝ) * (8 / d / β ^ 2)) := by positivity
  -- `gm ℓ2 ≤ δ⁴/2`
  have hN0 : N ≠ 0 := by have := h.N_ge; rw [hNdef]; positivity
  have hgℓ2 : gm * ℓ2 ≤ δ ^ 4 / 2 := by
    have h1 : gm * ℓ2 ≤ 2 * 10 ^ 10 / (N * δ ^ 4) * (2 * N * δ ^ 9 + 3 / δ ^ 2) :=
      mul_le_mul hgm2 hℓ2 (Nat.cast_nonneg _) (by positivity)
    have e : 2 * 10 ^ 10 / (N * δ ^ 4) * (2 * N * δ ^ 9 + 3 / δ ^ 2) =
        4 * 10 ^ 10 * δ ^ 5 + 6 * 10 ^ 10 / (N * δ ^ 6) := by
      field_simp <;> ring
    have h2 : 4 * 10 ^ 10 * δ ^ 5 ≤ δ ^ 4 / 4 := by
      have := h.small 4 5 (by norm_num) (C := 16 * 10 ^ 10) (by norm_num) (by norm_num); linarith
    have h3 : 6 * 10 ^ 10 / (N * δ ^ 6) ≤ δ ^ 4 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have b1 := h.pow_big 10 (by norm_num)
      rw [← hNdef] at b1
      have b2 : (10 : ℝ) ^ 12 ≤ 1 / δ ^ (400 - 10) := h.inv_pow_ge _ (by norm_num) (by norm_num)
      have e2 : δ ^ 4 * (N * δ ^ 6) = N * δ ^ 10 := by ring
      rw [e2]; linarith
    linarith
  have hgℓa : gm * ℓa ≤ δ ^ 4 := le_trans (mul_le_mul_of_nonneg_right hgmκ (Nat.cast_nonneg _)) hκa
  have hδ4 : δ ^ 4 ≤ 1 / 1000 := by
    have := h.small 0 4 (by norm_num) (C := 1000) (by norm_num) (by norm_num); simp at this; linarith
  -- the fixed term of `u0`
  have hfix : (⌊3 * δ ^ 12 * d⌋₊ : ℝ) * (2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * β)) ≤ δ ^ 4 / 4 := by
    have hNp : (0 : ℝ) < ((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) := by linarith
    have h1 : 2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * β) ≤ 2 / ((d / 2) * β) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hfl4 hβ0.le)
    have h2 : (⌊3 * δ ^ 12 * d⌋₊ : ℝ) * (2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * β)) ≤
        3 * δ ^ 12 * d * (2 / ((d / 2) * β)) :=
      mul_le_mul hfl1 h1 (by positivity) (by positivity)
    have e : 3 * δ ^ 12 * (d : ℝ) * (2 / ((d / 2) * β)) = 480000 * δ ^ 10 := by
      simp only [β]; field_simp <;> ring
    have h3 := h.small 4 10 (by norm_num) (C := 4 * 480000) (by norm_num) (by norm_num)
    linarith
  have hfix0 : 0 ≤ (⌊3 * δ ^ 12 * d⌋₊ : ℝ) * (2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * β)) := by
    positivity
  refine ⟨hgmκ, ?_, ?_, ?_, ?_, ?_⟩
  · have hqβ : 1 / ((q : ℝ) * β) ≤ 1 / 4 := by
      have hq' : (4 : ℝ) ≤ β * q := by
        have a1 : β * (1 / δ ^ 12) ≤ β * q := mul_le_mul_of_nonneg_left hq1 hβ0.le
        have e : β * (1 / δ ^ 12) = 1 / (40000 * δ ^ 10) := by simp only [β]; field_simp
        have a2 : 160000 * δ ^ 10 ≤ 1 := by
          have := h.small 0 10 (by norm_num) (C := 160000) (by norm_num) (by norm_num); simpa using this
        have a3 : 4 ≤ 1 / (40000 * δ ^ 10) := by rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    simp only [dZ0]; linarith
  · simp only [u0]; linarith
  · have e : (((ℓ2 + ℓa : ℕ) : ℝ)) = (ℓ2 : ℝ) + ℓa := by push_cast; ring
    rw [e, mul_add]
    simp only [dZ0]; linarith
  · linarith
  · simp only [u0]; linarith

/-- **`hJmax`.** -/
lemma sn_Jmax {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10) {k : ℕ} {q : ℕ} {sm : ℝ}
    (hqs : (q : ℝ) * sm + 1 ≤ 269 * k / δ ^ 13) {Jmax : ℕ} (hJ : 2000 * (k : ℝ) / δ ^ 13 ≤ Jmax) :
    3 * (2 * (q * sm + 1) + 4 * (100 * δ ^ 16 * k)) + 2 * (100 * δ ^ 16 * k) ≤ (Jmax : ℝ) := by
  have h1 : 1400 * δ ^ 16 * (k : ℝ) ≤ 386 * k / δ ^ 13 := by
    rw [le_div_iff₀ (by positivity)]
    have : δ ^ 16 * δ ^ 13 ≤ 1 / 10 := by
      rw [← pow_add]; exact (pow_le_of_le_one hδ0.le (by linarith) (by norm_num)).trans hδ1
    have h := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1400 * k by positivity)
    linarith
  calc 3 * (2 * ((q : ℝ) * sm + 1) + 4 * (100 * δ ^ 16 * k)) + 2 * (100 * δ ^ 16 * k)
      = 6 * ((q : ℝ) * sm + 1) + 1400 * δ ^ 16 * k := by ring
    _ ≤ 6 * (269 * k / δ ^ 13) + 386 * k / δ ^ 13 := by linarith
    _ = 2000 * k / δ ^ 13 := by ring
    _ ≤ Jmax := hJ

end X1362
