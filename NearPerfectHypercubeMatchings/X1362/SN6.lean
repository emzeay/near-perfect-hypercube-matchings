import X1362.SN5
import X1362.SM3

/-!
# Survivor numerics, VI: the witness, the calibration and the weights

The context `SNctx ε δ d` (`δ ≤ ε/10^100`, `1 ≤ (d+1) δ^400`, `log (d+1) ≤ 1/(εδ)`) and the
numeric hypotheses of `survReady_main'` for the witness (`λ = δ^16`, `ξ = δ^12`, `β = δ²/40000`),
the calibration (`q = ⌈δ^{-12}⌉₊`, `η = β/(8(q+1))`, `L = ⌈(4/β) log(1/η)⌉₊`) and the bounds
on `smPb` and on the normalized weight cap `gm` used afterwards.
-/

set_option maxRecDepth 100000

namespace X1362

open Real

/-- The survivor regime context. -/
structure SNctx (ε δ : ℝ) (d : ℕ) : Prop where
  ε0 : 0 < ε
  ε1 : ε ≤ 1
  δ0 : 0 < δ
  δs : δ ≤ ε / 10 ^ 100
  Nδ : 1 ≤ ((d : ℝ) + 1) * δ ^ 400
  Λ : log ((d : ℝ) + 1) ≤ 1 / (ε * δ)

namespace SNctx

variable {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d)
include h

lemma δ1 : δ ≤ 1 / 10 ^ 100 :=
  h.δs.trans (div_le_div_of_nonneg_right h.ε1 (by norm_num))

lemma δle1 : δ ≤ 1 := h.δ1.trans (by norm_num)

lemma big (j : ℕ) (hj : j ≤ 398) : 10 ^ 100 / (ε * δ) ≤ ((d : ℝ) + 1) * δ ^ j :=
  sn_big h.δ0 h.ε0 h.ε1 h.δs h.Nδ j hj

lemma S_pos : 0 < 1 / (ε * δ) := by have := h.ε0; have := h.δ0; positivity

lemma invδ : 1 / δ ≤ 1 / (ε * δ) := by
  have := h.ε0; have := h.δ0
  apply one_div_le_one_div_of_le (by positivity)
  have := h.ε1; nlinarith

lemma S_ge : 10 ^ 100 ≤ 1 / (ε * δ) := by
  have h1 : 10 ^ 100 ≤ 1 / δ := by
    rw [le_div_iff₀ h.δ0]; have := h.δ1; rw [le_div_iff₀ (by norm_num)] at this; linarith
  exact h1.trans h.invδ

lemma N_ge : 10 ^ 100 ≤ (d : ℝ) + 1 := by
  have h1 := h.big 0 (by norm_num)
  rw [pow_zero, mul_one] at h1
  have h2 := h.S_ge
  have h3 : 10 ^ 100 ≤ 10 ^ 100 / (ε * δ) := by
    rw [le_div_iff₀ (by have := h.ε0; have := h.δ0; positivity)]
    have : ε * δ ≤ 1 := by have := h.ε1; have := h.δle1; have := h.δ0; nlinarith
    nlinarith
  linarith

lemma d1 : 1 ≤ d := by
  have := h.N_ge
  by_contra hc; push Not at hc
  have : d = 0 := by omega
  subst this; norm_num at *

lemma dr : (10 : ℝ) ^ 99 ≤ d := by have := h.N_ge; linarith

lemma N_exp : (d : ℝ) + 1 ≤ exp (1 / (ε * δ)) := by
  have hN : 0 < (d : ℝ) + 1 := by positivity
  calc (d : ℝ) + 1 = exp (log ((d : ℝ) + 1)) := (exp_log hN).symm
    _ ≤ _ := exp_le_exp.mpr h.Λ

lemma invδ_exp : 1 / δ ≤ exp (1 / (ε * δ)) :=
  h.invδ.trans (by linarith [add_one_le_exp (1 / (ε * δ))])

/-- `δ^j ≤ δ^i` for `i ≤ j`, scaled: `C δ^j ≤ δ^i` when `C ≤ 10^100` and `i < j`. -/
lemma small (i j : ℕ) (hij : i < j) {C : ℝ} (hC : C ≤ 10 ^ 100) (hC0 : 0 ≤ C) : C * δ ^ j ≤ δ ^ i := by
  have hδ0 := h.δ0
  have h1 : δ ^ j ≤ δ ^ i * δ := by
    rw [← pow_succ]; exact pow_le_pow_of_le_one hδ0.le h.δle1 (by omega)
  have h2 : C * δ ≤ 1 := by
    have := h.δ1
    calc C * δ ≤ 10 ^ 100 * (1 / 10 ^ 100) := mul_le_mul hC this hδ0.le (by norm_num)
      _ = 1 := by norm_num
  calc C * δ ^ j ≤ C * (δ ^ i * δ) := mul_le_mul_of_nonneg_left h1 hC0
    _ = δ ^ i * (C * δ) := by ring
    _ ≤ δ ^ i * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = δ ^ i := mul_one _

end SNctx

/-- `exp(x/2) ≤ 2^x` for `x ≥ 0`. -/
lemma exp_half_le_two_rpow {x : ℝ} (hx : 0 ≤ x) : exp (x / 2) ≤ (2 : ℝ) ^ x := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  apply exp_le_exp.mpr
  have := Real.log_two_gt_d9
  nlinarith

/-! ### The witness -/

section witness

variable {ε δ : ℝ} {d k : ℕ} (h : SNctx ε δ d)
include h

lemma sn_lam : 0 < δ ^ 16 ∧ 200 * δ ^ 16 ≤ 1 ∧ 384 * δ ^ 16 ≤ δ ^ 12 ∧ δ ^ 12 ≤ 1 := by
  have := h.δ0
  refine ⟨by positivity, ?_, h.small 12 16 (by norm_num) (by norm_num) (by norm_num), ?_⟩
  · have := h.small 0 16 (by norm_num) (C := 200) (by norm_num) (by norm_num); simpa using this
  · exact pow_le_one₀ h.δ0.le h.δle1

lemma sn_ξd : 36 ≤ δ ^ 12 * d := by
  have h1 := h.big 12 (by norm_num)
  have h2 := h.S_ge
  have h3 : δ ^ 12 ≤ 1 := pow_le_one₀ h.δ0.le h.δle1
  have h4 : 10 ^ 100 ≤ 10 ^ 100 / (ε * δ) := by
    rw [le_div_iff₀ (by have := h.ε0; have := h.δ0; positivity)]
    have : ε * δ ≤ 1 := by have := h.ε1; have := h.δle1; have := h.δ0; nlinarith
    nlinarith
  nlinarith

lemma sn_exp : 18 * d * exp (-((δ ^ 12) ^ 2 * d / 54)) ≤ 1 := by
  set S := 1 / (ε * δ)
  have hS := h.S_ge
  have h1 := h.big 24 (by norm_num)
  have hN := h.N_exp
  have hδ24 : δ ^ 24 ≤ 1 := pow_le_one₀ h.δ0.le h.δle1
  have e : (δ ^ 12) ^ 2 = δ ^ 24 := by ring
  rw [e]
  have hx : 3 + S ≤ δ ^ 24 * d / 54 := by
    have : 10 ^ 100 / (ε * δ) = 10 ^ 100 * S := by simp only [S]; ring
    rw [this] at h1
    nlinarith
  have h18 : (18 : ℝ) ≤ exp 3 := by
    have := Real.add_one_le_exp 3
    have h2 : (2.7:ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
    have : exp 3 = exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (18 : ℝ) ≤ 2.7 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 3
  have hd : (d : ℝ) ≤ exp S := by linarith
  calc 18 * (d : ℝ) * exp (-(δ ^ 24 * d / 54)) ≤ exp 3 * exp S * exp (-(δ ^ 24 * d / 54)) := by
        apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
        exact mul_le_mul h18 hd (by positivity) (exp_pos _).le
    _ = exp (3 + S - δ ^ 24 * d / 54) := by rw [← exp_add, ← exp_add]; ring_nf
    _ ≤ exp 0 := exp_le_exp.mpr (by linarith)
    _ = 1 := exp_zero

lemma sn_lk (hk1 : ((d : ℝ) + 1) / 128 < k) : 1 ≤ δ ^ 16 * k := by
  have h1 := h.big 16 (by norm_num)
  have hS := h.S_ge
  have h4 : 10 ^ 100 ≤ 10 ^ 100 / (ε * δ) := by
    rw [le_div_iff₀ (by have := h.ε0; have := h.δ0; positivity)]
    have : ε * δ ≤ 1 := by have := h.ε1; have := h.δle1; have := h.δ0; nlinarith
    nlinarith
  have : 0 < δ ^ 16 := by have := h.δ0; positivity
  nlinarith

/-- `2^{N - Nδ} · 2^{Nδ} = 2^{d+1}`. -/
lemma sn_two_split (k : ℕ) (hk2 : (k : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) + 1) - ((d : ℝ) + 1) * δ)) :
    (k : ℝ) * (2 : ℝ) ^ (((d : ℝ) + 1) * δ) ≤ 2 ^ (d + 1) := by
  have e : (2 : ℝ) ^ (((d : ℝ) + 1) - ((d : ℝ) + 1) * δ) * (2 : ℝ) ^ (((d : ℝ) + 1) * δ) = 2 ^ (d + 1) := by
    rw [← Real.rpow_add (by norm_num)]
    rw [show ((d : ℝ) + 1) - ((d : ℝ) + 1) * δ + ((d : ℝ) + 1) * δ = ((d + 1 : ℕ) : ℝ) by push_cast; ring]
    exact Real.rpow_natCast 2 (d + 1)
  rw [← e]
  exact mul_le_mul_of_nonneg_right hk2 (by positivity)

/-- `C N^a ≤ 2^{N δ^j}` for `C ≤ e^9`, `a ≤ 4` and `j ≤ 398`. -/
lemma sn_poly_le_two (j : ℕ) (hj : j ≤ 398) {C : ℝ} (hC : C ≤ exp 9) (hC0 : 0 ≤ C) (a : ℕ) (ha : a ≤ 4) :
    C * ((d : ℝ) + 1) ^ a ≤ (2 : ℝ) ^ (((d : ℝ) + 1) * δ ^ j) := by
  set S := 1 / (ε * δ)
  have hS := h.S_ge
  have h1 := h.big j hj
  have hNe := h.N_exp
  have hN1 : 1 ≤ (d : ℝ) + 1 := by have := h.N_ge; linarith
  have hx : 9 + 4 * S ≤ ((d : ℝ) + 1) * δ ^ j / 2 := by
    have : 10 ^ 100 / (ε * δ) = 10 ^ 100 * S := by simp only [S]; ring
    rw [this] at h1; nlinarith
  have hpow : ((d : ℝ) + 1) ^ a ≤ exp (4 * S) := by
    calc ((d : ℝ) + 1) ^ a ≤ ((d : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hN1 ha
      _ ≤ exp S ^ 4 := pow_le_pow_left₀ (by positivity) hNe 4
      _ = exp (4 * S) := by rw [← Real.exp_nat_mul]; norm_num
  calc C * ((d : ℝ) + 1) ^ a ≤ exp 9 * exp (4 * S) :=
        mul_le_mul hC hpow (by positivity) (exp_pos _).le
    _ = exp (9 + 4 * S) := (exp_add _ _).symm
    _ ≤ exp (((d : ℝ) + 1) * δ ^ j / 2) := exp_le_exp.mpr hx
    _ ≤ _ := exp_half_le_two_rpow (by have := h.δ0; positivity)

lemma sn_pad (hk1 : ((d : ℝ) + 1) / 128 < k)
    (hk2 : (k : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) + 1) - ((d : ℝ) + 1) * δ)) :
    40 * ⌈δ ^ 16 * k⌉₊ * (9 * d ^ 2 + 1) + 2 * k + 10 * ⌈δ ^ 16 * k⌉₊ ≤ 2 ^ (d - 1) := by
  have hd1 := h.d1
  have hk : (1 : ℝ) ≤ k := by have := h.N_ge; nlinarith
  have hl : δ ^ 16 ≤ 1 := pow_le_one₀ h.δ0.le h.δle1
  have hc : (⌈δ ^ 16 * k⌉₊ : ℝ) ≤ 2 * k := by
    have := Nat.ceil_lt_add_one (show 0 ≤ δ ^ 16 * (k : ℝ) by have := h.δ0; positivity)
    nlinarith
  have hsplit := sn_two_split h k hk2
  have hp := sn_poly_le_two h 1 (by norm_num) (C := 3200) (by
    have : (3200 : ℝ) ≤ exp 9 := by
      have h2 : (2.7 : ℝ) ≤ exp 1 := by have := Real.exp_one_gt_d9; linarith
      have : exp 9 = exp 1 ^ 9 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc (3200 : ℝ) ≤ 2.7 ^ 9 := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 9
    exact this) (by norm_num) 2 (by norm_num)
  rw [pow_one] at hp
  have e2 : (2 : ℝ) ^ (d + 1) = 4 * 2 ^ (d - 1) := by
    rw [show d + 1 = (d - 1) + 2 by omega, pow_add]; ring
  have hkey : 800 * ((d : ℝ) + 1) ^ 2 * k ≤ 2 ^ (d - 1) := by
    have : 3200 * ((d : ℝ) + 1) ^ 2 * k ≤ (2 : ℝ) ^ (((d : ℝ) + 1) * δ) * k :=
      mul_le_mul_of_nonneg_right hp (by positivity)
    nlinarith
  have hreal : ((40 * ⌈δ ^ 16 * k⌉₊ * (9 * d ^ 2 + 1) + 2 * k + 10 * ⌈δ ^ 16 * k⌉₊ : ℕ) : ℝ) ≤
      ((2 ^ (d - 1) : ℕ) : ℝ) := by
    push_cast
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h9 : (9 * (d : ℝ) ^ 2 + 1) ≤ 10 * ((d : ℝ) + 1) ^ 2 := by nlinarith
    have : 40 * (⌈δ ^ 16 * k⌉₊ : ℝ) * (9 * (d : ℝ) ^ 2 + 1) ≤ 40 * (2 * k) * (10 * ((d : ℝ) + 1) ^ 2) := by
      apply mul_le_mul (by linarith) h9 (by positivity) (by positivity)
    nlinarith
  exact_mod_cast hreal

lemma sn_θβ {Dw : ℝ} (hDw1 : ((d : ℝ) + 1) * δ / 2 ≤ Dw) :
    0 < δ ^ 2 / 40000 ∧ δ ^ 2 / 40000 ≤ 1 / 2 ∧ 3 * δ ^ 12 ≤ (Dw / d) ^ 2 / 10000 ∧
      δ ^ 2 / 40000 ≤ (Dw / d) ^ 2 / 10000 := by
  have hδ0 := h.δ0
  have hd : (0 : ℝ) < d := by have := h.dr; linarith
  have hr : δ / 2 ≤ Dw / d := by
    rw [le_div_iff₀ hd]
    have : δ * d ≤ δ * ((d : ℝ) + 1) := by nlinarith
    linarith
  have hr2 : δ ^ 2 / 4 ≤ (Dw / d) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hr 2
    rw [div_pow] at this; linarith
  have h12 : 3 * δ ^ 12 ≤ δ ^ 2 / 40000 := by
    have := h.small 2 12 (by norm_num) (C := 120000) (by norm_num) (by norm_num); linarith
  refine ⟨by positivity, ?_, by linarith, by linarith⟩
  have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le h.δle1
  linarith

end witness

/-! ### The calibration -/

section calib

variable {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d)
include h

lemma sn_q : 1 / δ ^ 12 ≤ (⌈1 / δ ^ 12⌉₊ : ℝ) ∧ (⌈1 / δ ^ 12⌉₊ : ℝ) ≤ 2 / δ ^ 12 ∧ 0 < ⌈1 / δ ^ 12⌉₊ := by
  have hδ0 := h.δ0
  have h1 : 1 ≤ 1 / δ ^ 12 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hδ0.le h.δle1
  refine ⟨Nat.le_ceil _, ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show 0 ≤ 1 / δ ^ 12 by positivity)
    have e : 2 / δ ^ 12 = 1 / δ ^ 12 + 1 / δ ^ 12 := by ring
    linarith
  · exact Nat.ceil_pos.mpr (by linarith)

lemma sn_qβ : 2 ≤ δ ^ 2 / 40000 * (⌈1 / δ ^ 12⌉₊ : ℝ) := by
  have hδ0 := h.δ0
  obtain ⟨hq1, -, -⟩ := sn_q h
  have h1 : 80000 * δ ^ 10 ≤ 1 := by
    have := h.small 0 10 (by norm_num) (C := 80000) (by norm_num) (by norm_num); simpa using this
  have e : δ ^ 2 / 40000 * (1 / δ ^ 12) = 1 / (40000 * δ ^ 10) := by field_simp
  have h2 : 2 ≤ 1 / (40000 * δ ^ 10) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : δ ^ 2 / 40000 * (1 / δ ^ 12) ≤ δ ^ 2 / 40000 * (⌈1 / δ ^ 12⌉₊ : ℝ) :=
    mul_le_mul_of_nonneg_left hq1 (by positivity)
  linarith

omit h in
lemma aux_η {β q : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hq : 0 < q) : β / 2 / (4 * (q + 1)) ≤ 1 / q / 2 := by
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have := mul_le_mul_of_nonneg_right hβ1 (show (0 : ℝ) ≤ q * 2 by positivity)
  nlinarith

/-- The calibration `(1 - β/4)^L ≤ η` and `L + 1 ≤ 4·10^6 / δ^3`. -/
lemma sn_L :
    let β : ℝ := δ ^ 2 / 40000
    let q : ℕ := ⌈1 / δ ^ 12⌉₊
    let η : ℝ := β / 2 / (4 * ((q : ℝ) + 1))
    let L : ℕ := ⌈4 / β * log (1 / η)⌉₊
    0 ≤ η ∧ η ≤ 1 / q / 2 ∧ η ≤ β / 2 / (4 * (q + 1)) ∧ (1 - β / 2 / 2) ^ L ≤ η ∧
      ((L : ℝ) + 1) ≤ 4 * 10 ^ 6 / δ ^ 3 := by
  intro β q η L
  have hδ0 := h.δ0
  obtain ⟨hq1, hq2, hq0⟩ := sn_q h
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by
    have : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le h.δle1
    simp only [β]; linarith
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by
    simp only [η]
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
    linarith
  refine ⟨hη0.le, ?_, le_rfl, ?_, ?_⟩
  · exact aux_η hβ0 hβ1 hqr
  · have hlog : 0 < log (1 / η) := log_pos (by rw [lt_div_iff₀ hη0]; linarith)
    have hL : 4 / β * log (1 / η) ≤ L := Nat.le_ceil _
    have hb : 0 ≤ 1 - β / 2 / 2 := by linarith
    calc (1 - β / 2 / 2) ^ L ≤ exp (-(β / 2 / 2)) ^ L := by
          apply pow_le_pow_left₀ hb
          linarith [add_one_le_exp (-(β / 2 / 2))]
      _ = exp (-(β / 4 * L)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ exp (-(log (1 / η))) := by
          apply exp_le_exp.mpr
          have : log (1 / η) ≤ β / 4 * L := by
            have := mul_le_mul_of_nonneg_left hL (show 0 ≤ β / 4 by positivity)
            have e : β / 4 * (4 / β * log (1 / η)) = log (1 / η) := by field_simp
            linarith
          linarith
      _ = η := by rw [Real.exp_neg, exp_log (by positivity)]; field_simp
  · -- `1/η ≤ 640000/δ^14 ≤ 1/δ^16`, `log(1/η) ≤ 16/δ`
    have hη' : 1 / η ≤ 1 / δ ^ 16 := by
      have e : 1 / η = 8 * (q + 1) / β := by simp only [η]; field_simp; ring
      rw [e, div_le_div_iff₀ hβ0 (by positivity)]
      have hq2' : (q : ℝ) ≤ 2 / δ ^ 12 := hq2
      have hq3 : (q : ℝ) + 1 ≤ 3 / δ ^ 12 := by
        have : 1 ≤ 1 / δ ^ 12 := le_trans (by
          rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hδ0.le h.δle1) le_rfl
        have e3 : (3 : ℝ) / δ ^ 12 = 2 / δ ^ 12 + 1 / δ ^ 12 := by ring
        linarith
      have h4 : 8 * ((q : ℝ) + 1) * δ ^ 16 ≤ 24 * δ ^ 4 := by
        have := mul_le_mul_of_nonneg_right hq3 (show 0 ≤ 8 * δ ^ 16 by positivity)
        have e2 : 3 / δ ^ 12 * (8 * δ ^ 16) = 24 * δ ^ 4 := by field_simp; ring
        nlinarith
      have h5 : 24 * δ ^ 4 ≤ δ ^ 2 / 40000 := by
        have := h.small 2 4 (by norm_num) (C := 960000) (by norm_num) (by norm_num); linarith
      simp only [β]; nlinarith
    have hlog : log (1 / η) ≤ 16 / δ := by
      have h1 : log (1 / η) ≤ log (1 / δ ^ 16) := log_le_log (by positivity) hη'
      have h2 : log (1 / δ ^ 16) = 16 * log (1 / δ) := by
        rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
      have h3 : log (1 / δ) ≤ 1 / δ := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 / δ by positivity); linarith
      have : 16 * log (1 / δ) ≤ 16 * (1 / δ) := by linarith
      calc log (1 / η) ≤ 16 * (1 / δ) := by linarith
        _ = 16 / δ := by ring
    have hL : (L : ℝ) < 4 / β * log (1 / η) + 1 := Nat.ceil_lt_add_one (by
      have := log_nonneg (show (1 : ℝ) ≤ 1 / η by rw [le_div_iff₀ hη0]; linarith); positivity)
    have h4 : 4 / β * log (1 / η) ≤ 4 / β * (16 / δ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    have e : 4 / β * (16 / δ) = 2560000 / δ ^ 3 := by simp only [β]; field_simp; ring
    have h5 : (2 : ℝ) ≤ 1000000 / δ ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le h.δle1
      linarith
    have e2 : 4 * 10 ^ 6 / δ ^ 3 = 2560000 / δ ^ 3 + 1440000 / δ ^ 3 := by ring
    have h6 : (1000000 : ℝ) / δ ^ 3 ≤ 1440000 / δ ^ 3 :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith

end calib

/-! ### `smPb` and the weight cap -/

section caps

variable {ε δ : ℝ} {d k : ℕ} (h : SNctx ε δ d)
include h

lemma sn_smPb {Dw : ℝ} (hDw1 : ((d : ℝ) + 1) * δ / 2 ≤ Dw) (hk : 1 ≤ k) :
    smPb d k (δ ^ 16) Dw ≤ 134 * k / δ ∧
      (⌈1 / δ ^ 12⌉₊ : ℝ) * smPb d k (δ ^ 16) Dw + 1 ≤ 269 * k / δ ^ 13 := by
  have hδ0 := h.δ0
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hDw0 : 0 < Dw := lt_of_lt_of_le (by have := h.N_ge; positivity) hDw1
  have hl : 700 * δ ^ 16 ≤ 1 := by
    have := h.small 0 16 (by norm_num) (C := 700) (by norm_num) (by norm_num); simpa using this
  have hl0 : 0 ≤ δ ^ 16 := by positivity
  have hδ1 := h.δle1
  have h1 : 2 * ((d : ℝ) * (3 * k + 7 * (100 * δ ^ 16 * k))) / Dw ≤ 16 * k / δ := by
    rw [div_le_div_iff₀ hDw0 hδ0]
    have : (3 * (k : ℝ) + 7 * (100 * δ ^ 16 * k)) ≤ 4 * k := by nlinarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have : 2 * ((d : ℝ) * (3 * k + 7 * (100 * δ ^ 16 * k))) * δ ≤ 2 * ((d : ℝ) * (4 * k)) * δ := by
      apply mul_le_mul_of_nonneg_right _ hδ0.le
      nlinarith
    have : 2 * ((d : ℝ) * (4 * k)) * δ ≤ 16 * k * Dw := by nlinarith
    linarith
  have h2 : 2 * ((k : ℝ) + 2 * (100 * δ ^ 16 * k)) + 2 * k ≤ 6 * k / δ := by
    have : 6 * (k : ℝ) ≤ 6 * k / δ := by
      rw [le_div_iff₀ hδ0]; nlinarith
    nlinarith
  have hsm : smPb d k (δ ^ 16) Dw ≤ 134 * k / δ := by
    unfold smPb
    have e : 134 * (k : ℝ) / δ = 8 * (16 * k / δ) + 6 * k / δ := by ring
    rw [e]; linarith
  refine ⟨hsm, ?_⟩
  obtain ⟨-, hq2, -⟩ := sn_q h
  have hs0 : 0 ≤ smPb d k (δ ^ 16) Dw := by unfold smPb; positivity
  have h3 : (⌈1 / δ ^ 12⌉₊ : ℝ) * smPb d k (δ ^ 16) Dw ≤ 2 / δ ^ 12 * (134 * k / δ) :=
    mul_le_mul hq2 hsm hs0 (by positivity)
  have e : 2 / δ ^ 12 * (134 * k / δ) = 268 * k / δ ^ 13 := by field_simp; ring
  have h4 : (1 : ℝ) ≤ k / δ ^ 13 := by
    rw [le_div_iff₀ (by positivity)]
    have : δ ^ 13 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    linarith
  have e2 : 269 * (k : ℝ) / δ ^ 13 = 268 * k / δ ^ 13 + k / δ ^ 13 := by ring
  linarith

/-- The floor `⌊3 ξ d⌋₊` and the pool size. -/
lemma sn_floor : (⌊3 * δ ^ 12 * d⌋₊ : ℝ) ≤ 3 * δ ^ 12 * d ∧ 3 * δ ^ 12 * d ≤ d / 2 ∧
    ⌊3 * δ ^ 12 * d⌋₊ ≤ d ∧ (d : ℝ) / 2 ≤ ((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) ∧
    (d : ℝ) * (1 - 3 * δ ^ 12) ≤ ((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) := by
  have hδ0 := h.δ0
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h0 : 0 ≤ 3 * δ ^ 12 * (d : ℝ) := by positivity
  have hfl := Nat.floor_le h0
  have h6 : 6 * δ ^ 12 ≤ 1 := by
    have := h.small 0 12 (by norm_num) (C := 6) (by norm_num) (by norm_num); simpa using this
  have h3 : 3 * δ ^ 12 * (d : ℝ) ≤ d / 2 := by nlinarith
  have hle : ⌊3 * δ ^ 12 * (d : ℝ)⌋₊ ≤ d := by
    have : (⌊3 * δ ^ 12 * (d : ℝ)⌋₊ : ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hc : ((d - ⌊3 * δ ^ 12 * (d : ℝ)⌋₊ : ℕ) : ℝ) = d - ⌊3 * δ ^ 12 * (d : ℝ)⌋₊ := by
    rw [Nat.cast_sub hle]
  refine ⟨hfl, h3, hle, ?_, ?_⟩ <;> rw [hc] <;> nlinarith

/-- The weight cap `gm = max (8/d/β²) (2/((d - ⌊3ξd⌋)β))`. -/
lemma sn_gm :
    let gm := max (8 / d / (δ ^ 2 / 40000) ^ 2) (2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * (δ ^ 2 / 40000)))
    8 / d / (δ ^ 2 / 40000) ^ 2 ≤ gm ∧ gm ≤ 2 * 10 ^ 10 / (((d : ℝ) + 1) * δ ^ 4) ∧
      gm = 8 / d / (δ ^ 2 / 40000) ^ 2 := by
  intro gm
  have hδ0 := h.δ0
  have hd : (0 : ℝ) < d := by have := h.dr; linarith
  obtain ⟨-, -, -, hN2, -⟩ := sn_floor h
  have hNp : (0 : ℝ) < ((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) := by linarith
  have e1 : 8 / (d : ℝ) / (δ ^ 2 / 40000) ^ 2 = 12800000000 / (d * δ ^ 4) := by field_simp; ring
  have h2 : 2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * (δ ^ 2 / 40000)) ≤ 8 / d / (δ ^ 2 / 40000) ^ 2 := by
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le h.δle1
    have : 2 * ((d : ℝ) * δ ^ 4) ≤ 12800000000 * ((d / 2) * (δ ^ 2 / 40000)) := by
      have h5 : (d : ℝ) * δ ^ 2 * δ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
        have := mul_le_mul_of_nonneg_left hδ2 (show 0 ≤ (d : ℝ) * δ ^ 2 by positivity); linarith
      have h6 : 0 ≤ (d : ℝ) * δ ^ 2 := by positivity
      have : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
      rw [this]; linarith
    calc 2 * ((d : ℝ) * δ ^ 4) ≤ 12800000000 * ((d / 2) * (δ ^ 2 / 40000)) := this
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right hN2 (by positivity)
  have hgm : gm = 8 / d / (δ ^ 2 / 40000) ^ 2 := max_eq_left h2
  refine ⟨le_max_left _ _, ?_, hgm⟩
  rw [hgm, e1, div_le_div_iff₀ (by positivity) (by positivity)]
  have : ((d : ℝ) + 1) ≤ 1.5625 * d := by have := h.dr; linarith
  have h4 : 0 ≤ δ ^ 4 := by positivity
  nlinarith

end caps

end X1362
