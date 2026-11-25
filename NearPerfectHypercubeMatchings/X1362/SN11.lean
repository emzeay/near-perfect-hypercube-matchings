import X1362.SN4
import X1362.SN10

/-!
# Survivor numerics, XI: the survivor regime

**`survivor_regime`**: for `0 < ε ≤ 1/400` and `Cm > 0` there is `n₀` such that for every
maximal matching `M` of `Q_{d+1}` (`d + 1 ≥ n₀`) with `k` holes of each parity,
`d + 1 < 128 k ≤ 128 · 2^{(d+1) - (d+1)^{1-ε}}`, every axis `j` and coordinates `Ob ⊆ O`
with `|Ob| = rxD`, `|O| = rxD + rxt`, `inO O j₀ = j` and `lamO`-light outer axes, the survivor
output `SurvReady` holds with the shared parameters of `RX2`
(`svD … svsX`, verbatim copies of `rxD … rxsX`: `RX2` cannot be imported together
with the survivor chain, since `SR1` and `SurvB5` both declare `X1362.splitO_flip_in`) and survivor parameters
`Jmax = ⌈2000 k/δ^13⌉₊ ≤ n² 2^{n - δn}`, `ηr = 6δ^40`, `dem = 1 + 3δ⁴`, `u = 1 - 10δ⁴`,
`κ = δ^{-5}/n`, via `survReady_main'`.
-/

set_option maxRecDepth 100000

namespace X1362

open Finset Real

/-! ### The shared regime (verbatim copies of the `RX2` definitions `rxδ … rxsX`) -/

/-- `δ = n^{-ε}` (= `rxδ`). -/
noncomputable def svδ (ε : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-ε)
/-- `m = ⌈Cm log₂(1/δ)⌉` (= `rxm`). -/
noncomputable def svm (ε Cm : ℝ) (n : ℕ) : ℕ := ⌈Cm * logb 2 (1 / svδ ε n)⌉₊
/-- `t = 2⌊nδ^24/2⌋` (= `rxt`). -/
noncomputable def svt (ε : ℝ) (n : ℕ) : ℕ := 2 * ⌊(n : ℝ) * svδ ε n ^ 24 / 2⌋₊
/-- `D = n - m - t` (= `rxD`). -/
noncomputable def svD (ε Cm : ℝ) (n : ℕ) : ℕ := n - svm ε Cm n - svt ε n
/-- `sF = ⌊2ρD⌋` (= `rxsF`). -/
noncomputable def svsF (ε Cm : ℝ) (n : ℕ) : ℕ := ⌊2 * svδ ε n ^ 40 * svD ε Cm n⌋₊
/-- `sF₀ = ⌈ρD/2⌉` (= `rxsF₀`). -/
noncomputable def svsF₀ (ε Cm : ℝ) (n : ℕ) : ℕ := ⌈svδ ε n ^ 40 * svD ε Cm n / 2⌉₊
/-- `b = ⌈δ^250 n⌉ + m` (= `rxa`). -/
noncomputable def sva (ε Cm : ℝ) (n : ℕ) : ℕ := ⌈svδ ε n ^ 250 * n⌉₊ + svm ε Cm n
/-- `sc = ⌊2^{n - δn/2}⌋` (= `rxsc`). -/
noncomputable def svsc (ε : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) - svδ ε n * n / 2)⌋₊
/-- `sX = ⌈2^{n - δn/2}⌉` (= `rxsX`). -/
noncomputable def svsX (ε : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ ((n : ℝ) - svδ ε n * n / 2)⌉₊

set_option maxHeartbeats 4000000 in
/-- **The reserve expansion condition.** -/
theorem sn_bsc {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {Cm : ℝ} (hCm : 0 < Cm) (hδC : δ * (Cm + 1) ≤ 1)
    {m D : ℕ} (hm : (m : ℝ) ≤ 2 * Cm / δ + 1)
    (hD : ((d : ℝ) + 1) - ((d : ℝ) + 1) * δ ^ 20 ≤ D) :
    ((⌈δ ^ 250 * ((d + 1 : ℕ) : ℝ)⌉₊ + m : ℕ) : ℝ) * 580 ≤ (δ ^ 40) ^ 6 * (D - Real.logb 2
      (6 * (⌊(2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) - δ * ((d + 1 : ℕ) : ℝ) / 2)⌋₊ : ℕ) / δ ^ 40)) := by
  have hδ0 := h.δ0
  have hδ1 := h.δle1
  have hN := h.N_ge
  have hNc : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  rw [hNc]
  set N : ℝ := (d : ℝ) + 1 with hNdef
  set x : ℝ := N - δ * N / 2 with hx
  have hx0 : 0 ≤ x := by simp only [hx]; nlinarith
  have hsc1 : (1 : ℝ) ≤ (⌊(2 : ℝ) ^ x⌋₊ : ℝ) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ x := Real.one_le_rpow (by norm_num) hx0
    exact_mod_cast Nat.one_le_floor_iff _ |>.mpr this
  have hsc2 : (⌊(2 : ℝ) ^ x⌋₊ : ℝ) ≤ (2 : ℝ) ^ x := Nat.floor_le (by positivity)
  have hlog : Real.logb 2 (6 * (⌊(2 : ℝ) ^ x⌋₊ : ℝ) / δ ^ 40) ≤ 3 + x + 80 / δ := by
    have h1 : Real.logb 2 (6 * (⌊(2 : ℝ) ^ x⌋₊ : ℝ) / δ ^ 40) ≤ Real.logb 2 (6 * (2 : ℝ) ^ x / δ ^ 40) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have e : Real.logb 2 (6 * (2 : ℝ) ^ x / δ ^ 40) = Real.logb 2 6 + x + 40 * Real.logb 2 (1 / δ) := by
      rw [Real.logb_div (by positivity) (by positivity), Real.logb_mul (by norm_num) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow, one_div, Real.logb_inv]
      push_cast; ring
    have h6 : Real.logb 2 6 ≤ 3 := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]; norm_num
    have h3 := logb_inv_le hδ0
    have : 40 * Real.logb 2 (1 / δ) ≤ 80 / δ := by
      have e2 : (80 : ℝ) / δ = 40 * (2 / δ) := by ring
      linarith
    linarith
  have hgap : δ * N / 4 ≤ (D : ℝ) - Real.logb 2 (6 * (⌊(2 : ℝ) ^ x⌋₊ : ℝ) / δ ^ 40) := by
    have a1 : N * δ ^ 20 + 3 + 80 / δ ≤ δ * N / 4 := by
      have b1 : 1 / δ ^ 399 ≤ N * δ ^ 1 := h.pow_big 1 (by norm_num)
      rw [pow_one] at b1
      have b2 : N * δ ^ 20 ≤ δ * N / 8 := by
        have := h.small 1 20 (by norm_num) (C := 8) (by norm_num) (by norm_num)
        rw [pow_one] at this; nlinarith
      have b3 : 3 + 80 / δ ≤ 1 / δ ^ 399 / 8 := by
        have c1 : 3 ≤ 1 / δ ^ 399 / 16 := by
          have := h.inv_pow_ge 399 (by norm_num) (C := 48) (by norm_num); linarith
        have c2 : 80 / δ ≤ 1 / δ ^ 399 / 16 := by
          rw [div_div, div_le_div_iff₀ hδ0 (by positivity)]
          have := h.small 1 399 (by norm_num) (C := 1280) (by norm_num) (by norm_num)
          rw [pow_one] at this; linarith
        linarith
      linarith
    simp only [hx] at hlog; linarith
  have hρ6 : (δ ^ 40) ^ 6 = δ ^ 240 := by ring
  rw [hρ6]
  have hR : N * δ ^ 241 / 4 ≤ δ ^ 240 * ((D : ℝ) - Real.logb 2 (6 * (⌊(2 : ℝ) ^ x⌋₊ : ℝ) / δ ^ 40)) := by
    have := mul_le_mul_of_nonneg_left hgap (show 0 ≤ δ ^ 240 by positivity)
    have e : δ ^ 240 * (δ * N / 4) = N * δ ^ 241 / 4 := by ring
    linarith
  have hL : ((⌈δ ^ 250 * N⌉₊ + m : ℕ) : ℝ) * 580 ≤ N * δ ^ 241 / 4 := by
    push_cast
    have a1 := Nat.ceil_lt_add_one (show 0 ≤ δ ^ 250 * N by positivity)
    have hCδ : Cm ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have a2 : 2 * Cm / δ + 1 ≤ 3 / δ ^ 2 := by
      have : 2 * Cm / δ ≤ 2 / δ ^ 2 := by
        rw [div_le_div_iff₀ hδ0 (by positivity)]
        have := mul_le_mul_of_nonneg_right hCδ (show 0 ≤ 2 * δ ^ 2 by positivity)
        have e : 1 / δ * (2 * δ ^ 2) = 2 * δ := by field_simp
        nlinarith
      have : 1 ≤ 1 / δ ^ 2 := h.inv_pow_ge 2 (by norm_num) (by norm_num)
      have e : (3 : ℝ) / δ ^ 2 = 2 / δ ^ 2 + 1 / δ ^ 2 := by ring
      linarith
    have a3 : 580 * (δ ^ 250 * N) ≤ N * δ ^ 241 / 8 := by
      have := h.small 241 250 (by norm_num) (C := 4640) (by norm_num) (by norm_num)
      nlinarith
    have a4 : 580 * (1 + 3 / δ ^ 2) ≤ N * δ ^ 241 / 8 := by
      have b1 : 1 / δ ^ 159 ≤ N * δ ^ 241 := h.pow_big 241 (by norm_num)
      have b2 : 4640 * (1 + 3 / δ ^ 2) ≤ 1 / δ ^ 159 := by
        have c1 : 1 ≤ 1 / δ ^ 2 := h.inv_pow_ge 2 (by norm_num) (by norm_num)
        have c2 : 4640 * 4 / δ ^ 2 ≤ 1 / δ ^ 159 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := h.small 2 159 (by norm_num) (C := 4640 * 4) (by norm_num) (by norm_num); linarith
        have e : (4640 * 4 : ℝ) / δ ^ 2 = 4640 * (4 * (1 / δ ^ 2)) := by ring
        have e2 : (4640 : ℝ) * (1 + 3 / δ ^ 2) = 4640 + 4640 * 3 * (1 / δ ^ 2) := by ring
        linarith
      linarith
    nlinarith
  linarith

/-- The cap `κ = δ^{-5}/n`. -/
lemma sn_κ {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {ℓa : ℝ}
    (hℓa : ℓa ≤ ((d : ℝ) + 1) * δ ^ 20 + 2 * ((d : ℝ) + 1) * δ ^ 40 + 1) :
    0 < δ⁻¹ ^ 5 / ((d + 1 : ℕ) : ℝ) ∧
    2 * 10 ^ 10 / (((d : ℝ) + 1) * δ ^ 4) ≤ δ⁻¹ ^ 5 / ((d + 1 : ℕ) : ℝ) ∧
    δ⁻¹ ^ 5 / ((d + 1 : ℕ) : ℝ) * ℓa ≤ δ ^ 4 := by
  have hδ0 := h.δ0
  have hN := h.N_ge
  have hNc : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  rw [hNc]
  set N : ℝ := (d : ℝ) + 1
  have hNp : 0 < N := by linarith
  have e : δ⁻¹ ^ 5 / N = 1 / (N * δ ^ 5) := by field_simp
  rw [e]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 2 * 10 ^ 10 * δ ≤ 1 := by
      have := h.small 0 1 (by norm_num) (C := 2 * 10 ^ 10) (by norm_num) (by norm_num); simpa using this
    have e2 : 2 * 10 ^ 10 * (N * δ ^ 5) = (2 * 10 ^ 10 * δ) * (N * δ ^ 4) := by ring
    rw [e2]
    have : 0 < N * δ ^ 4 := by positivity
    nlinarith
  · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have a1 : N * δ ^ 20 ≤ δ ^ 4 * (N * δ ^ 5) / 3 := by
      have := h.small 9 20 (by norm_num) (C := 3) (by norm_num) (by norm_num)
      have e3 : δ ^ 4 * (N * δ ^ 5) / 3 = N * δ ^ 9 / 3 := by ring
      rw [e3]; nlinarith
    have a2 : 2 * N * δ ^ 40 ≤ δ ^ 4 * (N * δ ^ 5) / 3 := by
      have := h.small 9 40 (by norm_num) (C := 6) (by norm_num) (by norm_num)
      have e3 : δ ^ 4 * (N * δ ^ 5) / 3 = N * δ ^ 9 / 3 := by ring
      rw [e3]; nlinarith
    have a3 : (1 : ℝ) ≤ δ ^ 4 * (N * δ ^ 5) / 3 := by
      have b1 : 1 / δ ^ 391 ≤ N * δ ^ 9 := h.pow_big 9 (by norm_num)
      have b2 : (3 : ℝ) ≤ 1 / δ ^ 391 := h.inv_pow_ge 391 (by norm_num) (by norm_num)
      have e3 : δ ^ 4 * (N * δ ^ 5) / 3 = N * δ ^ 9 / 3 := by ring
      rw [e3]; linarith
    linarith

/-- The size `ℓ2`. -/
lemma sn_ℓ2 {ε δ : ℝ} {d : ℕ} (h : SNctx ε δ d) {a kt : ℕ} {ξr : ℝ}
    (ha : (a : ℝ) ≤ ((d : ℝ) + 1) * δ ^ 20)
    (hkt : (kt : ℝ) ≤ a + 20 * ((d : ℝ) + 1) * δ ^ 40 + 1 / δ ^ 2 + 2)
    (hξr : ξr * ((d + 1 : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * δ ^ 9 + ((d : ℝ) + 1) * δ ^ 10) (hξr0 : 0 ≤ ξr) :
    ((a + 2 * kt + ⌊ξr * ((d + 1 : ℕ) : ℝ)⌋₊ + (⌊3 * δ ^ 12 * d⌋₊ + 1) + ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) ≤
      2 * ((d : ℝ) + 1) * δ ^ 9 + 3 / δ ^ 2 := by
  have hδ0 := h.δ0
  have hN := h.N_ge
  set N : ℝ := (d : ℝ) + 1 with hNdef
  push_cast
  have f1 : (⌊ξr * ((d + 1 : ℕ) : ℝ)⌋₊ : ℝ) ≤ ξr * ((d + 1 : ℕ) : ℝ) :=
    Nat.floor_le (by positivity)
  have f2 : (⌊3 * δ ^ 12 * (d : ℝ)⌋₊ : ℝ) ≤ 3 * δ ^ 12 * d := Nat.floor_le (by positivity)
  have f3 : 3 * δ ^ 12 * (d : ℝ) ≤ 3 * N * δ ^ 12 := by
    have : (d : ℝ) ≤ N := by linarith
    nlinarith [pow_pos hδ0 12]
  have hsm : 3 * N * δ ^ 20 + 40 * N * δ ^ 40 + N * δ ^ 10 + 6 * N * δ ^ 12 ≤ N * δ ^ 9 := by
    have b1 := h.small 9 20 (by norm_num) (C := 12) (by norm_num) (by norm_num)
    have b2 := h.small 9 40 (by norm_num) (C := 160) (by norm_num) (by norm_num)
    have b3 := h.small 9 10 (by norm_num) (C := 4) (by norm_num) (by norm_num)
    have b4 := h.small 9 12 (by norm_num) (C := 24) (by norm_num) (by norm_num)
    have : 0 ≤ N := by linarith
    nlinarith
  have h5 : 5 ≤ 1 / δ ^ 2 := h.inv_pow_ge 2 (by norm_num) (by norm_num)
  have e : (3 : ℝ) / δ ^ 2 = 2 * (1 / δ ^ 2) + 1 / δ ^ 2 := by ring
  push_cast at hξr f1
  linarith

/-- `Jmax ≤ n² 2^{n - δn}`. -/
lemma sn_Jfin {ε δ : ℝ} {d k : ℕ} (h : SNctx ε δ d)
    (hk2 : (k : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) + 1) - ((d : ℝ) + 1) * δ)) (hk : 1 ≤ k) :
    (⌈2000 * (k : ℝ) / δ ^ 13⌉₊ : ℝ) ≤
      ((d + 1 : ℕ) : ℝ) ^ (2 : ℝ) * 2 ^ (((d + 1 : ℕ) : ℝ) - δ * ((d + 1 : ℕ) : ℝ)) := by
  have hδ0 := h.δ0
  have hN := h.N_ge
  have hNc : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  rw [hNc, Real.rpow_two, mul_comm δ]
  set N : ℝ := (d : ℝ) + 1
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2000 * (k : ℝ) / δ ^ 13 by positivity)
  have h2 : 2001 / δ ^ 13 ≤ N ^ 2 := by
    have b1 : 1 / δ ^ 387 ≤ N * δ ^ 13 := h.pow_big 13 (by norm_num)
    have b2 : 2001 / δ ^ 26 ≤ 1 / δ ^ 387 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := h.small 26 387 (by norm_num) (C := 2001) (by norm_num) (by norm_num); linarith
    have b3 : 2001 / δ ^ 13 ≤ N := by
      have : 2001 / δ ^ 26 * δ ^ 13 = 2001 / δ ^ 13 := by field_simp <;> ring
      have hb := mul_le_mul_of_nonneg_right (b2.trans b1) (show 0 ≤ δ ^ 13 by positivity)
      have : N * δ ^ 13 * δ ^ 13 ≤ N := by
        have : δ ^ 13 * δ ^ 13 ≤ 1 := by
          rw [← pow_add]; exact pow_le_one₀ hδ0.le h.δle1
        nlinarith
      nlinarith
    nlinarith
  have h3 : 2000 * (k : ℝ) / δ ^ 13 + 1 ≤ 2001 / δ ^ 13 * k := by
    have : (1 : ℝ) ≤ k / δ ^ 13 := by
      rw [le_div_iff₀ (by positivity)]
      have : δ ^ 13 ≤ 1 := pow_le_one₀ hδ0.le h.δle1
      linarith
    have e : 2001 / δ ^ 13 * (k : ℝ) = 2000 * k / δ ^ 13 + k / δ ^ 13 := by ring
    linarith
  have h4 : 2001 / δ ^ 13 * (k : ℝ) ≤ N ^ 2 * 2 ^ (N - N * δ) :=
    mul_le_mul h2 hk2 (by positivity) (by positivity)
  linarith

set_option maxHeartbeats 40000000 in
open Classical in
/-- **The survivor regime.** -/
theorem survivor_regime (hBC : BrouwerConvex) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 400 → ∀ Cm : ℝ, 0 < Cm → ∃ n₀ : ℕ, ∀ d : ℕ, n₀ ≤ d + 1 →
    ∀ M : (cubeGraph (d + 1)).Subgraph, IsMaximalMatching M → ∀ k : ℕ,
    ((holes M).filter fun x => parity x = 0).card = k →
    ((holes M).filter fun x => parity x = 1).card = k → d + 1 < 128 * k →
    (k : ℝ) ≤ 2 ^ (((d + 1 : ℕ) : ℝ) - ((d + 1 : ℕ) : ℝ) ^ (1 - ε)) →
    ∀ (j : Fin (d + 1)) (Ob O : Finset (Fin (d + 1))) (_ : Ob ⊆ O) (j₀ : Fin (d + 1 - O.card)),
    Ob.card = svD ε Cm (d + 1) → O.card = svD ε Cm (d + 1) + svt ε (d + 1) → inO O j₀ = j →
    ∀ lamO : ℝ, (∀ i : Fin O.card,
      ((univ.filter fun x : Cube (d + 1) => M.Adj x (flip (outO O i) x)).card : ℝ) ≤ lamO * 2 ^ (d + 1)) →
    ∃ (Jmax : ℕ) (ηr dem u κ : ℝ),
      (Jmax : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ (2 : ℝ) * 2 ^ (((d + 1 : ℕ) : ℝ) - svδ ε (d + 1) * ((d + 1 : ℕ) : ℝ)) ∧
      ηr ≤ 6 * svδ ε (d + 1) ^ 40 ∧ 1 / 2 ≤ u ∧ u * (1 + svδ ε (d + 1) ^ 4) ≤ dem ∧
      κ ≤ (svδ ε (d + 1))⁻¹ ^ 5 / ((d + 1 : ℕ) : ℝ) ∧
      SurvReady M j (svD ε Cm (d + 1)) (svt ε (d + 1)) (svsF₀ ε Cm (d + 1)) (svsF ε Cm (d + 1))
        (sva ε Cm (d + 1)) (svsc ε (d + 1)) Jmax (svsX ε (d + 1)) ηr dem u κ lamO := by
  intro ε hε0 hε Cm hCm
  obtain ⟨N1, H1⟩ := sn_regime hε0 hε
  obtain ⟨N2, H2⟩ := t14_num hε0 (by linarith)
  obtain ⟨N3, H3⟩ := eventually_rpow_ge hε0 (Cm + 1)
  refine ⟨max (max N1 N2) N3, ?_⟩
  intro d hn M hM k hk0 hk1 hk128 hk2 j Ob O hOO j₀ hObc hOc hj₀ lamO hlight
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hn
  set δ := svδ ε (d + 1) with hδdef
  have hNc : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  obtain ⟨a1, a2, a3, a4, a5⟩ := H1 (d + 1) hn1
  have hδ0 : 0 < δ := a1
  have hδs : δ ≤ ε / 10 ^ 100 := a2
  have hNδ : 1 ≤ ((d + 1 : ℕ) : ℝ) * δ ^ 400 := a3
  have hΛ : log ((d + 1 : ℕ) : ℝ) ≤ 1 / (ε * δ) := a4
  have hpow : ((d + 1 : ℕ) : ℝ) ^ (1 - ε) = ((d + 1 : ℕ) : ℝ) * δ := a5
  rw [hNc] at hNδ hΛ
  have h : SNctx ε δ d := ⟨hε0, by linarith, hδ0, hδs, hNδ, hΛ⟩
  have hδ1 := h.δle1
  have hN := h.N_ge
  have hd1 := h.d1
  -- `k`
  have hk1' : ((d : ℝ) + 1) / 128 < k := by
    have : ((d + 1 : ℕ) : ℝ) < 128 * k := by exact_mod_cast hk128
    rw [hNc] at this; linarith
  have hkpos : 0 < k := by omega
  have hk1n : 1 ≤ k := hkpos
  have hk2' : (k : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) + 1) - ((d : ℝ) + 1) * δ) := by
    have hk2c := hk2
    rw [hpow, hNc] at hk2c; exact hk2c
  -- `δ (Cm + 1) ≤ 1`
  have hδC : δ * (Cm + 1) ≤ 1 := by
    have h3 := H3 (d + 1) hn3
    have hp : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ ε := by positivity
    have e : δ = 1 / ((d + 1 : ℕ) : ℝ) ^ ε := by
      rw [hδdef]; unfold svδ; rw [Real.rpow_neg (by positivity), one_div]
    rw [e, one_div_mul_eq_div, div_le_one hp]; exact h3
  -- `Dw`
  obtain ⟨t1, t2, t3, t4, t5⟩ := H2 (d + 1) hn2 k hk1n hk2
  simp only [Nat.add_sub_cancel] at t1 t2 t3 t4 t5
  set Dw : ℝ := (d : ℝ) - logb 2 k with hDw
  have hDw1 : ((d : ℝ) + 1) * δ / 2 ≤ Dw := by rw [hpow, hNc] at t1; exact t1
  have hDw0 : 0 < Dw := lt_of_lt_of_le (by positivity) hDw1
  -- the coordinates
  set m := svm ε Cm (d + 1) with hmdef
  set t := svt ε (d + 1) with htdef
  set D := svD ε Cm (d + 1) with hDdef
  obtain ⟨hm1, hm2, hmt, hmtd⟩ : 1 ≤ m ∧ (m : ℝ) ≤ 2 * Cm / δ + 1 ∧
      ((m + t : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * δ ^ 20 ∧ m + t ≤ d := sn_mt h hCm hδC
  have hD : D = d + 1 - m - t := rfl
  have hDsub : d + 1 - D = m + t := by omega
  have hDr : (D : ℝ) = ((d : ℝ) + 1) - ((m + t : ℕ) : ℝ) := by
    rw [hD, Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
  have hmt' : ((m + t : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * δ ^ 20 := hmt
  have hDlo : ((d : ℝ) + 1) - 2 * ((d : ℝ) + 1) * δ ^ 20 ≤ D := by
    have : 0 ≤ ((d : ℝ) + 1) * δ ^ 20 := by positivity
    rw [hDr]; linarith
  have hDd : D ≤ d := by omega
  have hD6 : 6 ≤ D := by
    have h20 : ((d : ℝ) + 1) * δ ^ 20 ≤ ((d : ℝ) + 1) / 2 := by
      have := h.small 0 20 (by norm_num) (C := 2) (by norm_num) (by norm_num); simp at this
      nlinarith
    have : (6 : ℝ) ≤ D := by rw [hDr]; linarith
    exact_mod_cast this
  have hR : 0 < d + 1 - D := by omega
  -- the parameters
  obtain ⟨hlam, hlam1, hlξ, hξ1⟩ := sn_lam h
  obtain ⟨hβ0, hβ1, hθs, hβs⟩ := sn_θβ h hDw1
  obtain ⟨hq1, hq2, hq0⟩ := sn_q h
  have hqβ := sn_qβ h
  have hLc := sn_L h
  dsimp only at hLc
  obtain ⟨hη, hηp, hηb, hL, hLb⟩ := hLc
  obtain ⟨hsm1, hqs⟩ := sn_smPb h hDw1 hk1n
  have hsm0 : 0 ≤ smPb d k (δ ^ 16) Dw := by unfold smPb; positivity
  have hd0r : (0 : ℝ) < d := by have := h.dr; linarith
  have hgmc := sn_gm h
  dsimp only at hgmc
  obtain ⟨hgm1, hgm2, -⟩ := hgmc
  have hgm0 : 0 < max (8 / d / (δ ^ 2 / 40000) ^ 2) (2 / (((d - ⌊3 * δ ^ 12 * d⌋₊ : ℕ) : ℝ) * (δ ^ 2 / 40000))) :=
    lt_of_lt_of_le (by have := hd0r; positivity) hgm1
  -- `ng`
  set ng : ℕ := ⌈4 * ((⌈1 / δ ^ 12⌉₊ : ℝ) * smPb d k (δ ^ 16) Dw + 1)⌉₊ with hngdef
  have hngb : 4 * ((⌈1 / δ ^ 12⌉₊ : ℝ) * smPb d k (δ ^ 16) Dw + 1) ≤ ng := Nat.le_ceil _
  have hng1 : 1 ≤ ng := by
    have : (4 : ℝ) ≤ ng := by
      have : 0 ≤ (⌈1 / δ ^ 12⌉₊ : ℝ) * smPb d k (δ ^ 16) Dw := by positivity
      linarith
    exact_mod_cast (show (1 : ℝ) ≤ ng by linarith)
  have hng : (ng : ℝ) ≤ 1080 * k / δ ^ 13 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * ((⌈1 / δ ^ 12⌉₊ : ℝ) * smPb d k (δ ^ 16) Dw + 1) by positivity)
    have hk13 : (1 : ℝ) ≤ 4 * k / δ ^ 13 := by
      rw [le_div_iff₀ (by positivity)]
      have : δ ^ 13 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk1n
      linarith
    have e : (1080 : ℝ) * k / δ ^ 13 = 4 * (269 * k / δ ^ 13) + 4 * k / δ ^ 13 := by ring
    linarith
  have hll := sn_lll h hk1' hLb hq2 hng1 hng hgm0 hgm2
  obtain ⟨hp0, hp4, hT1, hT2, hh1, hh2⟩ := hll
  -- the class minimizers
  have hκc := sn_κ h (ℓa := ((((d + 1 - D) + svsF ε Cm (d + 1)) + 1 : ℕ) : ℝ)) (by
    rw [hDsub]; push_cast
    have : (svsF ε Cm (d + 1) : ℝ) ≤ 2 * δ ^ 40 * D := Nat.floor_le (by positivity)
    have hDN : (D : ℝ) ≤ (d : ℝ) + 1 := by rw [hDr]; have : (0:ℝ) ≤ ((m + t : ℕ) : ℝ) := Nat.cast_nonneg _
                                           linarith
    have : 2 * δ ^ 40 * (D : ℝ) ≤ 2 * ((d : ℝ) + 1) * δ ^ 40 := by nlinarith [pow_pos hδ0 40]
    have := hmt'
    push_cast at this
    linarith)
  obtain ⟨hκ0, hκlo, hκa⟩ := hκc
  have hsXb : (svsX ε (d + 1) : ℝ) ≤ (2 : ℝ) ^ (((d : ℝ) + 1) - δ * ((d : ℝ) + 1) / 2) + 1 := by
    have h' : (svsX ε (d + 1) : ℝ) ≤ (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) - δ * ((d + 1 : ℕ) : ℝ) / 2) + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ (2 : ℝ) ^ (((d + 1 : ℕ) : ℝ) - δ * ((d + 1 : ℕ) : ℝ) / 2) by positivity)).le
    rw [hNc] at h'
    exact h'
  have hcl := sn_class2 h hk1' hk2' hsm0 hqs (u := 1 - 10 * δ ^ 4) (κ := δ⁻¹ ^ 5 / ((d + 1 : ℕ) : ℝ))
    le_rfl (by have := pow_pos hδ0 4; linarith) hκlo hsXb
  dsimp only at hcl
  obtain ⟨hlogZ, hnumZ, hsX, hlogN⟩ := hcl
  -- the reserve
  have hres := sn_reserve h hD6 hDd hDlo
  dsimp only at hres
  obtain ⟨hq₁1, hq₂1, hsmall⟩ := hres
  -- the pools
  have hpo := sn_pools h hk1' hD6 hDd hDlo hsm0 hqs
  dsimp only at hpo
  obtain ⟨hL0, hℓf, hDk, hCc, htr, hξr, hLr, hbud⟩ := hpo
  -- the assignments
  have hℓ2 := sn_ℓ2 h (a := d + 1 - D) (kt := (d + 1 - D) + ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ + ⌈1 / δ ^ 2⌉₊)
    (ξr := (((d + 1 : ℕ) : ℝ) / ((⌈1 / δ ^ 9⌉₊ : ℕ) : ℝ) + ((d + 1 : ℕ) : ℝ) * δ ^ 10) / ((d + 1 : ℕ) : ℝ))
    (by rw [hDsub]; exact hmt') (by
      push_cast
      have a1 := Nat.ceil_lt_add_one (show 0 ≤ 20 * ((d : ℝ) + 1) * δ ^ 40 by positivity)
      have a2 := Nat.ceil_lt_add_one (show 0 ≤ 1 / δ ^ 2 by positivity)
      linarith) (by
      have hNp : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by rw [hNc]; linarith
      rw [div_mul_cancel₀ _ hNp.ne', hNc]
      have hℓ : 1 / δ ^ 9 ≤ ((⌈1 / δ ^ 9⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have : ((d : ℝ) + 1) / ((⌈1 / δ ^ 9⌉₊ : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * δ ^ 9 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hℓ)]
        have := mul_le_mul_of_nonneg_left hℓ (show 0 ≤ ((d : ℝ) + 1) * δ ^ 9 by positivity)
        have e : ((d : ℝ) + 1) * δ ^ 9 * (1 / δ ^ 9) = (d : ℝ) + 1 := by field_simp
        linarith
      linarith) (by positivity)
  have has := sn_assign h hℓ2 (ℓa := ((d + 1 - D) + svsF ε Cm (d + 1)) + 1) (dem := 1 + 3 * δ ^ 4)
    (u := 1 - 10 * δ ^ 4) (κ := δ⁻¹ ^ 5 / ((d + 1 : ℕ) : ℝ)) le_rfl le_rfl hκlo (by exact_mod_cast hκa)
  dsimp only at has
  obtain ⟨hgmκ, hdZf, hu00, hdemZ, hdemX, hu0⟩ := has
  have hδ4 : δ ^ 4 ≤ 1 / 1000 := by
    have := h.small 0 4 (by norm_num) (C := 1000) (by norm_num) (by norm_num); simp at this; linarith
  have hJ := sn_Jfin h hk2' hk1n
  refine ⟨⌈2000 * (k : ℝ) / δ ^ 13⌉₊, 6 * δ ^ 40, 1 + 3 * δ ^ 4, 1 - 10 * δ ^ 4, δ⁻¹ ^ 5 / ((d + 1 : ℕ) : ℝ),
    hJ, le_rfl, by linarith, by nlinarith [pow_pos hδ0 4], le_rfl, ?_⟩
  exact survReady_main' hBC hd1 hM j k hkpos hk0 hk1
    (lam := δ ^ 16) (ξ := δ ^ 12) (β := δ ^ 2 / 40000) (Dw := Dw)
    (hlam := hlam) (hlam1 := hlam1) (hlξ := hlξ) (hξ1 := hξ1) (hξd := sn_ξd h) (hexp := sn_exp h)
    (hlk := sn_lk h hk1') (hpad := sn_pad h hk1' hk2') (hβ0 := hβ0) (hβ1 := hβ1) (hD0 := hDw0) (hDd := t2)
    (hθs := hθs) (hβs := hβs) (hRA := t3) (hRB := t4) (hlog := t5)
    (q := ⌈1 / δ ^ 12⌉₊) (hq := hq0) (hqβ := hqβ) (hη := hη) (hηp := hηp) (hηb := hηb) (hL := hL)
    (Ob := Ob) (O := O) (hOO := hOO) (j₀ := j₀) (hObc := hObc) (hOc := hOc) (hj₀ := hj₀) (hlight := hlight)
    (hκ := hκ0) (hu := by linarith) (he := by positivity) (hlogZ := hlogZ) (hnumZ := hnumZ) (hsX := hsX)
    (eT := δ ^ 4) (e := δ ^ 4) (δ := 2 * 10 ^ 8 * δ ^ 2) (dem := 1 + 3 * δ ^ 4)
    (heT0 := by positivity) (heT1 := by linarith) (hδ := by positivity)
    (hδ1 := by have := h.small 0 2 (by norm_num) (C := 2 * 10 ^ 8) (by norm_num) (by norm_num)
               simp at this; linarith)
    (hξδ := by have := h.small 2 12 (by norm_num) (C := 24 / (2 * 10 ^ 8)) (by norm_num) (by norm_num)
               linarith)
    (heβ := by have : δ ^ 2 / 40000 * (2 * 10 ^ 8 * δ ^ 2) = 5000 * δ ^ 4 := by ring
               have := pow_pos hδ0 4
               linarith)
    (hlogN := hlogN) (cf := 2) (hcf := by norm_num)
    (hθ := by have := h.small 0 12 (by norm_num) (C := 6) (by norm_num) (by norm_num); simp at this
              have := hd0r
              nlinarith)
    (tw := δ ^ 4) (th := (d : ℝ) * (δ ^ 2 / 40000) / 8) (tg := δ ^ 16 * k / 2)
    (htw := by positivity) (hth := by have := hd0r; positivity) (htg := by positivity)
    (ng := ng) (hngb := hngb) (hp0 := hp0) (hp4 := hp4) (xg := 1 / 4) (hxg := by norm_num)
    (hT1 := hT1) (hT2 := hT2) (hT3 := le_rfl) (hDl := le_rfl) (hDg := le_rfl) (h1 := hh1) (h2 := hh2)
    (ρ := δ ^ 40) (hρ0 := by positivity) (hρ1 := pow_le_one₀ hδ0.le hδ1) (hD6 := hD6) (hR := hR)
    (kt := (d + 1 - D) + ⌈20 * ((d : ℝ) + 1) * δ ^ 40⌉₊ + ⌈1 / δ ^ 2⌉₊)
    (hq1 := le_max_left _ _) (hq2 := le_max_right _ _) (hq3 := le_rfl) (hq₁1 := hq₁1) (hq₂1 := hq₂1)
    (hsmall := hsmall) (hL0 := hL0) (ℓf := ⌈1 / δ ^ 9⌉₊) (hℓf := hℓf) (hDk := hDk) (hCc := hCc)
    (htr := htr) (hξr := hξr) (hLr := hLr) (hbud := hbud) (hgmκ := hgmκ) (hdZa := le_rfl) (hdZf := hdZf)
    (hu0a := le_rfl) (hu00 := hu00) (sF := svsF ε Cm (d + 1)) (hℓ1 := le_of_eq (by push_cast; ring))
    (hℓ2 := le_rfl) (hℓa := le_rfl) (hdem0 := by positivity) (hdemZ := hdemZ) (hdemX := hdemX) (hu0 := hu0)
    (hsF₀ := le_rfl) (hsF := le_rfl) (hηr := by linarith) (hbsc := sn_bsc h hCm hδC hm2 (by rw [hDr]; linarith))
    (hJmax := sn_Jmax hδ0 (le_trans h.δ1 (by norm_num)) hqs
      (Nat.le_ceil _))

end X1362
