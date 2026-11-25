import Mathlib

/-!
# Numerics of the clock opening: the finite core

Given the bounds `η ≤ X/n`, `ε₀ ≥ 1/(X 2^m)`, `g ≥ n/X` (with `X = δ^{-K}` in the
application) and two explicit inequalities in `n`, `2^m`, `X`, the period
`L = ⌊N/(g(g-3))⌋ + 1` and the threshold `τ = ε₀/(6L)` satisfy the numerical
hypotheses `hτκ, hL, h2τ, h3τ, hnum` of `clock_open_box` (**`clock_num_core`**).
-/

namespace X1362

open Real

/-- `e · e^{W} · Z ≤ 1` once `1 + log Z + W ≤ 0`, for `Z > 0`. -/
lemma exp_mul_le_one {W Z : ℝ} (hZ : 0 < Z) (h : 1 + Real.log Z + W ≤ 0) :
    Real.exp 1 * Real.exp W * Z ≤ 1 := by
  have : Real.exp 1 * Real.exp W * Z = Real.exp (1 + W + Real.log Z) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hZ]
  rw [this, Real.exp_le_one_iff]; linarith

lemma poly_bound (d m n : ℕ) (hdm : d + m = n) (hn : 1 ≤ n) :
    ((((1 + (d + m) + (d + m) + 2 ^ m + 2 ^ m * (d + m)) * (6 + 2 * (d + m) + 4 * (d + m)) : ℕ) : ℝ)
      + 2) ≤ 62 * (2 : ℝ) ^ m * (n : ℝ) ^ 2 := by
  rw [hdm]
  have hD : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h1 : 1 + n + n + 2 ^ m + 2 ^ m * n ≤ 5 * (2 ^ m * n) := by
    have : n ≤ 2 ^ m * n := Nat.le_mul_of_pos_left n (by omega)
    have : 2 ^ m ≤ 2 ^ m * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have h2 : 6 + 2 * n + 4 * n ≤ 12 * n := by omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : (1 + n + n + 2 ^ m + 2 ^ m * n) * (6 + 2 * n + 4 * n) + 2 ≤ 62 * 2 ^ m * n ^ 2 := by
    have : 2 ≤ 2 * (2 ^ m * n ^ 2) := by
      have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
      have := Nat.mul_le_mul hD this
      omega
    calc (1 + n + n + 2 ^ m + 2 ^ m * n) * (6 + 2 * n + 4 * n) + 2
        ≤ 5 * (2 ^ m * n) * (12 * n) + 2 * (2 ^ m * n ^ 2) := by omega
      _ = 62 * 2 ^ m * n ^ 2 := by ring
  exact_mod_cast (show ((1 + n + n + 2 ^ m + 2 ^ m * n) * (6 + 2 * n + 4 * n) + 2 : ℕ) ≤
    62 * 2 ^ m * n ^ 2 from h4)

set_option maxHeartbeats 1000000 in
/-- **The clock numerics, finite form.** -/
theorem clock_num_core {n d m g : ℕ} {η ε₀ X : ℝ} (hdm : d + m = n) (hn : 1 ≤ n) (hX : 1 ≤ X)
    (hη : 0 < η) (hηn : η * n ≤ X) (hε₁ : 1 ≤ ε₀ * X * 2 ^ m) (hε₂ : ε₀ ≤ 1)
    (hg : (n : ℝ) ≤ g * X) (hg6 : 6 ≤ g)
    (Hc1 : 636 * ((2 : ℝ) ^ m) ^ 3 * X ^ 4 ≤ n)
    (Hc2 : 1 + Real.log (62 * (2 : ℝ) ^ m * (n : ℝ) ^ 2) ≤ n / (404496 * ((2 : ℝ) ^ m) ^ 4 * X ^ 7)) :
    ∃ (L : ℕ) (τ : ℝ), 0 < L ∧ 2 ^ m * η < τ ∧
      Real.exp 1 * Real.exp (-(τ - 2 ^ m * η) ^ 2 / η) *
        ((((1 + (d + m) + (d + m) + 2 ^ m + 2 ^ m * (d + m)) * (6 + 2 * (d + m) + 4 * (d + m)) : ℕ) : ℝ)
          + 2) ≤ 1 ∧
      2 * τ ≤ 1 / (2 * L) * ε₀ ∧ 3 * τ ≤ 1 / (2 * L) ∧
      2 * (4 * (2 ^ m * (d * d)) + 8 * (d * d) + 1) ≤ L * (g * (g - 3)) := by
  set D : ℝ := (2 : ℝ) ^ m with hDdef
  have hD1 : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hD0 : 0 < D := by linarith
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hdn : (d : ℝ) ≤ n := by exact_mod_cast (by omega : d ≤ n)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hX0 : 0 < X := by linarith
  -- the period
  set N : ℕ := 2 * (4 * (2 ^ m * (d * d)) + 8 * (d * d) + 1) with hNdef
  set k : ℕ := g * (g - 3) with hkdef
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  set L : ℕ := N / k + 1 with hLdef
  have hnum : N ≤ L * k := by
    have := Nat.lt_div_mul_add (a := N) hk
    rw [hLdef, Nat.add_mul, one_mul]; omega
  have hgr : (6 : ℝ) ≤ g := by exact_mod_cast hg6
  have hkr : (g : ℝ) ^ 2 / 2 ≤ k := by
    have : ((g - 3 : ℕ) : ℝ) = g - 3 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hkdef, Nat.cast_mul, this]; nlinarith
  have hNr : (N : ℝ) ≤ 26 * D * (n : ℝ) ^ 2 := by
    rw [hNdef]; push_cast
    have h1 : (d : ℝ) * d ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ D * (n : ℝ) ^ 2 := by nlinarith
    have h3 : (2 : ℝ) ^ m * (d * d) ≤ D * (n : ℝ) ^ 2 := by rw [← hDdef]; nlinarith
    have h4 : (d : ℝ) * d ≤ D * (n : ℝ) ^ 2 := by nlinarith
    linarith
  have hgpos : (0 : ℝ) < g := by linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hn2 : (n : ℝ) ^ 2 ≤ (g : ℝ) ^ 2 * X ^ 2 := by
    have := pow_le_pow_left₀ hnpos.le hg 2; rw [mul_pow] at this; exact this
  have hNk : (N : ℝ) / k ≤ 52 * D * X ^ 2 := by
    rw [div_le_iff₀ hkpos]
    calc (N : ℝ) ≤ 26 * D * (n : ℝ) ^ 2 := hNr
      _ ≤ 26 * D * ((g : ℝ) ^ 2 * X ^ 2) := by gcongr
      _ = 52 * D * X ^ 2 * ((g : ℝ) ^ 2 / 2) := by ring
      _ ≤ 52 * D * X ^ 2 * k := by gcongr
  have hLr : (L : ℝ) ≤ 53 * D * X ^ 2 := by
    have h1 : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
    have h2 : (1 : ℝ) ≤ D * X ^ 2 := by nlinarith [one_le_pow₀ hX (n := 2)]
    rw [hLdef]; push_cast; linarith
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (N / k)]
  have hL0 : (0 : ℝ) < L := by linarith
  -- the threshold
  have hε0 : 0 < ε₀ := by
    by_contra h; push Not at h
    have : ε₀ * X * 2 ^ m ≤ 0 := by
      have : 0 ≤ X * 2 ^ m := by positivity
      nlinarith
    linarith
  set τ : ℝ := ε₀ / (6 * L) with hτdef
  have hτ0 : 0 < τ := by positivity
  have hτlow : 1 / (318 * D ^ 2 * X ^ 3) ≤ τ := by
    rw [hτdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (6 : ℝ) * L ≤ 318 * D * X ^ 2 := by linarith
    calc 1 * (6 * (L : ℝ)) ≤ 318 * D * X ^ 2 := by linarith
      _ ≤ 318 * D * X ^ 2 * (ε₀ * X * D) := le_mul_of_one_le_right (by positivity) hε₁
      _ = ε₀ * (318 * D ^ 2 * X ^ 3) := by ring
  have hDη : D * η ≤ τ / 2 := by
    have h1 : D * η ≤ D * X / n := by
      rw [le_div_iff₀ hnpos]; nlinarith
    have h2 : D * X / n ≤ 1 / (318 * D ^ 2 * X ^ 3) / 2 := by
      rw [div_le_iff₀ hnpos]
      have e : 1 / (318 * D ^ 2 * X ^ 3) / 2 * n = n / (636 * D ^ 2 * X ^ 3) := by
        field_simp; ring
      rw [e, le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨L, τ, by exact_mod_cast hL0, by linarith, ?_, ?_, ?_, ?_⟩
  · -- `hL`
    have hZ := poly_bound d m n hdm hn
    have hZ0 : (0 : ℝ) < ((((1 + (d + m) + (d + m) + 2 ^ m + 2 ^ m * (d + m)) *
      (6 + 2 * (d + m) + 4 * (d + m)) : ℕ) : ℝ) + 2) := by positivity
    apply exp_mul_le_one hZ0
    have hlog : Real.log ((((1 + (d + m) + (d + m) + 2 ^ m + 2 ^ m * (d + m)) *
      (6 + 2 * (d + m) + 4 * (d + m)) : ℕ) : ℝ) + 2) ≤ Real.log (62 * D * (n : ℝ) ^ 2) := Real.log_le_log hZ0 (by rw [hDdef]; exact hZ)
    -- `(τ - Dη)²/η ≥ τ²/(4η) ≥ n/(404496 D⁴ X⁷)`
    have hsq : τ ^ 2 / 4 ≤ (τ - D * η) ^ 2 := by nlinarith
    have hτ2 : 1 / (318 * D ^ 2 * X ^ 3) ^ 2 ≤ τ ^ 2 := by
      rw [one_div, ← inv_pow, ← one_div]
      exact pow_le_pow_left₀ (by positivity) hτlow 2
    have hfin : (n : ℝ) / (404496 * D ^ 4 * X ^ 7) ≤ (τ - D * η) ^ 2 / η := by
      rw [div_le_div_iff₀ (by positivity) hη]
      have e1 : (n : ℝ) * η ≤ X := by linarith
      calc (n : ℝ) * η ≤ X := e1
        _ = 404496 * D ^ 4 * X ^ 7 * (1 / (318 * D ^ 2 * X ^ 3) ^ 2 / 4) := by
            field_simp; ring
        _ ≤ 404496 * D ^ 4 * X ^ 7 * (τ ^ 2 / 4) := by gcongr
        _ ≤ 404496 * D ^ 4 * X ^ 7 * (τ - D * η) ^ 2 := by gcongr
        _ = (τ - D * η) ^ 2 * (404496 * D ^ 4 * X ^ 7) := by ring
    rw [neg_div]
    linarith
  · -- `h2τ`
    rw [hτdef]
    have : ε₀ / (6 * L) * 2 = 1 / (2 * L) * ε₀ * (2 / 3) := by field_simp; ring
    nlinarith [show 0 ≤ 1 / (2 * (L : ℝ)) * ε₀ by positivity]
  · -- `h3τ`
    rw [hτdef]
    have : 3 * (ε₀ / (6 * L)) = 1 / (2 * L) * ε₀ := by field_simp; ring
    rw [this]
    calc 1 / (2 * (L : ℝ)) * ε₀ ≤ 1 / (2 * L) * 1 := by gcongr
      _ = 1 / (2 * L) := mul_one _
  · exact hnum

end X1362
