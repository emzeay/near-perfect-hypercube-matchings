import X1362.NumAsym

/-!
# Repair numerics, part 1: the numerical fields of `RepairHyp`

`X1362-proof.md` l. 3167–3430. In the manuscript regime `δ = n^{-ε}`,
`ρ = δ^40`, `D = n - m - t` (`t ≤ n δ^20`, `m + 1 ≤ δ^{-1}`), chart dimension
`N = D + R ∈ {n - 1, n}`, reserve flag bound `sF ≤ 2ρD` and weights
`Nw = D + R`, `ω ≤ sF / |T|` with `|T| ≥ n δ^30` (`flat_reserve_out`),
internal labels `|Int'| ≤ n^B 2^{n - δn}` (that is `O(k δ^{-b})` with
`k ≤ 2^{n - n^{1-ε}}`), source cutoff `s₀ ≥ 2^{n - δn/2}`, new-pair density
`η ≤ n^B 2^{-δn}`, reserve density `ηr ≤ (m+1) 2ρ` (FR9 `hres`), a positive
small-set constant `δ₄`, and a cap `K` with `K/h ≥ δ^{-5}/n`
(l. 3333–3336), **`repair_numerics`** produces the constants
`c₁ c₂ κ ηi q lam₂ ε` satisfying every numerical field of `RepairHyp`
(`hD hs₀ hc₁ hc₂ hNw hκ hκ0 hκ1 hIc hnum hq0 hq1 hqδ hq2 hlam₁ hlam₂ hX hε
hfc hrg1 hrg2 hK`), for all `n ≥ n₀(ε, B)`, for any fixed `0 < ε < 1`.
The chosen values: `c₁ = c₂ = ε = 10^{-22}`, `κ = 10^{-20}`,
`ηi = |Int'| / 2^N`, `q = min (δ₄/2) (10^{-22}/Nw)`,
`lam₂ = 2 (1 + 10^{-22}) (1 + ω) / Nw`.

Asymptotic helpers: **`eventually_rpow_ge`** (`M ≤ n^ε` eventually) and
**`eventually_pow_le_two_rpow`** (`C n^A ≤ 2^{β n^{1-ε}}` eventually).
-/

namespace X1362

open Real

/-- Eventually `M ≤ n^ε`. -/
lemma eventually_rpow_ge {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → M ≤ (n : ℝ) ^ ε := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (max M 1 ^ (1 / ε))
  refine ⟨n₀, fun n hn => ?_⟩
  have h1 : max M 1 ^ (1 / ε) ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hn)
  have h0 : (0 : ℝ) ≤ max M 1 := le_trans zero_le_one (le_max_right _ _)
  have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
  rw [← Real.rpow_mul h0, one_div_mul_cancel hε.ne', Real.rpow_one] at h2
  exact (le_max_left _ _).trans h2

/-- Eventually `C n^A ≤ 2^{β n^{1-ε}}` (`ε < 1`, `β > 0`). -/
lemma eventually_pow_le_two_rpow {ε : ℝ} (hε1 : ε < 1) {C A β : ℝ} (hC : 0 < C) (hA : 0 ≤ A)
    (hβ : 0 < β) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → C * (n : ℝ) ^ A ≤ (2 : ℝ) ^ (β * (n : ℝ) ^ (1 - ε)) := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hbl : 0 < β * log 2 := by positivity
  obtain ⟨N1, hN1⟩ := pow_log_le_pow (a := 0) (b := 1 - ε)
    (C := (|log C| + A) / (β * log 2) + 1) (c := 1) (by linarith) (by positivity) le_rfl le_rfl
  refine ⟨max N1 2, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by linarith
  have h := hN1 n (le_trans (le_max_left _ _) hn)
  rw [Real.rpow_zero, mul_one] at h
  have hlog1 : 1 ≤ log (1 + n) := by
    rw [le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogn : log n ≤ log (1 + n) := log_le_log hnpos (by linarith)
  set L := log (1 + (n : ℝ))
  set Xc := (|log C| + A) / (β * log 2)
  have h3 : Xc * L ≤ (n : ℝ) ^ (1 - ε) :=
    calc Xc * L ≤ Xc * L + L := le_add_of_nonneg_right (by linarith)
      _ = (Xc + 1) * L := by ring
      _ ≤ _ := h
  have e3 : (|log C| + A) * L ≤ β * log 2 * (n : ℝ) ^ (1 - ε) :=
    calc (|log C| + A) * L = β * log 2 * (Xc * L) := by simp only [Xc]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hbl.le
  have e1 : log C ≤ |log C| * L :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlog1)
  have e2 : A * log n ≤ A * L := mul_le_mul_of_nonneg_left hlogn hA
  have e4 : (|log C| + A) * L = |log C| * L + A * L := by ring
  have key : log C + A * log n ≤ log 2 * (β * (n : ℝ) ^ (1 - ε)) := by
    have : log 2 * (β * (n : ℝ) ^ (1 - ε)) = β * log 2 * (n : ℝ) ^ (1 - ε) := by ring
    linarith
  calc C * (n : ℝ) ^ A = exp (log C + A * log n) := by
        rw [Real.rpow_def_of_pos hnpos, exp_add, exp_log hC, mul_comm (log (n : ℝ)) A]
    _ ≤ exp (log 2 * (β * (n : ℝ) ^ (1 - ε))) := exp_le_exp.mpr key
    _ = _ := (Real.rpow_def_of_pos (by norm_num) _).symm

set_option maxHeartbeats 4000000 in
/-- **The numerical fields of `RepairHyp` in the manuscript regime.** -/
theorem repair_numerics {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {B : ℝ} (hB : 0 ≤ B) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ δ : ℝ, δ = (n : ℝ) ^ (-ε) →
    ∀ (N D R m t sF Δm I K h : ℕ) (Nw Tc ω s₀ δ₄ η ηr : ℝ),
      D + m + t = n → (t : ℝ) ≤ n * δ ^ 20 → (m : ℝ) + 1 ≤ δ⁻¹ →
      N = D + R → n ≤ N + 1 → Nw = D + R →
      (sF : ℝ) ≤ 2 * δ ^ 40 * D →
      n * δ ^ 30 ≤ Tc → ω ≤ sF / Tc → 0 ≤ ω →
      Δm ≤ n → (I : ℝ) ≤ (n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n) →
      (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) ≤ s₀ → 0 < δ₄ →
      η ≤ (n : ℝ) ^ B * 2 ^ (-(δ * n)) → ηr ≤ (m + 1) * 2 * δ ^ 40 →
      0 < h → δ⁻¹ ^ 5 / n ≤ (K : ℝ) / h →
      ∃ c₁ c₂ κ ηi q lam₂ εX : ℝ,
        10 * sF + 10 ≤ D ∧ 0 ≤ s₀ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 1 + ω ≤ Nw ∧
        (∀ s : ℝ, s₀ < s → (1 + 30 * sF / D) * (1 + (ω + c₁ + 2 * (1 + ω) * c₂ +
          2 * (1 + ω) * Δm * I / s)) + 1 / (2 * s) ≤ 1 + κ) ∧
        0 ≤ κ ∧ κ ≤ 1 / 10 ∧ (I : ℝ) ≤ ηi * 2 ^ N ∧
        2 * (25 * κ ^ ((1 : ℝ) / 4) + ηr + ηi) + c₂ + η < 1 / 400 ∧
        0 < q ∧ q ≤ 1 ∧ q ≤ δ₄ / 2 ∧ q ≤ 1 / 2 ∧ q ≤ c₁ / Nw ∧ 0 < lam₂ ∧
        (Δm * I : ℝ) ≤ εX * s₀ ∧ 0 ≤ εX ∧
        q ≤ (K / h : ℝ) * c₂ - lam₂ ∧
        1 ≤ (K / h : ℝ) * (Nw / (1 + ω) - (1 + εX) / lam₂) ∧
        q ≤ lam₂ * ((K / h : ℝ) * (Nw / (1 + ω) - (1 + εX) / lam₂) - 1) ∧
        1 ≤ K ∧ 1 / q ≤ 2 / δ₄ + 10 ^ 22 * Nw := by
  obtain ⟨N1, hN1⟩ := eventually_rpow_ge hε0 (10 ^ 24)
  obtain ⟨N2, hN2⟩ := eventually_pow_le_two_rpow (ε := ε) hε1 (C := 10 ^ 22) (A := B + 1)
    (β := 1 / 2) (by norm_num) (by linarith) (by norm_num)
  refine ⟨max (max N1 N2) 1, ?_⟩
  intro n hn δ hδ N D R m t sF Δm I K h Nw Tc ω s₀ δ₄ η ηr hDmt ht hm hN hnN hNw hsF hTc hω hω0
    hΔm hI hs₀ hδ₄ hη hηr hh hK
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpe : (10 : ℝ) ^ 24 ≤ (n : ℝ) ^ ε := hN1 n (le_trans (le_trans (le_max_left _ _)
    (le_max_left _ _)) hn)
  have hpe0 : 0 < (n : ℝ) ^ ε := by positivity
  have hδe : δ = ((n : ℝ) ^ ε)⁻¹ := by rw [hδ, Real.rpow_neg hnpos.le]
  have hδ0 : 0 < δ := by rw [hδe]; positivity
  have hδinv : δ⁻¹ = (n : ℝ) ^ ε := by rw [hδe, inv_inv]
  have hδs : δ ≤ 1 / 10 ^ 24 := by
    rw [hδe, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) hpe
  have hδ1 : δ ≤ 1 := by linarith
  set X := δ * n with hXdef
  have hXe : X = (n : ℝ) ^ (1 - ε) := by
    rw [hXdef, hδ, show (1 - ε) = -ε + 1 by ring, Real.rpow_add hnpos, Real.rpow_one]
  have hmain : 10 ^ 22 * (n : ℝ) ^ (B + 1) ≤ (2 : ℝ) ^ (X / 2) := by
    have := hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    rw [hXe]; convert this using 2; ring
  have hnB1 : (1 : ℝ) ≤ (n : ℝ) ^ (B + 1) := Real.one_le_rpow hn1 (by linarith)
  have hnB0 : (0 : ℝ) ≤ (n : ℝ) ^ B := by positivity
  have hnBe : (n : ℝ) ^ (B + 1) = (n : ℝ) ^ B * n := Real.rpow_add_one hnpos.ne' B
  set E := (2 : ℝ) ^ (X / 2) with hEdef
  have hE0 : 0 < E := by positivity
  have hE22 : (10 : ℝ) ^ 22 ≤ E := by
    have : (10 : ℝ) ^ 22 ≤ 10 ^ 22 * (n : ℝ) ^ (B + 1) := le_mul_of_one_le_right (by norm_num) hnB1
    linarith
  have hX100 : 100 ≤ X := by
    by_contra hc
    push Not at hc
    have h1 : E < (2 : ℝ) ^ ((50 : ℕ) : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by push_cast; linarith)
    rw [Real.rpow_natCast] at h1
    have h50 : (2 : ℝ) ^ (50 : ℕ) < 10 ^ 22 := by norm_num
    linarith
  have hXn : X ≤ n := by rw [hXdef]; exact mul_le_of_le_one_left hnpos.le hδ1
  have hn100 : (100 : ℝ) ≤ n := le_trans hX100 hXn
  -- powers of two
  set P : ℝ := (2 : ℝ) ^ n with hPdef
  have hP0 : 0 < P := by positivity
  have hEE : E * E = (2 : ℝ) ^ X := by
    rw [hEdef, ← Real.rpow_add (by norm_num)]; congr 1; ring
  have hEP : E * E ≤ P := by
    rw [hEE, hPdef, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hXn
  have h2nX : (2 : ℝ) ^ ((n : ℝ) - X) = P / (E * E) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, hEE]
  have h2nX2 : (2 : ℝ) ^ ((n : ℝ) - X / 2) = P / E := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]
  have h2negX : (2 : ℝ) ^ (-X) = 1 / (E * E) := by
    rw [Real.rpow_neg (by norm_num), hEE, inv_eq_one_div]
  rw [h2nX] at hI
  rw [h2nX2] at hs₀
  rw [h2negX] at hη
  have hEs : E ≤ P / E := by rw [le_div_iff₀ hE0]; exact hEP
  have hs₀22 : (10 : ℝ) ^ 22 ≤ s₀ := le_trans hE22 (le_trans hEs hs₀)
  have hs₀0 : 0 < s₀ := lt_of_lt_of_le (by norm_num) hs₀22
  -- the sizes `D`, `Nw`
  have hDr : (D : ℝ) + m + t = n := by exact_mod_cast hDmt
  have hδ20 : δ ^ 20 ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by norm_num)
  have hδ40 : δ ^ 40 ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by norm_num)
  have hδ10 : δ ^ 10 ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by norm_num)
  have hδ39 : δ ^ 39 ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by norm_num)
  have hδinvX : δ⁻¹ = n / X := by rw [hXdef]; field_simp
  have hδinv100 : δ⁻¹ ≤ n / 100 := by
    rw [hδinvX]; exact div_le_div_of_nonneg_left hnpos.le (by norm_num) hX100
  have htn : (t : ℝ) ≤ n / 10 ^ 24 := by
    have : (n : ℝ) * δ ^ 20 ≤ n * (1 / 10 ^ 24) :=
      mul_le_mul_of_nonneg_left (hδ20.trans hδs) hnpos.le
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hDn2 : (n : ℝ) / 2 ≤ D := by linarith
  have hDn : (D : ℝ) ≤ n := by linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hNwD : (D : ℝ) ≤ Nw := by rw [hNw]; have : (0 : ℝ) ≤ R := Nat.cast_nonneg _; linarith
  have hNw50 : (50 : ℝ) ≤ Nw := by linarith
  have hNw0 : 0 < Nw := by linarith
  -- reserve flags and `ω`
  have hsF' : (sF : ℝ) ≤ 2 / 10 ^ 24 * D := by
    have : 2 * δ ^ 40 * D ≤ 2 * (1 / 10 ^ 24) * D := by
      gcongr; exact hδ40.trans hδs
    linarith
  have hsF0 : (0 : ℝ) ≤ sF := Nat.cast_nonneg _
  have hTc0 : 0 < (n : ℝ) * δ ^ 30 := by positivity
  have hωb : ω ≤ 1 / 10 ^ 22 := by
    have h1 : (sF : ℝ) / Tc ≤ sF / (n * δ ^ 30) := div_le_div_of_nonneg_left hsF0 hTc0 hTc
    have h2 : (sF : ℝ) / (n * δ ^ 30) ≤ 2 * δ ^ 10 := by
      rw [div_le_iff₀ hTc0]
      have : 2 * δ ^ 40 * D ≤ 2 * δ ^ 40 * n := by gcongr
      have e : 2 * δ ^ 10 * (n * δ ^ 30) = 2 * δ ^ 40 * n := by ring
      linarith
    have h3 : 2 * δ ^ 10 ≤ 2 * (1 / 10 ^ 24) := by gcongr; exact hδ10.trans hδs
    have h4 : (2 : ℝ) * (1 / 10 ^ 24) ≤ 1 / 10 ^ 22 := by norm_num
    linarith
  -- internal labels
  have hΔmr : (Δm : ℝ) ≤ n := by exact_mod_cast hΔm
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hΔmI : (Δm * I : ℝ) ≤ 1 / 10 ^ 22 * s₀ := by
    have h1 : (Δm * I : ℝ) ≤ n * ((n : ℝ) ^ B * (P / (E * E))) := mul_le_mul hΔmr hI hI0 hnpos.le
    have h2 : n * ((n : ℝ) ^ B * (P / (E * E))) = (n : ℝ) ^ (B + 1) / E * (P / E) := by
      rw [hnBe]; field_simp
    have h3 : (n : ℝ) ^ (B + 1) / E ≤ 1 / 10 ^ 22 := by
      rw [div_le_iff₀ hE0]; linarith
    have h4 : (n : ℝ) ^ (B + 1) / E * (P / E) ≤ 1 / 10 ^ 22 * s₀ :=
      mul_le_mul h3 hs₀ (by positivity) (by norm_num)
    linarith
  have hnBE : (n : ℝ) ^ B / E ≤ 1 / 10 ^ 22 := by
    rw [div_le_iff₀ hE0]
    have : (n : ℝ) ^ B ≤ (n : ℝ) ^ (B + 1) := by rw [hnBe]; exact le_mul_of_one_le_right hnB0 hn1
    linarith
  have hE1 : (1 : ℝ) ≤ E := le_trans (by norm_num) hE22
  have hηb : η ≤ 1 / 10 ^ 22 := by
    have : (n : ℝ) ^ B * (1 / (E * E)) ≤ (n : ℝ) ^ B / E := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left hnB0 hE0 (le_mul_of_one_le_right hE0.le hE1)
    linarith
  have h2N : P / 2 ≤ (2 : ℝ) ^ N := by
    have : P ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) hnN
    rw [pow_succ] at this; linarith
  have hηi : (I : ℝ) / 2 ^ N ≤ 2 / 10 ^ 22 := by
    have h2N0 : (0 : ℝ) < 2 ^ N := by positivity
    rw [div_le_iff₀ h2N0]
    have h1 : (n : ℝ) ^ B * (P / (E * E)) = (n : ℝ) ^ B / E * (P / E) := by field_simp
    have h2 : (n : ℝ) ^ B / E * (P / E) ≤ 1 / 10 ^ 22 * P :=
      mul_le_mul hnBE (div_le_self hP0.le hE1) (by positivity) (by norm_num)
    linarith
  have hηrb : ηr ≤ 2 / 10 ^ 24 := by
    have h1 : ((m : ℝ) + 1) * 2 * δ ^ 40 ≤ δ⁻¹ * 2 * δ ^ 40 := by gcongr
    have h2 : δ⁻¹ * 2 * δ ^ 40 = 2 * δ ^ 39 := by field_simp
    have h3 : 2 * δ ^ 39 ≤ 2 * (1 / 10 ^ 24) := by gcongr; exact hδ39.trans hδs
    linarith
  -- the cap
  have hA : (10 : ℝ) ^ 24 / n ≤ (K : ℝ) / h := by
    have h1 : δ⁻¹ ≤ δ⁻¹ ^ 5 := le_self_pow₀ (by rw [hδinv]; linarith) (by norm_num)
    have h2 : (10 : ℝ) ^ 24 / n ≤ δ⁻¹ ^ 5 / n :=
      div_le_div_of_nonneg_right (by rw [hδinv] at h1 ⊢; linarith) hnpos.le
    linarith
  set A : ℝ := (K : ℝ) / h with hAdef
  clear_value A
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hANw : 5 * 10 ^ 23 ≤ A * Nw := by
    have h1 : (10 : ℝ) ^ 24 / n * (n / 2) ≤ A * Nw :=
      mul_le_mul hA (by linarith) (by positivity) hA0.le
    have h2 : (10 : ℝ) ^ 24 / n * (n / 2) = 5 * 10 ^ 23 := by field_simp; norm_num
    linarith
  have hK1 : 1 ≤ K := by
    have hK0 : (0 : ℝ) < K := by
      by_contra hc
      push Not at hc
      have : (K : ℝ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
      rw [hAdef, this, zero_div] at hA0
      exact lt_irrefl _ hA0
    have : 0 < K := by exact_mod_cast hK0
    omega
  -- the constants
  set a : ℝ := 1 / 10 ^ 22 with hadef
  clear_value a
  have ha0 : 0 < a := by positivity
  set q := min (δ₄ / 2) (a / Nw) with hqdef
  set lam₂ := 2 * (1 + a) * (1 + ω) / Nw with hlamdef
  clear_value q lam₂
  have hq0 : 0 < q := by rw [hqdef]; exact lt_min (by positivity) (div_pos ha0 hNw0)
  have hqa : q ≤ a / Nw := by rw [hqdef]; exact min_le_right _ _
  have haNw : a / Nw ≤ a := div_le_self ha0.le (by linarith)
  have ha1 : a ≤ 1 / 2 := by rw [hadef]; norm_num
  have hlam0 : 0 < lam₂ := by rw [hlamdef]; exact div_pos (by nlinarith) hNw0
  have hlam2 : 2 / Nw ≤ lam₂ := by
    rw [hlamdef]
    apply div_le_div_of_nonneg_right _ hNw0.le
    have : 1 ≤ (1 + a) * (1 + ω) := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  have hY : Nw / (1 + ω) - (1 + a) / lam₂ = Nw / (2 * (1 + ω)) := by
    have h1 : (1 + ω) ≠ 0 := by linarith
    have h2 : (1 + a) ≠ 0 := by linarith
    have h3 : Nw ≠ 0 := hNw0.ne'
    rw [hlamdef]; field_simp; ring
  have hG : 2 ≤ A * (Nw / (2 * (1 + ω))) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ω))]
    have : a ≤ 1 := by linarith
    linarith
  refine ⟨a, a, 1 / 10 ^ 20, I / 2 ^ N, q, lam₂, a, ?_, hs₀0.le, ha0.le, ha0.le, ?_, ?_,
    by norm_num, by norm_num, ?_, ?_, hq0, ?_, (by rw [hqdef]; exact min_le_left _ _), ?_, hqa, hlam0, hΔmI, ha0.le,
    ?_, ?_, ?_, hK1, ?_⟩
  · -- `10 sF + 10 ≤ D`
    have : (10 * sF + 10 : ℝ) ≤ D := by
      have : (10 : ℝ) * (2 / 10 ^ 24 * D) ≤ D / 2 := by
        have : (10 : ℝ) * (2 / 10 ^ 24) ≤ 1 / 2 := by norm_num
        nlinarith
      linarith
    exact_mod_cast this
  · -- `1 + ω ≤ Nw`
    linarith
  · -- `hκ`
    intro s hs
    have hs0 : 0 < s := lt_trans hs₀0 hs
    have hx : 30 * (sF : ℝ) / D ≤ a := by
      rw [div_le_iff₀ hD0, hadef]
      have : (30 : ℝ) * (2 / 10 ^ 24 * D) ≤ 1 / 10 ^ 22 * D := by
        have : (30 : ℝ) * (2 / 10 ^ 24) ≤ 1 / 10 ^ 22 := by norm_num
        nlinarith
      linarith
    have hz : (Δm : ℝ) * I / s ≤ a := by
      rw [div_le_iff₀ hs0]
      have : a * s₀ ≤ a * s := mul_le_mul_of_nonneg_left hs.le ha0.le
      linarith
    have hw : 1 / (2 * s) ≤ a := by
      rw [div_le_iff₀ (by positivity), hadef]
      have : (10 : ℝ) ^ 22 ≤ s := by linarith
      have : (1 : ℝ) / 10 ^ 22 * (2 * 10 ^ 22) ≤ 1 / 10 ^ 22 * (2 * s) := by gcongr
      have e : (1 : ℝ) / 10 ^ 22 * (2 * 10 ^ 22) = 2 := by norm_num
      linarith
    have hx0 : (0 : ℝ) ≤ 30 * (sF : ℝ) / D := by positivity
    have hz0 : (0 : ℝ) ≤ (Δm : ℝ) * I / s := by positivity
    have e : (1 + 30 * (sF : ℝ) / D) * (1 + (ω + a + 2 * (1 + ω) * a +
        2 * (1 + ω) * Δm * I / s)) + 1 / (2 * s) =
        (1 + 30 * (sF : ℝ) / D) * (1 + (ω + a + 2 * (1 + ω) * a +
        2 * (1 + ω) * ((Δm : ℝ) * I / s))) + 1 / (2 * s) := by ring
    rw [e]
    calc (1 + 30 * (sF : ℝ) / D) * (1 + (ω + a + 2 * (1 + ω) * a +
          2 * (1 + ω) * ((Δm : ℝ) * I / s))) + 1 / (2 * s)
        ≤ (1 + a) * (1 + (a + a + 2 * (1 + a) * a + 2 * (1 + a) * a)) + a := by gcongr
      _ ≤ 1 + 1 / 10 ^ 20 := by rw [hadef]; norm_num
  · -- `hIc`
    rw [div_mul_cancel₀ _ (by positivity)]
  · -- `hnum`
    have hk : (1 / 10 ^ 20 : ℝ) ^ ((1 : ℝ) / 4) = 1 / 10 ^ 5 := by
      rw [show (1 / 10 ^ 20 : ℝ) = (1 / 10 ^ 5) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hk, hadef]
    have : (2 : ℝ) * (25 * (1 / 10 ^ 5) + 2 / 10 ^ 24 + 2 / 10 ^ 22) + 1 / 10 ^ 22 + 1 / 10 ^ 22
        < 1 / 400 := by norm_num
    linarith
  · -- `q ≤ 1`
    linarith
  · -- `q ≤ 1/2`
    linarith
  · -- `hfc`
    have e : A * a - lam₂ = (A * Nw * a - 2 * (1 + a) * (1 + ω)) / Nw := by
      rw [hlamdef]; field_simp
    rw [e]
    refine hqa.trans (div_le_div_of_nonneg_right ?_ hNw0.le)
    have h1 : 5 * 10 ^ 23 * a ≤ A * Nw * a := mul_le_mul_of_nonneg_right hANw ha0.le
    have h2 : (1 + a) * (1 + ω) ≤ (1 + a) * (1 + a) := by gcongr
    have h3 : (5 : ℝ) * 10 ^ 23 * a = 50 := by rw [hadef]; norm_num
    have h4 : (1 + a) * (1 + a) ≤ 3 / 2 := by rw [hadef]; norm_num
    linarith
  · -- `hrg1`
    rw [hY]; linarith
  · -- `hrg2`
    rw [hY]
    have h1 : lam₂ * 1 ≤ lam₂ * (A * (Nw / (2 * (1 + ω))) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam0.le
    have h2 : a / Nw ≤ 2 / Nw := div_le_div_of_nonneg_right (by linarith) hNw0.le
    linarith
  · -- `1/q`
    rcases min_choice (δ₄ / 2) (a / Nw) with hq | hq
    · rw [hqdef, hq, one_div_div]
      have : (0 : ℝ) ≤ 10 ^ 22 * Nw := by positivity
      linarith
    · rw [hqdef, hq, one_div_div, hadef, div_div_eq_mul_div, div_one]
      have : (2 : ℝ) / δ₄ ≥ 0 := by positivity
      linarith

end X1362
