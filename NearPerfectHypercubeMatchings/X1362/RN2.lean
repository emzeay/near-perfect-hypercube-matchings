import X1362.RN1

/-!
# Repair numerics, part 2: the closure numerics of the repair section

`X1362-proof.md` l. 3385–3410 (closing the erasure in the background cube).

* **`closure_hnum`** (explicit): if `16 Cb₀ ≤ δ Cb`, `Cb, sc ≤ 2^{n - δn/3}` and
  `n - δn/3 + 1 < G (1 - δ/16)`, then every `u` with `U0c ≤ Cb₀`,
  `U0c ≤ u ≤ Cb + sc` and `G (u - U0c) log 2 ≤ u log u` has `u ≤ Cb`.
* **`seed_le`**: the seed bound of `repair_box` is at most
  `|Int'| (1 + h (4 (1/q + 1)(N + 1) + 4))`.
* **`seed_regime`**: with `1/q ≤ 2/δ₄ + 10^22 Nw` (`repair_numerics`),
  `δ^4 ≤ δ₄`, `ε ≤ 1/4`, `Nw, h, N ≤ n`: the seed bound is at most
  `10^24 n^3 |Int'|`.
* **`closure_regime`** (asymptotic, `0 < ε ≤ 1/4`): in the regime `δ = n^{-ε}`,
  `D = n - m - t`, `sF ≤ 2δ^40 D`, `a ≤ δn/16`, `sc ≤ 2^{n - δn/3}`, a seed
  bound `Cb₀ ≤ C n^B 2^{n - δn}`: `haδ : a ≤ D - sF`, and `Cb = ⌈16 Cb₀/δ⌉₊`
  satisfies `Cb₀ ≤ Cb ≤ 2^{n - 3δn/4}` and the closure implication for every
  seed size `U0c ≤ Cb₀`.
* **`repair_section_hnum_unsat`**, **`repair_section_hnum_unsat_seed`**: the
  closure hypothesis `hnum` exactly as stated in `repair_section`
  (`RepairSection.lean`, and `repair_section_two`, `WG2.lean`), which
  quantifies over all `U0c ≤ Cb`, is false as soon as `sc ≥ 1` and
  `D - sF - a ≤ Cb`; in particular whenever `|Int'| ≥ 1`, `h ≥ 1`, `q D ≤ 1`
  and the seed bound is `≤ Cb` (`hCb`). The manuscript's argument
  (l. 3396–3401) only needs the seed to be `≤ δ Cb / C`; see `RN3.lean`.
-/

namespace X1362

open Finset Real

/-- **The closure numerics, explicit form.** -/
theorem closure_hnum {n G sc Cb₀ Cb : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    (hgap : (n : ℝ) - δ * n / 3 + 1 < (G : ℝ) * (1 - δ / 16))
    (hCb₀ : 16 * (Cb₀ : ℝ) ≤ δ * Cb)
    (hCb : (Cb : ℝ) ≤ 2 ^ ((n : ℝ) - δ * n / 3)) (hsc : (sc : ℝ) ≤ 2 ^ ((n : ℝ) - δ * n / 3)) :
    ∀ u U0c : ℕ, U0c ≤ Cb₀ → U0c ≤ u → u ≤ Cb + sc →
      (G : ℝ) * (u - U0c) * log 2 ≤ u * log u → u ≤ Cb := by
  intro u U0c hU0 _ hu hineq
  by_contra hc
  push Not at hc
  have hu1 : (Cb : ℝ) + 1 ≤ u := by exact_mod_cast hc
  have hCb0 : (0 : ℝ) ≤ Cb := Nat.cast_nonneg _
  have hupos : (0 : ℝ) < u := by linarith
  have hU0r : (U0c : ℝ) ≤ Cb₀ := by exact_mod_cast hU0
  have hsmall : (U0c : ℝ) ≤ δ * u / 16 := by
    have : δ * Cb ≤ δ * u := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
    linarith
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hlow : (G : ℝ) * (u * (1 - δ / 16)) * log 2 ≤ (G : ℝ) * (u - U0c) * log 2 := by
    apply mul_le_mul_of_nonneg_right _ hl2.le
    apply mul_le_mul_of_nonneg_left _ hG0
    linarith
  set Y := (n : ℝ) - δ * n / 3 with hY
  have hu2 : (u : ℝ) ≤ 2 ^ (Y + 1) := by
    have : (u : ℝ) ≤ Cb + sc := by exact_mod_cast hu
    rw [Real.rpow_add_one (by norm_num)]; linarith
  have hlogu : log u ≤ (Y + 1) * log 2 := by
    rw [← Real.log_rpow (by norm_num)]; exact log_le_log hupos hu2
  have hup : (u : ℝ) * log u ≤ u * ((Y + 1) * log 2) := mul_le_mul_of_nonneg_left hlogu hupos.le
  have hcomb : (G : ℝ) * (1 - δ / 16) * (u * log 2) ≤ (Y + 1) * (u * log 2) := by
    have e1 : (G : ℝ) * (1 - δ / 16) * (u * log 2) = (G : ℝ) * (u * (1 - δ / 16)) * log 2 := by ring
    have e2 : (Y + 1) * (u * log 2) = u * ((Y + 1) * log 2) := by ring
    linarith
  have := le_of_mul_le_mul_right hcomb (by positivity)
  linarith

/-- **The seed bound of `repair_box`**, in real form. -/
lemma seed_le (I h L N : ℕ) {q : ℝ} (hq : 0 < q) (hL : L ≤ 2 ^ N) :
    ((I + h * I * (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2) : ℕ) : ℝ) ≤
      I * (1 + h * (4 * (1 / q + 1) * (N + 1) + 4)) := by
  have hlog : Nat.log 2 L ≤ N := (Nat.log_mono_right hL).trans (Nat.log_pow (by norm_num) N).le
  have hlog' : ((Nat.log 2 L : ℕ) : ℝ) + 1 ≤ N + 1 := by
    have : ((Nat.log 2 L : ℕ) : ℝ) ≤ N := by exact_mod_cast hlog
    linarith
  have hc : (⌈1 / q⌉₊ : ℝ) ≤ 1 / q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  calc ((I + h * I * (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2) : ℕ) : ℝ)
      = (I : ℝ) * (1 + h * (4 * (⌈1 / q⌉₊ : ℝ) * ((Nat.log 2 L : ℕ) + 1) + 4)) := by
        push_cast; ring
    _ ≤ _ := by gcongr

/-- **The seed bound in the regime**: at most `10^24 n^3 |Int'|`. -/
theorem seed_regime {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {n I h L N : ℕ} (hn : 1 ≤ n)
    {δ q δ₄ Nw : ℝ} (hδ : δ = (n : ℝ) ^ (-ε)) (hq : 0 < q) (hq' : 1 / q ≤ 2 / δ₄ + 10 ^ 22 * Nw)
    (hδ₄ : δ ^ 4 ≤ δ₄) (hNw : Nw ≤ n) (hh : h ≤ n) (hN : N ≤ n) (hL : L ≤ 2 ^ N) :
    ((I + h * I * (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2) : ℕ) : ℝ) ≤
      10 ^ 24 * (n : ℝ) ^ 3 * I := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  -- `2/δ₄ ≤ 2 n`
  have h4 : (δ ^ 4)⁻¹ ≤ (n : ℝ) := by
    have e : (δ ^ 4)⁻¹ = (n : ℝ) ^ (ε * (4 : ℕ)) := by
      rw [Real.rpow_mul_natCast hnpos.le, hδ, Real.rpow_neg hnpos.le, inv_pow, inv_inv]
    rw [e]
    calc (n : ℝ) ^ (ε * (4 : ℕ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
      _ = n := Real.rpow_one _
  have hδ₄0 : 0 < δ₄ := lt_of_lt_of_le (by positivity) hδ₄
  have h2δ : 2 / δ₄ ≤ 2 * n := by
    have h1 : 1 / δ₄ ≤ 1 / δ ^ 4 := one_div_le_one_div_of_le (by positivity) hδ₄
    have h2 : 1 / δ ^ 4 ≤ n := by rw [one_div]; exact h4
    have e : 2 / δ₄ = 2 * (1 / δ₄) := by ring
    linarith
  have hqn : 1 / q + 1 ≤ (10 ^ 22 + 3) * n := by
    have : (10 : ℝ) ^ 22 * Nw ≤ 10 ^ 22 * n := by gcongr
    linarith
  have hNr : (N : ℝ) + 1 ≤ 2 * n := by
    have : (N : ℝ) ≤ n := by exact_mod_cast hN
    linarith
  have hhr : (h : ℝ) ≤ n := by exact_mod_cast hh
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg _
  have hq1 : 0 ≤ 1 / q + 1 := by positivity
  have hN0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hstep : 4 * (1 / q + 1) * (N + 1) + 4 ≤ (8 * (10 ^ 22 + 3) + 4) * (n : ℝ) ^ 2 := by
    have h1 : (1 / q + 1) * ((N : ℝ) + 1) ≤ ((10 ^ 22 + 3) * n) * (2 * n) :=
      mul_le_mul hqn hNr hN0 (by positivity)
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
    have e : ((10 ^ 22 + 3) * (n : ℝ)) * (2 * n) = 2 * (10 ^ 22 + 3) * (n : ℝ) ^ 2 := by ring
    linarith
  have hstep2 : (h : ℝ) * (4 * (1 / q + 1) * (N + 1) + 4) ≤ n * ((8 * (10 ^ 22 + 3) + 4) * (n : ℝ) ^ 2) :=
    mul_le_mul hhr hstep (by positivity) hnpos.le
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  have hbig : 1 + (h : ℝ) * (4 * (1 / q + 1) * (N + 1) + 4) ≤ 10 ^ 24 * (n : ℝ) ^ 3 := by
    have e : (n : ℝ) * ((8 * (10 ^ 22 + 3) + 4) * (n : ℝ) ^ 2) = (8 * (10 ^ 22 + 3) + 4) * (n : ℝ) ^ 3 := by
      ring
    linarith
  calc _ ≤ (I : ℝ) * (1 + h * (4 * (1 / q + 1) * (N + 1) + 4)) := seed_le I h L N hq hL
    _ ≤ I * (10 ^ 24 * (n : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hbig hI0
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **The closure numerics in the regime.** -/
theorem closure_regime {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {B C : ℝ} (hB : 0 ≤ B)
    (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ δ : ℝ, δ = (n : ℝ) ^ (-ε) →
    ∀ (D m t sF a sc Cb₀ : ℕ),
      D + m + t = n → (t : ℝ) ≤ n * δ ^ 20 → (m : ℝ) + 1 ≤ δ⁻¹ →
      (sF : ℝ) ≤ 2 * δ ^ 40 * D → (a : ℝ) ≤ δ * n / 16 →
      (sc : ℝ) ≤ 2 ^ ((n : ℝ) - δ * n / 3) →
      (Cb₀ : ℝ) ≤ C * (n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n) →
      a ≤ D - sF ∧ Cb₀ ≤ ⌈16 * (Cb₀ : ℝ) / δ⌉₊ ∧
      (⌈16 * (Cb₀ : ℝ) / δ⌉₊ : ℝ) ≤ 2 ^ ((n : ℝ) - 3 * (δ * n) / 4) ∧
      ∀ u U0c : ℕ, U0c ≤ Cb₀ → U0c ≤ u → u ≤ ⌈16 * (Cb₀ : ℝ) / δ⌉₊ + sc →
        ((D - sF - a : ℕ) : ℝ) * (u - U0c) * log 2 ≤ u * log u → u ≤ ⌈16 * (Cb₀ : ℝ) / δ⌉₊ := by
  obtain ⟨N1, hN1⟩ := eventually_rpow_ge hε0 100
  obtain ⟨N2, hN2⟩ := eventually_rpow_ge (ε := 1 - 2 * ε) (by linarith) 100
  obtain ⟨N3, hN3⟩ := eventually_pow_le_two_rpow (ε := ε) (by linarith) (C := 32 * C)
    (A := B + 1) (β := 1 / 4) (by positivity) (by linarith) (by norm_num)
  refine ⟨max (max N1 N2) (max N3 1), ?_⟩
  intro n hn δ hδ D m t sF a sc Cb₀ hDmt ht hm hsF ha hsc hCb₀
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hpe : (100 : ℝ) ≤ (n : ℝ) ^ ε := hN1 n (le_trans (le_trans (le_max_left _ _)
    (le_max_left _ _)) hn)
  have hp2 : (100 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * ε) := hN2 n (le_trans (le_trans (le_max_right _ _)
    (le_max_left _ _)) hn)
  have hδe : δ = ((n : ℝ) ^ ε)⁻¹ := by rw [hδ, Real.rpow_neg hnpos.le]
  have hδ0 : 0 < δ := by rw [hδe]; positivity
  have hδinv : δ⁻¹ = (n : ℝ) ^ ε := by rw [hδe, inv_inv]
  have hδs : δ ≤ 1 / 100 := by
    rw [hδe, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hpe
  have hδ1 : δ ≤ 1 := by linarith
  set X := δ * n with hXdef
  clear_value X
  have hXe : X = (n : ℝ) ^ (1 - ε) := by
    rw [hXdef, hδ, show (1 - ε) = -ε + 1 by ring, Real.rpow_add hnpos, Real.rpow_one]
  have hXδ : X = (n : ℝ) ^ (1 - 2 * ε) * δ⁻¹ := by
    rw [hXe, hδinv, ← Real.rpow_add hnpos]; congr 1; ring
  have hinvX : δ⁻¹ ≤ X / 100 := by
    rw [hXδ]
    have h0 : 0 < δ⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_right hp2 h0.le
    linarith
  have hXn : X ≤ n := by rw [hXdef]; exact mul_le_of_le_one_left hnpos.le hδ1
  have hinv1 : (1 : ℝ) ≤ δ⁻¹ := by rw [hδinv]; linarith
  have hX100 : 100 ≤ X := by linarith
  -- the asymptotic power bound
  set E := (2 : ℝ) ^ (X / 4) with hEdef
  clear_value E
  have hmain : 32 * C * (n : ℝ) ^ (B + 1) ≤ E := by
    have := hN3 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    rw [hEdef, hXe]; convert this using 2; ring
  have hE0 : 0 < E := by rw [hEdef]; positivity
  have hnB0 : (0 : ℝ) ≤ (n : ℝ) ^ B := by positivity
  have hnBe : (n : ℝ) ^ (B + 1) = (n : ℝ) ^ B * n := Real.rpow_add_one hnpos.ne' B
  -- sizes
  have hDr : (D : ℝ) + m + t = n := by exact_mod_cast hDmt
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hδ19 : δ ^ 19 ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by norm_num)
  have hδ39 : δ ^ 39 ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by norm_num)
  have htX : (t : ℝ) ≤ X / 100 := by
    have e : (n : ℝ) * δ ^ 20 = X * δ ^ 19 := by rw [hXdef]; ring
    have : X * δ ^ 19 ≤ X * (1 / 100) := mul_le_mul_of_nonneg_left (hδ19.trans hδs) (by linarith)
    linarith
  have hDlow : (n : ℝ) - X / 50 ≤ D := by linarith
  have hDn : (D : ℝ) ≤ n := by linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hsFX : (sF : ℝ) ≤ X / 50 := by
    have e : 2 * δ ^ 40 * (n : ℝ) = 2 * X * δ ^ 39 := by rw [hXdef]; ring
    have h1 : 2 * δ ^ 40 * (D : ℝ) ≤ 2 * δ ^ 40 * n := by gcongr
    have h2 : 2 * X * δ ^ 39 ≤ 2 * X * (1 / 100) :=
      mul_le_mul_of_nonneg_left (hδ39.trans hδs) (by linarith)
    linarith
  have haX : (a : ℝ) ≤ X / 16 := ha
  -- `haδ`
  have hasF : a + sF ≤ D := by
    have : (a : ℝ) + sF ≤ D := by linarith
    exact_mod_cast this
  have hG : ((D - sF - a : ℕ) : ℝ) = D - sF - a := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add]; ring
  -- the threshold
  set Cb := ⌈16 * (Cb₀ : ℝ) / δ⌉₊ with hCbdef
  have hceil : 16 * (Cb₀ : ℝ) / δ ≤ Cb := by rw [hCbdef]; exact Nat.le_ceil _
  have hceil' : (Cb : ℝ) < 16 * (Cb₀ : ℝ) / δ + 1 := by
    rw [hCbdef]; exact Nat.ceil_lt_add_one (by positivity)
  clear_value Cb
  have hCb0r : (0 : ℝ) ≤ Cb₀ := Nat.cast_nonneg _
  have hCb₀Cb : Cb₀ ≤ Cb := by
    have : (Cb₀ : ℝ) ≤ 16 * (Cb₀ : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]; nlinarith
    exact_mod_cast this.trans hceil
  -- powers of two
  set P : ℝ := (2 : ℝ) ^ n with hPdef
  clear_value P
  have hP0 : 0 < P := by rw [hPdef]; positivity
  have hE4 : (2 : ℝ) ^ X = E ^ 4 := by
    rw [hEdef, ← Real.rpow_mul_natCast (by norm_num)]; congr 1; push_cast; ring
  have hE3 : (2 : ℝ) ^ (3 * X / 4) = E ^ 3 := by
    rw [hEdef, ← Real.rpow_mul_natCast (by norm_num)]; congr 1; push_cast; ring
  have h2nX : (2 : ℝ) ^ ((n : ℝ) - X) = P / E ^ 4 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, hE4, hPdef]
  have h2n3X : (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) = P / E ^ 3 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, hE3, hPdef]
  have hE3P : 2 * E ^ 3 ≤ P := by
    have h1 : (2 : ℝ) * 2 ^ (3 * X / 4) = 2 ^ (3 * X / 4 + 1) := by
      rw [Real.rpow_add_one (by norm_num)]; ring
    rw [← hE3, h1, hPdef, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [h2nX] at hCb₀
  have hCbup : (Cb : ℝ) ≤ P / E ^ 3 := by
    have h1 : 16 * (Cb₀ : ℝ) / δ ≤ 16 * (C * (n : ℝ) ^ B * (P / E ^ 4)) * δ⁻¹ := by
      rw [div_eq_mul_inv]; gcongr
    have h2 : 16 * (C * (n : ℝ) ^ B * (P / E ^ 4)) * δ⁻¹ ≤ 16 * (C * (n : ℝ) ^ B * (P / E ^ 4)) * n := by
      gcongr; linarith
    have h3 : 16 * (C * (n : ℝ) ^ B * (P / E ^ 4)) * n = (16 * C * (n : ℝ) ^ (B + 1) / E) * (P / E ^ 3) := by
      rw [hnBe]; field_simp; try ring
    have h4 : 16 * C * (n : ℝ) ^ (B + 1) / E ≤ 1 / 2 := by
      rw [div_le_iff₀ hE0]; linarith
    have h5 : (16 * C * (n : ℝ) ^ (B + 1) / E) * (P / E ^ 3) ≤ 1 / 2 * (P / E ^ 3) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have h6 : (1 : ℝ) ≤ 1 / 2 * (P / E ^ 3) := by
      have hE3 : 0 < E ^ 3 := by positivity
      calc (1 : ℝ) = 1 / 2 * (2 * E ^ 3 / E ^ 3) := by field_simp
        _ ≤ 1 / 2 * (P / E ^ 3) := by gcongr
    linarith
  have hCbup' : (Cb : ℝ) ≤ 2 ^ ((n : ℝ) - 3 * X / 4) := by rw [h2n3X]; exact hCbup
  refine ⟨by omega, hCb₀Cb, hCbup', ?_⟩
  -- the closure implication
  intro u U0c hU0 hU0u hu hineq
  refine closure_hnum (n := n) (G := D - sF - a) (sc := sc) (Cb₀ := Cb₀) (Cb := Cb) hδ0 ?_ ?_ ?_ (by rw [← hXdef]; exact hsc)
    u U0c hU0 hU0u hu hineq
  · rw [hG]
    have hGn : (D : ℝ) - sF - a ≤ n := by
      have : (0 : ℝ) ≤ sF := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ a := Nat.cast_nonneg _
      linarith
    have hGn' : ((D : ℝ) - sF - a) * (δ / 16) ≤ n * (δ / 16) :=
      mul_le_mul_of_nonneg_right hGn (by positivity)
    have e : (n : ℝ) * (δ / 16) = X / 16 := by rw [hXdef]; ring
    have e2 : ((D : ℝ) - sF - a) * (1 - δ / 16) = ((D : ℝ) - sF - a) - ((D : ℝ) - sF - a) * (δ / 16) := by
      ring
    linarith
  · have := mul_le_mul_of_nonneg_left hceil hδ0.le
    have e : δ * (16 * (Cb₀ : ℝ) / δ) = 16 * Cb₀ := by field_simp
    linarith
  · refine hCbup'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    linarith

/-- **The closure hypothesis of `repair_section` as stated is unsatisfiable** once
`sc ≥ 1` and `G = D - sF - a ≤ Cb`: take `U0c = Cb`, `u = Cb + 1`. -/
theorem repair_section_hnum_unsat {G sc Cb : ℕ} (hsc : 1 ≤ sc) (hG : G ≤ Cb) :
    ¬ ∀ u U0c : ℕ, U0c ≤ Cb → U0c ≤ u → u ≤ Cb + sc →
      (G : ℝ) * (u - U0c) * log 2 ≤ u * log u → u ≤ Cb := by
  intro H
  have key : (G : ℝ) * (((Cb + 1 : ℕ) : ℝ) - (Cb : ℝ)) * log 2 ≤
      ((Cb + 1 : ℕ) : ℝ) * log ((Cb + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    rw [add_sub_cancel_left, mul_one]
    have hl2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    rcases Nat.eq_zero_or_pos G with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg (by positivity) (log_nonneg (by linarith [(Nat.cast_nonneg Cb : (0 : ℝ) ≤ Cb)]))
    · have hCb1 : (1 : ℝ) ≤ Cb := by exact_mod_cast le_trans h0 hG
      have h1 : (G : ℝ) ≤ Cb + 1 := by
        have : (G : ℝ) ≤ Cb := by exact_mod_cast hG
        linarith
      have h2 : log 2 ≤ log ((Cb : ℝ) + 1) := log_le_log (by norm_num) (by linarith)
      exact mul_le_mul h1 h2 hl2 (by positivity)
  have := H (Cb + 1) Cb le_rfl (by omega) (by omega) key
  omega

/-- **Unsatisfiability in terms of `hCb`**: with `|Int'| ≥ 1`, `h ≥ 1`, `q D ≤ 1` (e.g.
`q ≤ c₁/Nw` with `c₁ ≤ 1`, `Nw ≥ D`), the hypotheses `hCb` and `hnum` of
`repair_section` contradict each other once `sc ≥ 1`. -/
theorem repair_section_hnum_unsat_seed {I h L D sF a sc Cb : ℕ} {q : ℝ} (hsc : 1 ≤ sc)
    (hI : 1 ≤ I) (hh : 1 ≤ h) (hq : 0 < q) (hqD : q * D ≤ 1)
    (hCb : I + h * I * (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2) ≤ Cb) :
    ¬ ∀ u U0c : ℕ, U0c ≤ Cb → U0c ≤ u → u ≤ Cb + sc →
      ((D - sF - a : ℕ) : ℝ) * (u - U0c) * log 2 ≤ u * log u → u ≤ Cb := by
  apply repair_section_hnum_unsat hsc
  have hDc : D ≤ ⌈1 / q⌉₊ := by
    have h1 : (D : ℝ) ≤ 1 / q := by rw [le_div_iff₀ hq]; linarith
    exact_mod_cast h1.trans (Nat.le_ceil _)
  have h1 : ⌈1 / q⌉₊ ≤ ⌈1 / q⌉₊ * (Nat.log 2 L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : 2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2 ≤
      h * I * (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  calc D - sF - a ≤ D := (Nat.sub_le (D - sF) a).trans (Nat.sub_le D sF)
    _ ≤ ⌈1 / q⌉₊ := hDc
    _ ≤ ⌈1 / q⌉₊ * (Nat.log 2 L + 1) := h1
    _ ≤ 2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2 := by omega
    _ ≤ h * I * (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2) := h2
    _ ≤ I + h * I * (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 L + 1)) + 1) + 2) := Nat.le_add_left _ _
    _ ≤ Cb := hCb

end X1362
