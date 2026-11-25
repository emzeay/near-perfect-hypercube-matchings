import X1362.RX1

/-!
# The finish-side regime, part 2: the regime and the finish-ready forest

The regime (`X1362-proof.md` l. 2711–2716), for `n` and constants `ε, Cm`:
`δ = n^{-ε}`, `m = ⌈Cm log₂(1/δ)⌉`, `t = 2⌊nδ^24/2⌋` (even, `≍ nδ^24`), `D = n - m - t`,
`d = D + t = n - m`, `ρ = δ^40` with `sF = ⌊2ρD⌋`, `sF₀ = ⌈ρD/2⌉`, the expansion
`a = b = ⌈δ^250 n⌉ + m`, the source bound `sX = ⌈2^{n - δn/2}⌉`, the reserve cut size
`sc = ⌊2^{n - δn/2}⌋`, the thickening `h = ⌊nδ^24/4⌋`, `K = 1`, `δ₄ = δ^4`,
`ηn = n^{B₀+2} 2^{-δn}`, `ηc = 1/h`, `εc = a₀ = δ^250`, `Kd = 250`.

**`finishReady_regime`**: there are `ε > 0`, `Cm > 0` and `n₀` such that for all `n ≥ n₀`,
a survivor output `SurvReady M j D t sF₀ sF b sc Jmax sX ηr dem u κ lamO` with these
parameters, either no weak axis of `M` or `j` weak, and the survivor-side bounds
`Jmax ≤ n^{B₀} 2^{n - δn}`, `ηr ≤ 6ρ`, `lamO ≤ β'/64`, `1/2 ≤ u`, `u (1 + δ^4) ≤ dem`,
`κ ≤ δ^{-5}/n`, give a finish-ready forest.
-/

namespace X1362

open Finset Real

/-- `δ = n^{-ε}`. -/
noncomputable def rxδ (ε : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-ε)
/-- `m = ⌈Cm log₂(1/δ)⌉`. -/
noncomputable def rxm (ε Cm : ℝ) (n : ℕ) : ℕ := ⌈Cm * logb 2 (1 / rxδ ε n)⌉₊
/-- `t = 2⌊nδ^24/2⌋`. -/
noncomputable def rxt (ε : ℝ) (n : ℕ) : ℕ := 2 * ⌊(n : ℝ) * rxδ ε n ^ 24 / 2⌋₊
/-- `D = n - m - t`. -/
noncomputable def rxD (ε Cm : ℝ) (n : ℕ) : ℕ := n - rxm ε Cm n - rxt ε n
/-- `h = ⌊nδ^24/4⌋`. -/
noncomputable def rxh (ε : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) * rxδ ε n ^ 24 / 4⌋₊
/-- `sF = ⌊2ρD⌋`, `ρ = δ^40`. -/
noncomputable def rxsF (ε Cm : ℝ) (n : ℕ) : ℕ := ⌊2 * rxδ ε n ^ 40 * rxD ε Cm n⌋₊
/-- `sF₀ = ⌈ρD/2⌉`. -/
noncomputable def rxsF₀ (ε Cm : ℝ) (n : ℕ) : ℕ := ⌈rxδ ε n ^ 40 * rxD ε Cm n / 2⌉₊
/-- `a = b = ⌈δ^250 n⌉ + m`. -/
noncomputable def rxa (ε Cm : ℝ) (n : ℕ) : ℕ := ⌈rxδ ε n ^ 250 * n⌉₊ + rxm ε Cm n
/-- `sc = ⌊2^{n - δn/2}⌋`. -/
noncomputable def rxsc (ε : ℝ) (n : ℕ) : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) - rxδ ε n * n / 2)⌋₊
/-- `sX = ⌈2^{n - δn/2}⌉`. -/
noncomputable def rxsX (ε : ℝ) (n : ℕ) : ℕ := ⌈(2 : ℝ) ^ ((n : ℝ) - rxδ ε n * n / 2)⌉₊

lemma two_rpow_mul_pow (x : ℝ) (k : ℕ) : (2 : ℝ) ^ x * 2 ^ k = (2 : ℝ) ^ (x + k) := by
  rw [Real.rpow_add (by norm_num), Real.rpow_natCast]

lemma two_rpow_mono {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

set_option maxHeartbeats 8000000 in
/-- **The regime numerics** (elementary, from the base facts). -/
theorem regime_facts {Cm B₀ β' : ℝ} (hCm : 0 < Cm) (hB₀ : 0 ≤ B₀) (hβ : 0 < β')
    {n m t D h a sF sF₀ sc sX Jmax : ℕ} {δ ηr dem u κ lamO : ℝ}
    (hδ0 : 0 < δ) (hδ2 : δ ≤ 1 / 2) (hL2 : 2 ≤ Cm * logb 2 (1 / δ))
    (hLZ : Cm * logb 2 (1 / δ) + 2 ≤ δ⁻¹) (hY48 : 48 * (n * δ ^ 24) ≤ δ * n)
    (hZ48 : 48 * δ⁻¹ ≤ δ * n) (_hX48 : 48 ≤ δ * n) (h30 : 2 * (n * δ ^ 30) ≤ n * δ ^ 24)
    (hY16 : 16 ≤ n * δ ^ 24) (h250 : 16 * (n * δ ^ 250) ≤ n * δ ^ 24)
    (hexp : (4000 + 256 / β') * (n : ℝ) ^ (B₀ + 1) ≤ (2 : ℝ) ^ (δ * n / 8)) (hN2 : 2 ≤ (n : ℝ))
    (em : m = ⌈Cm * logb 2 (1 / δ)⌉₊) (et : t = 2 * ⌊(n : ℝ) * δ ^ 24 / 2⌋₊) (eD : D = n - m - t)
    (eh : h = ⌊(n : ℝ) * δ ^ 24 / 4⌋₊) (esF : sF = ⌊2 * δ ^ 40 * D⌋₊)
    (esF₀ : sF₀ = ⌈δ ^ 40 * D / 2⌉₊) (ea : a = ⌈δ ^ 250 * n⌉₊ + m)
    (esc : sc = ⌊(2 : ℝ) ^ ((n : ℝ) - δ * n / 2)⌋₊) (esX : sX = ⌈(2 : ℝ) ^ ((n : ℝ) - δ * n / 2)⌉₊)
    (hJ : (Jmax : ℝ) ≤ (n : ℝ) ^ B₀ * 2 ^ ((n : ℝ) - δ * n)) (hηr : ηr ≤ 6 * δ ^ 40)
    (hlam : lamO ≤ β' / 64) (hu : 1 / 2 ≤ u) (hud : u * (1 + δ ^ 4) ≤ dem)
    (hκ : κ ≤ δ⁻¹ ^ 5 / n) :
    D + t = n - m ∧ n - (n - m) = m ∧
    (t : ℝ) ≤ n * δ ^ 20 ∧ (m : ℝ) + 1 ≤ δ⁻¹ ∧ (sF : ℝ) ≤ 2 * δ ^ 40 * D ∧
    (n : ℝ) * δ ^ 30 ≤ ((n - D : ℕ) : ℝ) ∧ (n : ℝ) * δ ^ 30 ≤ ((n - 1 - D : ℕ) : ℝ) ∧
    2 * (Jmax : ℝ) ≤ (n : ℝ) ^ (B₀ + 2) * 2 ^ ((n : ℝ) - δ * n) ∧
    (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) ≤ sX ∧
    2 * (Jmax : ℝ) ≤ (n : ℝ) ^ (B₀ + 2) * 2 ^ (-(δ * n)) * 2 ^ n ∧
    2 * (Jmax : ℝ) ≤ (n : ℝ) ^ (B₀ + 2) * 2 ^ (-(δ * n)) * 2 ^ (n - 1) ∧
    ηr ≤ ((m : ℝ) + 1) * 2 * δ ^ 40 ∧
    0 < h ∧ 2 * h ≤ n - D ∧ 2 * h ≤ n - 1 - D ∧ δ⁻¹ ^ 5 / n ≤ ((1 : ℕ) : ℝ) / h ∧
    0 < u ∧ κ / u ≤ ((1 : ℕ) : ℝ) / h ∧
    (a : ℝ) ≤ δ * n / 16 ∧ (sc : ℝ) ≤ 2 ^ ((n : ℝ) - δ * n / 3) ∧
    (2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ (n - D) ≤ sX ∧
    κ / dem ≤ 1 / (h : ℝ) ∧ u / dem ≤ 1 - δ ^ 250 ∧ (0 : ℝ) < 1 / (h : ℝ) ∧
    1 / (h : ℝ) * n * δ ^ 250 ≤ 1 ∧ δ ^ 250 * n ≤ (sF₀ : ℝ) ∧ δ ^ 250 ≤ 1 ∧
    Cm * logb 2 (1 / δ) ≤ m ∧ (m : ℝ) ≤ Cm * logb 2 (1 / δ) + 1 ∧ 2 ≤ m ∧
    (2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t ≤ 2 ^ ((n : ℝ) - δ * n / 2) ∧
    2 * ((n - m : ℕ) : ℝ) * ((2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t) ≤ sc ∧
    δ ^ 250 * ((n - m : ℕ) : ℝ) + m ≤ min (a : ℝ) (a : ℝ) ∧
    32 * (lamO * 2 ^ n + 2 * Jmax) ≤ β' * 2 ^ (n - m) * 2 ^ m ∧
    8 * ((m : ℝ) + 1) * ((2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t * 2 ^ m) +
      (2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t + 4 * Jmax / 2 ^ m < 2 ^ (n - m) / 100 := by
  have hδ1 : δ ≤ 1 := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  -- the powers of `δ`, as atoms
  have r1 : δ ^ 24 ≤ δ ^ 20 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
  have r2 : δ ^ 250 ≤ δ ^ 4 / 2 := by
    have e : δ ^ 250 = δ ^ 4 * δ ^ 246 := by rw [← pow_add]
    have h1 : δ ^ 246 ≤ δ := pow_le_of_le_one hδ0.le hδ1 (by norm_num)
    rw [e]
    have := mul_le_mul_of_nonneg_left (h1.trans hδ2) (pow_nonneg hδ0.le 4)
    linarith
  have r3 : δ ^ 250 ≤ δ ^ 40 / 4 := by
    have e : δ ^ 250 = δ ^ 40 * δ ^ 210 := by rw [← pow_add]
    have h1 : δ ^ 210 ≤ δ ^ 2 := pow_le_pow_of_le_one hδ0.le hδ1 (by norm_num)
    have h2 : δ ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hδ0.le hδ2 2
    rw [e]
    have := mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hδ0.le 40)
    linarith
  have r4 : δ⁻¹ ^ 5 * δ ^ 24 ≤ 1 := by
    have e : δ ^ 24 = δ ^ 5 * δ ^ 19 := by rw [← pow_add]
    rw [e, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hδ0.ne', one_pow, one_mul]
    exact pow_le_one₀ hδ0.le hδ1
  have r5 : δ ^ 250 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have r6 : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0.le hδ1
  have p250 : 0 ≤ δ ^ 250 := pow_nonneg hδ0.le _
  have p40 : 0 ≤ δ ^ 40 := pow_nonneg hδ0.le _
  have p30 : 0 ≤ δ ^ 30 := pow_nonneg hδ0.le _
  have p24 : 0 ≤ δ ^ 24 := pow_nonneg hδ0.le _
  have p20 : 0 ≤ δ ^ 20 := pow_nonneg hδ0.le _
  have p4 : 0 ≤ δ ^ 4 := pow_nonneg hδ0.le _
  have pinv : 0 ≤ δ⁻¹ ^ 5 := by positivity
  generalize δ ^ 250 = P250 at *
  generalize δ ^ 40 = P40 at *
  generalize δ ^ 30 = P30 at *
  generalize δ ^ 24 = P24 at *
  generalize δ ^ 20 = P20 at *
  generalize δ ^ 4 = P4 at *
  generalize δ⁻¹ ^ 5 = Q5 at *
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = δ * n := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = n * P24 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = logb 2 (1 / δ) := ⟨_, rfl⟩
  rw [← hL] at hL2 hLZ em ⊢
  rw [← hX] at hY48 hZ48 hexp hJ esc esX ⊢
  rw [← hY] at hY48 h30 hY16 h250 et eh
  have hL0 : 0 ≤ L := by
    by_contra h0; push Not at h0
    have : Cm * L < 0 := mul_neg_of_pos_of_neg hCm h0
    linarith
  have hY0 : 0 ≤ Y := by linarith
  -- the floors and ceilings
  have hm1 : Cm * L ≤ m := by rw [em]; exact Nat.le_ceil _
  have hm2 : (m : ℝ) < Cm * L + 1 := by rw [em]; exact Nat.ceil_lt_add_one (by positivity)
  have ht1 : (t : ℝ) ≤ Y := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ Y / 2)
    rw [et]; push_cast; linarith
  have ht2 : Y - 2 ≤ t := by
    have := Nat.lt_floor_add_one (Y / 2)
    rw [et]; push_cast; linarith
  have hh1 : (h : ℝ) ≤ Y / 4 := by rw [eh]; exact Nat.floor_le (by positivity)
  have hh2 : Y / 4 - 1 ≤ h := by
    have := Nat.lt_floor_add_one (Y / 4); rw [eh]; linarith
  have ha1 : (a : ℝ) ≤ P250 * n + 1 + m := by
    have := Nat.ceil_lt_add_one (mul_nonneg p250 hnpos.le : (0 : ℝ) ≤ P250 * n)
    rw [ea]; push_cast; linarith
  have ha2 : P250 * n + m ≤ a := by
    have := Nat.le_ceil (P250 * n)
    rw [ea]; push_cast; linarith
  have hsX0 : (2 : ℝ) ^ ((n : ℝ) - X / 2) ≤ (sX : ℝ) := by rw [esX]; exact Nat.le_ceil _
  have hsc0 : (sc : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - X / 2) := by rw [esc]; exact Nat.floor_le (by positivity)
  have hsc1 : (2 : ℝ) ^ ((n : ℝ) - X / 2) - 1 < sc := by rw [esc]; exact Nat.sub_one_lt_floor _
  have hsF : (sF : ℝ) ≤ 2 * P40 * D := by rw [esF]; exact Nat.floor_le (by positivity)
  have hsF₀ : P40 * D / 2 ≤ (sF₀ : ℝ) := by rw [esF₀]; exact Nat.le_ceil _
  clear em et eh ea esX esc esF esF₀
  -- `m`
  have hm22 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := hL2.trans hm1
    exact_mod_cast this
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm22
  have hmZ : (m : ℝ) + 1 ≤ δ⁻¹ := by linarith
  have hXn : X ≤ n := by
    have : δ * n ≤ 1 * n := mul_le_mul_of_nonneg_right hδ1 hnpos.le
    linarith
  have hmt : (m : ℝ) + t ≤ X / 24 := by linarith
  have hmtn : m + t ≤ n := by
    have : ((m + t : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  -- `D`, `d`
  have hDr : (D : ℝ) = n - m - t := by
    rw [eD, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  have hdr : ((n - m : ℕ) : ℝ) ≤ n := by exact_mod_cast (Nat.sub_le n m)
  have hDn : (n : ℝ) / 2 ≤ D := by rw [hDr]; linarith
  have hnD : n - D = m + t := by omega
  have hn1D : n - 1 - D = m + t - 1 := by omega
  have h2n : (2 : ℝ) ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add]; congr 1; omega
  -- `h`
  have hhpos : (0 : ℝ) < h := by linarith
  have hh0 : 0 < h := by exact_mod_cast hhpos
  have hh2t : 2 * h + 1 ≤ t := by
    have : ((2 * h + 1 : ℕ) : ℝ) ≤ t := by push_cast; linarith
    exact_mod_cast this
  -- powers of `δ`
  have hinv5 : Q5 * (h : ℝ) ≤ n / 4 := by
    have h1 : Q5 * (h : ℝ) ≤ Q5 * (n * P24 / 4) :=
      mul_le_mul_of_nonneg_left (by rw [← hY]; exact hh1) pinv
    have h2 : Q5 * (n * P24 / 4) = (Q5 * P24) * n / 4 := by ring
    have h3 : (Q5 * P24) * n ≤ 1 * n := mul_le_mul_of_nonneg_right r4 hnpos.le
    linarith
  have hKh : Q5 / n ≤ ((1 : ℕ) : ℝ) / h := by
    rw [Nat.cast_one, div_le_div_iff₀ hnpos hhpos]; linarith
  have hu0 : 0 < u := by linarith
  have hdemu : u ≤ dem := by
    have : u * 1 ≤ u * (1 + P4) := mul_le_mul_of_nonneg_left (by linarith) hu0.le
    linarith
  have hdem0 : 0 < dem := by linarith
  have hκ2 : ∀ w : ℝ, 1 / 2 ≤ w → κ / w ≤ 1 / (h : ℝ) := by
    intro w hw
    have hw0 : 0 < w := by linarith
    rw [div_le_iff₀ hw0]
    have hpos : 0 ≤ 1 / (h : ℝ) := by positivity
    have : Q5 / n ≤ 1 / (h : ℝ) / 2 := by
      rw [div_div, div_le_div_iff₀ hnpos (by positivity)]; linarith
    calc κ ≤ Q5 / n := hκ
      _ ≤ 1 / (h : ℝ) / 2 := this
      _ = 1 / (h : ℝ) * (1 / 2) := by ring
      _ ≤ 1 / (h : ℝ) * w := mul_le_mul_of_nonneg_left hw hpos
  -- `a`
  have hY250 : P250 * n ≤ Y / 16 := by linarith
  have ha : (a : ℝ) ≤ X / 16 := by linarith
  -- the exponential sizes
  have hNB : (n : ℝ) ≤ (n : ℝ) ^ (B₀ + 1) := by
    calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (B₀ + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hNB0 : (n : ℝ) ^ B₀ ≤ (n : ℝ) ^ (B₀ + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hNBp : (0 : ℝ) < (n : ℝ) ^ B₀ := Real.rpow_pos_of_pos hnpos _
  have hNB2 : 4 * (n : ℝ) ^ B₀ ≤ (n : ℝ) ^ (B₀ + 2) := by
    rw [Real.rpow_add hnpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hβ0 : 0 ≤ 256 / β' := by positivity
  have hE1 : 4000 * (n : ℝ) ≤ (2 : ℝ) ^ (X / 8) := by
    have h1 : 4000 * (n : ℝ) ≤ 4000 * (n : ℝ) ^ (B₀ + 1) := by linarith
    have h2 : 4000 * (n : ℝ) ^ (B₀ + 1) ≤ (4000 + 256 / β') * (n : ℝ) ^ (B₀ + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hE2 : (256 / β') * (n : ℝ) ^ B₀ ≤ (2 : ℝ) ^ (X / 8) := by
    have h1 : (256 / β') * (n : ℝ) ^ B₀ ≤ (256 / β') * (n : ℝ) ^ (B₀ + 1) :=
      mul_le_mul_of_nonneg_left hNB0 hβ0
    have h2 : (256 / β') * (n : ℝ) ^ (B₀ + 1) ≤ (4000 + 256 / β') * (n : ℝ) ^ (B₀ + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hE3 : 4000 * (n : ℝ) ^ B₀ ≤ (2 : ℝ) ^ (X / 8) := by
    have h1 : 4000 * (n : ℝ) ^ B₀ ≤ 4000 * (n : ℝ) ^ (B₀ + 1) := by linarith
    have h2 : 4000 * (n : ℝ) ^ (B₀ + 1) ≤ (4000 + 256 / β') * (n : ℝ) ^ (B₀ + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hX8 : (2 : ℝ) ^ (X / 8) ≤ 2 ^ X := two_rpow_mono (by linarith)
  have hX82 : (2 : ℝ) ^ (X / 8) ≤ 2 ^ (X / 2) := two_rpow_mono (by linarith)
  have hpN : (2 : ℝ) ^ (n : ℝ) = (2 : ℝ) ^ n := Real.rpow_natCast _ _
  have hJ2 : (Jmax : ℝ) * 2 ^ X ≤ (n : ℝ) ^ B₀ * 2 ^ n := by
    have e : (2 : ℝ) ^ ((n : ℝ) - X) * 2 ^ X = 2 ^ n := by
      rw [← Real.rpow_add (by norm_num), ← hpN]; congr 1; ring
    calc (Jmax : ℝ) * 2 ^ X ≤ (n : ℝ) ^ B₀ * 2 ^ ((n : ℝ) - X) * 2 ^ X :=
          mul_le_mul_of_nonneg_right hJ (by positivity)
      _ = (n : ℝ) ^ B₀ * 2 ^ n := by rw [mul_assoc, e]
  have hp2 : (0 : ℝ) < 2 ^ ((n : ℝ) - X) := by positivity
  have hJB : 2 * (Jmax : ℝ) ≤ (n : ℝ) ^ (B₀ + 2) * 2 ^ ((n : ℝ) - X) := by
    have h1 : 2 * (Jmax : ℝ) ≤ 2 * ((n : ℝ) ^ B₀ * 2 ^ ((n : ℝ) - X)) := by linarith
    have h2 : 2 * ((n : ℝ) ^ B₀ * 2 ^ ((n : ℝ) - X)) ≤ (n : ℝ) ^ (B₀ + 2) * 2 ^ ((n : ℝ) - X) := by
      have := mul_le_mul_of_nonneg_right hNB2 hp2.le
      nlinarith
    linarith
  have hηnN : (n : ℝ) ^ (B₀ + 2) * 2 ^ (-X) * 2 ^ n = (n : ℝ) ^ (B₀ + 2) * 2 ^ ((n : ℝ) - X) := by
    rw [mul_assoc, ← hpN, ← Real.rpow_add (by norm_num)]; congr 2; ring
  have hηn3 : 2 * (Jmax : ℝ) ≤ (n : ℝ) ^ (B₀ + 2) * 2 ^ (-X) * 2 ^ n := by rw [hηnN]; exact hJB
  have hηn8 : 2 * (Jmax : ℝ) ≤ (n : ℝ) ^ (B₀ + 2) * 2 ^ (-X) * 2 ^ (n - 1) := by
    have e : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : 4 * (Jmax : ℝ) ≤ (n : ℝ) ^ (B₀ + 2) * 2 ^ (-X) * 2 ^ n := by
      rw [hηnN]
      have h1 : 4 * (Jmax : ℝ) ≤ 4 * ((n : ℝ) ^ B₀ * 2 ^ ((n : ℝ) - X)) := by linarith
      have h2 := mul_le_mul_of_nonneg_right hNB2 hp2.le
      nlinarith
    rw [e] at h4
    linarith
  -- the source sets and the reserve cut size
  have hsX : (2 : ℝ) ^ ((n : ℝ) - X / 2) ≤ (sX : ℝ) := hsX0
  have hsc : (sc : ℝ) ≤ 2 ^ ((n : ℝ) - X / 3) := hsc0.trans (two_rpow_mono (by linarith))
  have hsize : (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ (n - D) ≤ (sX : ℝ) := by
    rw [hnD, two_rpow_mul_pow]
    refine le_trans (two_rpow_mono ?_) hsX
    push_cast; linarith
  have hUb : (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ t ≤ 2 ^ ((n : ℝ) - X / 2) := by
    rw [two_rpow_mul_pow]; exact two_rpow_mono (by linarith)
  have hsc2 : 2 * ((n - m : ℕ) : ℝ) * ((2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ t) ≤ (sc : ℝ) := by
    rw [two_rpow_mul_pow]
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4 + t) := ⟨_, rfl⟩
    rw [← hA]
    have hA1 : 1 ≤ A := by rw [hA]; exact Real.one_le_rpow (by norm_num) (by linarith)
    have e : (2 : ℝ) ^ ((n : ℝ) - X / 2) = A * 2 ^ (X / 4 - t) := by
      rw [hA, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have h8 : (2 : ℝ) ^ (X / 8) ≤ 2 ^ (X / 4 - t) := two_rpow_mono (by linarith)
    have hbig : 2 * (n : ℝ) + 2 ≤ (2 : ℝ) ^ (X / 4 - t) := by linarith
    have hfl := hsc1
    have h3 : 2 * ((n - m : ℕ) : ℝ) * A + 1 ≤ (2 : ℝ) ^ ((n : ℝ) - X / 2) := by
      rw [e]
      have h5 : (2 * (n : ℝ) + 2) * A ≤ (2 : ℝ) ^ (X / 4 - t) * A :=
        mul_le_mul_of_nonneg_right hbig (by linarith)
      have h6 : 2 * ((n - m : ℕ) : ℝ) * A ≤ 2 * (n : ℝ) * A := by
        have := mul_le_mul_of_nonneg_right hdr (by linarith : (0 : ℝ) ≤ A)
        linarith
      nlinarith
    linarith
  -- the clock constants
  have huε : u / dem ≤ 1 - P250 := by
    rw [div_le_iff₀ hdem0]
    have h0 : P250 * P4 ≤ P250 := by
      have := mul_le_mul_of_nonneg_left r6 p250; linarith
    have h1 : 1 ≤ (1 - P250) * (1 + P4) := by nlinarith
    have h2 : u * (1 + P4) * (1 - P250) ≤ dem * (1 - P250) :=
      mul_le_mul_of_nonneg_right hud (by linarith)
    have h3 : u * 1 ≤ u * ((1 - P250) * (1 + P4)) := mul_le_mul_of_nonneg_left h1 hu0.le
    nlinarith
  have hηc0 : (0 : ℝ) < 1 / (h : ℝ) := by positivity
  have hηcn : 1 / (h : ℝ) * n * P250 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hhpos]
    linarith
  have hg : P250 * n ≤ (sF₀ : ℝ) := by
    have h1 := hsF₀
    have h2 : P250 * n ≤ P40 * D / 2 := by
      have h3 : P250 * n ≤ P40 / 4 * n := mul_le_mul_of_nonneg_right r3 hnpos.le
      have h4 : P40 * ((n : ℝ) / 4) ≤ P40 * ((D : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) p40
      have e1 : P40 / 4 * n = P40 * ((n : ℝ) / 4) := by ring
      have e2 : P40 * D / 2 = P40 * ((D : ℝ) / 2) := by ring
      rw [e1] at h3; rw [e2]; linarith
    linarith
  have hsurv0 : P250 * ((n - m : ℕ) : ℝ) + m ≤ min (a : ℝ) (a : ℝ) := by
    rw [min_self]
    have : P250 * ((n - m : ℕ) : ℝ) ≤ P250 * n := mul_le_mul_of_nonneg_left hdr p250
    linarith
  have hpr : 32 * (lamO * 2 ^ n + 2 * Jmax) ≤ β' * 2 ^ (n - m) * 2 ^ m := by
    rw [mul_assoc, ← h2n]
    have hn2 : (0 : ℝ) < 2 ^ n := by positivity
    have h1 : 32 * (lamO * 2 ^ n) ≤ β' / 2 * 2 ^ n := by nlinarith
    have h3 : (256 / β') * (n : ℝ) ^ B₀ ≤ 2 ^ X := hE2.trans hX8
    have h4 : (Jmax : ℝ) * ((256 / β') * (n : ℝ) ^ B₀) ≤ (n : ℝ) ^ B₀ * 2 ^ n :=
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans hJ2
    have h5 : (Jmax : ℝ) * (256 / β') ≤ 2 ^ n := by
      have h6 : (Jmax : ℝ) * (256 / β') * (n : ℝ) ^ B₀ ≤ 2 ^ n * (n : ℝ) ^ B₀ := by linarith
      exact le_of_mul_le_mul_right h6 hNBp
    have h7 : 256 * (Jmax : ℝ) ≤ β' * 2 ^ n := by
      have e : (Jmax : ℝ) * (256 / β') = 256 * Jmax / β' := by ring
      rw [e, div_le_iff₀ hβ] at h5
      linarith
    linarith
  have havn0 : 8 * ((m : ℝ) + 1) * ((2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ t * 2 ^ m) +
      (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ t + 4 * Jmax / 2 ^ m < 2 ^ (n - m) / 100 := by
    have hm0 : (0 : ℝ) < 2 ^ m := by positivity
    have hd2 : (2 : ℝ) ^ (n - m) = 2 ^ n / 2 ^ m := by rw [h2n]; field_simp
    rw [hd2]
    obtain ⟨Q, hQd⟩ : ∃ Q : ℝ, Q = (2 : ℝ) ^ ((n : ℝ) - X / 2) := ⟨_, rfl⟩
    obtain ⟨P, hPd⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ t * 2 ^ m := ⟨_, rfl⟩
    have hQ : P * 2 ^ m ≤ Q := by
      rw [hPd, hQd, two_rpow_mul_pow, two_rpow_mul_pow, two_rpow_mul_pow]
      exact two_rpow_mono (by linarith)
    have hP0 : 0 ≤ P := by rw [hPd]; positivity
    have hQ2 : P ≤ Q := le_trans (le_mul_of_one_le_right hP0 (one_le_pow₀ (by norm_num))) hQ
    have hT2 : (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ t * 2 ^ m ≤ Q := by rw [← hPd]; exact hQ2
    have hnQ : Q * 2 ^ (X / 2) = 2 ^ n := by
      rw [hQd, ← hpN, ← Real.rpow_add (by norm_num)]; congr 1; ring
    have hQ0 : 0 ≤ Q := by rw [hQd]; positivity
    have hQn : 4000 * (n : ℝ) * Q ≤ 2 ^ n := by
      rw [← hnQ]
      have : 4000 * (n : ℝ) ≤ 2 ^ (X / 2) := hE1.trans hX82
      calc 4000 * (n : ℝ) * Q = Q * (4000 * n) := by ring
        _ ≤ Q * 2 ^ (X / 2) := mul_le_mul_of_nonneg_left this hQ0
    have hJn : 4000 * (Jmax : ℝ) ≤ 2 ^ n := by
      have h3 : 4000 * (n : ℝ) ^ B₀ ≤ 2 ^ X := hE3.trans hX8
      have h4 : (Jmax : ℝ) * (4000 * (n : ℝ) ^ B₀) ≤ (n : ℝ) ^ B₀ * 2 ^ n :=
        (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans hJ2
      have h6 : (4000 * (Jmax : ℝ)) * (n : ℝ) ^ B₀ ≤ 2 ^ n * (n : ℝ) ^ B₀ := by linarith
      exact le_of_mul_le_mul_right h6 hNBp
    have hmN : (m : ℝ) + 1 ≤ n := by linarith
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ hm0]
    have hT1 : 8 * ((m : ℝ) + 1) * P * 2 ^ m ≤ 8 * (n : ℝ) * Q := by
      have h1 := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 8 * ((m : ℝ) + 1))
      have h2 : 8 * ((m : ℝ) + 1) * Q ≤ 8 * (n : ℝ) * Q :=
        mul_le_mul_of_nonneg_right (by linarith) hQ0
      calc 8 * ((m : ℝ) + 1) * P * 2 ^ m = 8 * ((m : ℝ) + 1) * (P * 2 ^ m) := by ring
        _ ≤ _ := h1
        _ ≤ _ := h2
    have hT3 : 4 * (Jmax : ℝ) / 2 ^ m * 2 ^ m = 4 * Jmax := by field_simp
    have hNQ : Q ≤ (n : ℝ) * Q := le_mul_of_one_le_left hQ0 (by linarith)
    rw [← hPd]
    have hP2 : (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ t * 2 ^ m = P := hPd.symm
    have e1 : (8 * ((m : ℝ) + 1) * P + (2 : ℝ) ^ ((n : ℝ) - 3 * X / 4) * 2 ^ t +
        4 * Jmax / 2 ^ m) * 100 * 2 ^ m =
        100 * (8 * ((m : ℝ) + 1) * P * 2 ^ m + P + 4 * (Jmax : ℝ) / 2 ^ m * 2 ^ m) := by
      rw [← hP2]; ring
    rw [e1, hT3]
    have := pow_pos (by norm_num : (0 : ℝ) < 2) n
    linarith
  have hTc3 : (n : ℝ) * P30 ≤ ((n - D : ℕ) : ℝ) := by
    rw [hnD]; push_cast; linarith
  have hTc8 : (n : ℝ) * P30 ≤ ((n - 1 - D : ℕ) : ℝ) := by
    rw [hn1D, Nat.cast_sub (by omega)]; push_cast; linarith
  have hηr' : ηr ≤ ((m : ℝ) + 1) * 2 * P40 := by
    have : (6 : ℝ) ≤ ((m : ℝ) + 1) * 2 := by linarith
    have := mul_le_mul_of_nonneg_right this p40
    linarith
  have ht20 : (t : ℝ) ≤ n * P20 := by
    have : (n : ℝ) * P24 ≤ n * P20 := mul_le_mul_of_nonneg_left r1 hnpos.le
    linarith
  refine ⟨by omega, by omega, ht20, hmZ, hsF, hTc3, hTc8, hJB, hsX, hηn3, hηn8, hηr', hh0,
    by rw [hnD]; omega, by rw [hn1D]; omega, hKh, hu0, by rw [Nat.cast_one]; exact hκ2 u hu, ha, hsc,
    hsize, hκ2 dem (hu.trans hdemu), huε, hηc0, hηcn, hg, r5, hm1, hm2.le, hm22,
    hUb, hsc2, hsurv0, hpr, havn0⟩

set_option maxHeartbeats 8000000 in
open Classical in
/-- **A finish-ready forest in the regime.** -/
theorem finishReady_regime (hBB : BonamiBeckner) (hHax : HaxellIT) {β' C : ℝ} (hβ : 0 < β')
    (hC : 0 < C) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Cm : ℝ, 0 < Cm ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (M : (cubeGraph n).Subgraph) (j : Fin n) (Jmax : ℕ) (ηr dem u κ lamO : ℝ),
    M.IsMatching →
    SurvReady M j (rxD ε Cm n) (rxt ε n) (rxsF₀ ε Cm n) (rxsF ε Cm n) (rxa ε Cm n) (rxsc ε n) Jmax
      (rxsX ε n) ηr dem u κ lamO →
    ((∀ (i : Fin n) (c : Bool),
        (((phaseSet i c).filter fun x => M.Adj x (flip i x)).card : ℝ) ≤ 99 / 100 * (2 ^ n / 4)) ∨
      ∃ c₀ : Bool, 99 / 100 * ((2 : ℝ) ^ n / 4) <
        (((phaseSet j c₀).filter fun x => M.Adj x (flip j x)).card : ℝ)) →
    (Jmax : ℝ) ≤ (n : ℝ) ^ B₀ * 2 ^ ((n : ℝ) - rxδ ε n * n) →
    ηr ≤ 6 * rxδ ε n ^ 40 → lamO ≤ β' / 64 →
    1 / 2 ≤ u → u * (1 + rxδ ε n ^ 4) ≤ dem → κ ≤ (rxδ ε n)⁻¹ ^ 5 / n →
    FinishReady β' C n M := by
  obtain ⟨Cm₃, hCm₃, H3⟩ := finishReady_of_survReady_num hBB hHax 250 (by norm_num) hβ hC
    (B := B₀ + 2) (by linarith)
  obtain ⟨Cm₈, hCm₈, H8⟩ := finishReady_of_survReady_weak_num hBB hHax 250 (by norm_num) hβ hC
    (B := B₀ + 2) (by linarith)
  obtain ⟨Cm, hCmd⟩ : ∃ Cm : ℝ, Cm = max Cm₃ Cm₈ := ⟨_, rfl⟩
  have hCm : 0 < Cm := by rw [hCmd]; exact lt_of_lt_of_le hCm₃ (le_max_left _ _)
  obtain ⟨ε₃, hε₃, H3⟩ := H3 Cm (by rw [hCmd]; exact le_max_left _ _)
  obtain ⟨ε₈, hε₈, H8⟩ := H8 Cm (by rw [hCmd]; exact le_max_right _ _)
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = min (min ε₃ ε₈) (1 / 100) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεd]; exact lt_min (lt_min hε₃ hε₈) (by norm_num)
  have hε1 : ε ≤ 1 / 100 := by rw [hεd]; exact min_le_right _ _
  obtain ⟨n₃, H3⟩ := H3 ε hε0 (by rw [hεd]; exact (min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨n₈, H8⟩ := H8 ε hε0 (by rw [hεd]; exact (min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨nB, HB⟩ := regime_base hε0 hε1 hCm hB₀ (K₀ := 4000 + 256 / β') (by positivity)
  refine ⟨ε, hε0, Cm, hCm, max (max n₃ n₈) nB, ?_⟩
  intro n hn M j Jmax ηr dem u κ lamO hM hSR hax hJ hηr hlam hu hud hκ
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn₃, hn₈⟩, hnB⟩ := hn
  obtain ⟨hδ0, hδ2, hL2, hLZ, hY48, hZ48, hX48, h30, hY16, h250, hexp, hN2⟩ := HB n hnB
  have hδε : rxδ ε n = (n : ℝ) ^ (-ε) := rfl
  obtain ⟨hd, hmd, ht20, hmZ, hsF, hTc3, hTc8, hJB, hsX, hηn3, hηn8, hηr', hh0, hh3, hh8, hKh, hu0,
    hκu, ha, hsc, hsize, hκη, huε, hηc0, hηcn, hg, hδ1, hm1, hm2, hm22, hUb, hsc2, hsurv0, hpr,
    havn0⟩ := regime_facts (n := n) (m := rxm ε Cm n) (t := rxt ε n) (D := rxD ε Cm n)
    (h := rxh ε n) (a := rxa ε Cm n) (sF := rxsF ε Cm n) (sF₀ := rxsF₀ ε Cm n) (sc := rxsc ε n)
    (sX := rxsX ε n) (δ := rxδ ε n) hCm hB₀ hβ hδ0 hδ2 hL2 hLZ hY48 hZ48 hX48 h30 hY16 h250 hexp hN2
    rfl rfl rfl rfl rfl rfl rfl rfl rfl hJ hηr hlam hu hud hκ
  rcases hax with hnw | ⟨c₀, hw⟩
  · exact H3 n hn₃ (rxδ ε n) hδε M j (rxD ε Cm n) (rxt ε n) (n - rxm ε Cm n) (rxm ε Cm n)
      (rxsF₀ ε Cm n) (rxsF ε Cm n) (rxa ε Cm n) (rxsc ε n) Jmax (rxsX ε n) ηr dem u κ lamO hM hSR hd
      hmd hnw (rxh ε n) 1 (rxa ε Cm n) (rxδ ε n ^ 4) ((n : ℝ) ^ (B₀ + 2) * 2 ^ (-(rxδ ε n * n))) ht20 hmZ hsF hTc3 hJB hsX le_rfl hηn3 le_rfl
      hηr' hh0 hh3 hKh hu0 hud hκu ha hsc hsize (1 / (rxh ε n : ℝ)) (rxδ ε n ^ 250) (rxδ ε n ^ 250)
      (by rw [Nat.cast_one]) hκη huε (by positivity) hηc0 hηcn le_rfl hg le_rfl hδ1 hm1 hm2 hm22 hUb
      hsc2 hsurv0 hpr havn0
  · exact H8 n hn₈ (rxδ ε n) hδε M j (rxD ε Cm n) (rxt ε n) (n - rxm ε Cm n) (rxm ε Cm n)
      (rxsF₀ ε Cm n) (rxsF ε Cm n) (rxa ε Cm n) (rxsc ε n) Jmax (rxsX ε n) ηr dem u κ lamO hM hSR hd
      hmd c₀ hw (rxh ε n) 1 (rxa ε Cm n) (rxδ ε n ^ 4) ((n : ℝ) ^ (B₀ + 2) * 2 ^ (-(rxδ ε n * n))) ht20 hmZ hsF hTc8 hJB hsX le_rfl hηn8 le_rfl
      hηr' hh0 hh8 hKh hu0 hud hκu ha hsc hsize (1 / (rxh ε n : ℝ)) (rxδ ε n ^ 250) (rxδ ε n ^ 250)
      (by rw [Nat.cast_one]) hκη huε (by positivity) hηc0 hηcn le_rfl hg le_rfl hδ1 hm1 hm2 hm22 hUb
      hsc2 hsurv0 hpr havn0

end X1362
