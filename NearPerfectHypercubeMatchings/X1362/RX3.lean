import X1362.RX2

/-!
# The finish-side regime, part 3: re-quantification and the reserve expansion constant

**`finishReady_regime'`**: `finishReady_regime` with `Cm` chosen first and then any
`ε ∈ (0, ε₁]` (`ε₁ ≤ 1/250`). **`hbsc_regime`**: the expansion constant `b = rxa` of the regime
satisfies the flat-reserve condition `580 b ≤ ρ^6 (D - log₂(6 sc/ρ))`, `ρ = δ^40`, for all
large `n`, when `ε ≤ 1/250` (this needs `δ^241 n ≫ δ⁻¹`, i.e. `ε < 1/242`).
-/

namespace X1362

open Finset Real

set_option maxHeartbeats 8000000 in
open Classical in
/-- **A finish-ready forest in the regime**, with `Cm` chosen first and any `ε ∈ (0, ε₁]`. -/
theorem finishReady_regime' (hBB : BonamiBeckner) (hHax : HaxellIT) {β' C : ℝ} (hβ : 0 < β')
    (hC : 0 < C) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ Cm : ℝ, 0 < Cm ∧ ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 250 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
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
  refine ⟨Cm, hCm, min (min ε₃ ε₈) (1 / 250), lt_min (lt_min hε₃ hε₈) (by norm_num),
    min_le_right _ _, fun ε hε0 hεε => ?_⟩
  have hε1 : ε ≤ 1 / 100 := hεε.trans ((min_le_right _ _).trans (by norm_num))
  obtain ⟨n₃, H3⟩ := H3 ε hε0 (hεε.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨n₈, H8⟩ := H8 ε hε0 (hεε.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨nB, HB⟩ := regime_base hε0 hε1 hCm hB₀ (K₀ := 4000 + 256 / β') (by positivity)
  refine ⟨max (max n₃ n₈) nB, ?_⟩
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


set_option maxHeartbeats 4000000 in
/-- **The reserve expansion constant of the regime is compatible with the flat reserve**
(`580 b ≤ ρ^6 (D - log₂(6 sc/ρ))`, `ρ = δ^40`), for `ε ≤ 1/250`. -/
theorem hbsc_regime {ε Cm : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 250) (hCm : 0 < Cm) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      (rxa ε Cm n : ℝ) * 580 ≤ (rxδ ε n ^ 40) ^ 6 *
        ((rxD ε Cm n : ℝ) - Real.logb 2 (6 * rxsc ε n / rxδ ε n ^ 40)) := by
  obtain ⟨nB, HB⟩ := regime_base hε0 (by linarith) hCm (le_refl 0) (K₀ := 1) one_pos
  obtain ⟨N1, h1⟩ := eventually_rpow_mul_le (a := ε) (b := 1 - ε) (by linarith) 1000
  obtain ⟨N2, h2⟩ := eventually_rpow_mul_le (a := ε) (b := 1 - 241 * ε) (by linarith) 2900
  obtain ⟨N3, h3⟩ := eventually_rpow_ge hε0 4
  refine ⟨max (max nB N1) (max N2 N3), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨⟨hnB, hn1⟩, hn2, hn3⟩ := hn
  obtain ⟨hδ0, hδ2, hL2, hLZ, hY48, hZ48, hX48, -, hY16, -, -, hN2⟩ := HB n hnB
  have hnpos : (0 : ℝ) < n := by linarith
  have hδε : rxδ ε n = (n : ℝ) ^ (-ε) := rfl
  rw [← hδε] at hδ0 hδ2 hL2 hLZ hY48 hZ48 hX48 hY16
  have hδinv : (rxδ ε n)⁻¹ = (n : ℝ) ^ ε := by rw [hδε, Real.rpow_neg hnpos.le, inv_inv]
  have hX : rxδ ε n * n = (n : ℝ) ^ (1 - ε) := by
    rw [hδε]; have := delta_pow_mul (ε := ε) hnpos 1; simpa using this
  have h241 : rxδ ε n ^ 241 * n = (n : ℝ) ^ (1 - 241 * ε) := by
    exact_mod_cast delta_pow_mul (ε := ε) hnpos 241
  have F1 : 1000 * (rxδ ε n)⁻¹ ≤ rxδ ε n * n := by rw [hδinv, hX]; exact h1 n hn1
  have F2 : 2900 * (rxδ ε n)⁻¹ ≤ rxδ ε n ^ 241 * n := by rw [hδinv, h241]; exact h2 n hn2
  have F3 : 4 ≤ (rxδ ε n)⁻¹ := by rw [hδinv]; exact h3 n hn3
  -- the quantities
  have em : rxm ε Cm n = ⌈Cm * logb 2 (1 / rxδ ε n)⌉₊ := rfl
  have et : rxt ε n = 2 * ⌊(n : ℝ) * rxδ ε n ^ 24 / 2⌋₊ := rfl
  have eD : rxD ε Cm n = n - rxm ε Cm n - rxt ε n := rfl
  have ea : rxa ε Cm n = ⌈rxδ ε n ^ 250 * n⌉₊ + rxm ε Cm n := rfl
  have esc : rxsc ε n = ⌊(2 : ℝ) ^ ((n : ℝ) - rxδ ε n * n / 2)⌋₊ := rfl
  generalize rxm ε Cm n = m at *
  generalize rxt ε n = t at *
  generalize rxD ε Cm n = D at *
  generalize rxa ε Cm n = a at *
  generalize rxsc ε n = sc at *
  generalize rxδ ε n = δ at *
  have e250 : δ ^ 250 = δ ^ 241 * δ ^ 9 := by rw [← pow_add]
  have p250 : 0 ≤ δ ^ 250 := pow_nonneg hδ0.le 250
  generalize δ ^ 250 = P250 at *
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = logb 2 (1 / δ) := ⟨_, rfl⟩
  rw [← hL] at hL2 hLZ em
  obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = δ * n := ⟨_, rfl⟩
  rw [← hXd] at hY48 hZ48 hX48 esc F1
  have hδ1 : δ ≤ 1 := by linarith
  have hδ4 : δ ≤ 1 / 4 := by
    calc δ = (δ⁻¹)⁻¹ := (inv_inv δ).symm
      _ ≤ 4⁻¹ := inv_anti₀ (by norm_num) F3
      _ = 1 / 4 := by norm_num
  have hL0 : 0 ≤ L := by
    by_contra h0; push Not at h0
    have : Cm * L < 0 := mul_neg_of_pos_of_neg hCm h0
    linarith
  -- floors and ceilings
  have hm2 : (m : ℝ) < Cm * L + 1 := by rw [em]; exact Nat.ceil_lt_add_one (by positivity)
  have hmZ : (m : ℝ) + 1 ≤ δ⁻¹ := by linarith
  have ht1 : (t : ℝ) ≤ n * δ ^ 24 := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ n * δ ^ 24 / 2)
    rw [et]; push_cast; linarith
  have ha1 : (a : ℝ) ≤ P250 * n + 1 + m := by
    have := Nat.ceil_lt_add_one (mul_nonneg p250 hnpos.le : (0 : ℝ) ≤ P250 * n)
    rw [ea]; push_cast; linarith
  have hXn : X ≤ n := by
    have : δ * n ≤ 1 * n := mul_le_mul_of_nonneg_right hδ1 hnpos.le
    linarith
  have hsc0 : (sc : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - X / 2) := by rw [esc]; exact Nat.floor_le (by positivity)
  have hsc1 : 1 ≤ sc := by
    rw [esc]; apply Nat.le_floor
    push_cast
    exact Real.one_le_rpow (by norm_num) (by linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hmt : (m : ℝ) + t ≤ X / 24 := by linarith
  have hmtn : m + t ≤ n := by
    have : ((m + t : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hDr : (D : ℝ) = n - m - t := by
    rw [eD, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  clear em et ea esc eD
  -- the logarithm
  have hp40 : 0 < δ ^ 40 := by positivity
  have hscp : (0 : ℝ) < sc := by exact_mod_cast hsc1
  have hlog : logb 2 (6 * sc / δ ^ 40) ≤ 3 + ((n : ℝ) - X / 2) + 40 * L := by
    have hle : 6 * (sc : ℝ) / δ ^ 40 ≤ 6 * (2 : ℝ) ^ ((n : ℝ) - X / 2) * (1 / δ) ^ 40 := by
      rw [div_eq_mul_inv, one_div, inv_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hle
    have e : logb 2 (6 * (2 : ℝ) ^ ((n : ℝ) - X / 2) * (1 / δ) ^ 40) =
        logb 2 6 + ((n : ℝ) - X / 2) + 40 * L := by
      rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) (by positivity),
        Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow, hL]
      push_cast; ring
    have h6 : logb 2 6 ≤ 3 := by
      have : logb 2 (8 : ℝ) = 3 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
      rw [← this]; exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hL2δ : L ≤ 2 * δ⁻¹ := by
    have hx : 0 < 1 / δ := by positivity
    have h1 : Real.log (1 / δ) ≤ 1 / δ - 1 := Real.log_le_sub_one_of_pos hx
    have h2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    rw [hL, logb, div_le_iff₀ (by linarith), one_div]
    rw [one_div] at h1
    have h0 : 0 ≤ δ⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left h2.le h0
    linarith
  -- the powers of `δ`
  have hd9 : δ ^ 9 ≤ 1 / 100000 := by
    have : δ ^ 9 ≤ (1 / 4) ^ 9 := pow_le_pow_left₀ hδ0.le hδ4 9
    linarith [show ((1 : ℝ) / 4) ^ 9 = 1 / 262144 by norm_num]
  have e241 : δ ^ 241 = δ ^ 240 * δ := by rw [← pow_succ]
  have e6 : (δ ^ 40) ^ 6 = δ ^ 240 := by rw [← pow_mul]
  rw [e6]
  have p240 : 0 ≤ δ ^ 240 := by positivity
  have p241 : 0 ≤ δ ^ 241 := by positivity
  generalize δ ^ 241 = P241 at *
  generalize δ ^ 240 = P240 at *
  -- the main estimate
  have hG : 31 / 100 * X ≤ (D : ℝ) - logb 2 (6 * sc / δ ^ 40) := by
    rw [hDr]; linarith
  have hR : P240 * (31 / 100 * X) ≤ P240 * ((D : ℝ) - logb 2 (6 * sc / δ ^ 40)) :=
    mul_le_mul_of_nonneg_left hG p240
  have hXP : P240 * X = P241 * n := by rw [hXd, e241]; ring
  have h250' : P250 * n ≤ P241 * n / 100000 := by
    rw [e250]
    have := mul_le_mul_of_nonneg_left hd9 (mul_nonneg p241 hnpos.le)
    have e : P241 * δ ^ 9 * n = P241 * n * δ ^ 9 := by ring
    rw [e]; linarith
  have hfin : (a : ℝ) * 580 ≤ P240 * (31 / 100 * X) := by
    have : P240 * (31 / 100 * X) = 31 / 100 * (P241 * n) := by rw [← hXP]; ring
    rw [this]
    linarith
  linarith

end X1362
