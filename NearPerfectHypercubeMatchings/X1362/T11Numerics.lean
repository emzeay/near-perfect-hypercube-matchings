import X1362.T11Cube

/-!
# The numerical conditions of Theorem 11

`guarded-pure-deletions.md` l. 113–120: "A large constant in
`m ≥ C(R + log(a+2))` pays each required inequality of the form
`p(a+1, m, R)(4/5)^m ≤ c` … It also gives `m ≥ 64R + 256`."

Every condition of `T11Num` follows from `64R + 256 ≤ M`, together with
`4^M · 10⁶ (a+1)² M³ ≤ 5^M` (`t11num_of_bounds`). The latter holds once `M`
is large and `log(a+2) ≤ M/20` (`big_pow_bound`). For the parameters after
coarsening, `R ≤ c_T (r+1)√(d+1)` (`R_bound`).
-/

namespace X1362

open Real Filter

/-- `10⁶ x³ ≤ e^{x/10}` eventually. -/
lemma exists_exp_dom : ∃ M₀ : ℝ, ∀ x ≥ M₀, 10 ^ 6 * x ^ 3 ≤ Real.exp (x / 10) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 10))
  have hev := h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10 ^ 9))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  refine ⟨max M₀ 0, fun x hx => ?_⟩
  have h1 := hM₀ x (le_trans (le_max_left _ _) hx)
  simp only [Function.comp, id] at h1
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  have he : 0 < Real.exp (x / 10) := Real.exp_pos _
  have h2 : (x / 10) ^ 3 * Real.exp (-(x / 10)) * Real.exp (x / 10) = (x / 10) ^ 3 := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have h3 : (x / 10) ^ 3 ≤ 1 / 10 ^ 9 * Real.exp (x / 10) := by
    rw [← h2]; exact mul_le_mul_of_nonneg_right h1.le he.le
  have : x ^ 3 = 1000 * (x / 10) ^ 3 := by ring
  rw [this]
  nlinarith

/-- **The exponential bound.** -/
theorem big_pow_bound : ∃ N₀ : ℕ, ∀ M a : ℕ, N₀ ≤ M → Real.log ((a : ℝ) + 2) ≤ M / 20 →
    4 ^ M * (10 ^ 6 * (a + 1) ^ 2 * M ^ 3) ≤ 5 ^ M := by
  obtain ⟨M₀, hM₀⟩ := exists_exp_dom
  refine ⟨⌈M₀⌉₊, fun M a hM hlog => ?_⟩
  have hMr : M₀ ≤ M := le_trans (Nat.le_ceil _) (by exact_mod_cast hM)
  have h1 := hM₀ M hMr
  have ha : ((a : ℝ) + 1) ^ 2 ≤ Real.exp (M / 10) := by
    have hpos : (0 : ℝ) < a + 2 := by positivity
    have : ((a : ℝ) + 2) ^ 2 = Real.exp (2 * Real.log (a + 2)) := by
      rw [show 2 * Real.log ((a : ℝ) + 2) = Real.log (a + 2) + Real.log (a + 2) by ring,
        Real.exp_add, Real.exp_log hpos]; ring
    calc ((a : ℝ) + 1) ^ 2 ≤ ((a : ℝ) + 2) ^ 2 := by gcongr; linarith
      _ = Real.exp (2 * Real.log (a + 2)) := this
      _ ≤ Real.exp (M / 10) := Real.exp_le_exp.mpr (by linarith)
  have h54 : Real.exp ((M : ℝ) / 5) ≤ (5 / 4 : ℝ) ^ M := by
    have hl : (1 : ℝ) / 5 ≤ Real.log (5 / 4) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at this ⊢; linarith
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4), ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
  have hreal : (4 : ℝ) ^ M * (10 ^ 6 * ((a : ℝ) + 1) ^ 2 * (M : ℝ) ^ 3) ≤ (5 : ℝ) ^ M := by
    have hexp : 10 ^ 6 * ((a : ℝ) + 1) ^ 2 * (M : ℝ) ^ 3 ≤ Real.exp ((M : ℝ) / 5) := by
      have : Real.exp ((M : ℝ) / 5) = Real.exp (M / 10) * Real.exp (M / 10) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      have hM3 : 0 ≤ (10 : ℝ) ^ 6 * (M : ℝ) ^ 3 := by positivity
      nlinarith [Real.exp_pos ((M : ℝ) / 10), sq_nonneg ((a : ℝ) + 1)]
    have h4 : (0 : ℝ) < 4 ^ M := by positivity
    calc (4 : ℝ) ^ M * (10 ^ 6 * ((a : ℝ) + 1) ^ 2 * (M : ℝ) ^ 3) ≤ 4 ^ M * (5 / 4) ^ M :=
          mul_le_mul_of_nonneg_left (hexp.trans h54) h4.le
      _ = 5 ^ M := by rw [← mul_pow]; norm_num
  exact_mod_cast hreal

lemma eight_mul_five_pow_le {M : ℕ} (hM : 5 ≤ M) : 8 * 5 ^ M ≤ 8 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    calc 8 * (5 ^ k * 5) = (8 * 5 ^ k) * 5 := by ring
      _ ≤ 8 ^ k * 5 := Nat.mul_le_mul_right _ ih
      _ ≤ 8 ^ k * 8 := Nat.mul_le_mul_left _ (by norm_num)

/-- The polynomial inequalities, in clean variables. -/
lemma poly_conds {a M R L r' : ℕ} (hM8 : 8 ≤ M) (hRM : R ≤ M) (hLR : L ≤ R) (hrR : r' ≤ R)
    (hX : 4 ^ M * (10 ^ 6 * (a + 1) ^ 2 * M ^ 3) ≤ 5 ^ M) :
    4 * M * (2 * R + 1 + 4 * a * (2 * R * (2 * M) + 1)) + (2 * R + 1 + 4 * a * (2 * R * (2 * M) + 1)) +
        2 * (2 * r') ≤ 2 ^ (M - 3) ∧
      2 * (4 * R + 2 * (4 * M * (2 * R + 1 + 4 * a * (2 * R * (2 * M) + 1)) * (2 * a)) +
        4 * (2 * (2 * a) + 1)) + 8 < 2 ^ (M - 3) ∧
      128 * (9 * (2 * (2 * r' + 2 * (4 * M * (2 * R + 1 + 4 * a * (2 * R * (2 * M) + 1)) * (2 * a))))
        + 144) * 4 ^ M ≤ 5 ^ M ∧
      41472 * L * 4 ^ M ≤ 5 ^ M := by
  generalize hX0 : 10 ^ 6 * (a + 1) ^ 2 * M ^ 3 = X at hX
  have hX2 : X ≤ 2 ^ (M - 3) := by
    have h8 := eight_mul_five_pow_le (M := M) (by omega)
    have e : (8 : ℕ) ^ M = 8 * 2 ^ (M - 3) * 4 ^ M := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul,
        ← pow_add, ← pow_add]
      congr 1; omega
    have h4 : 0 < 4 ^ M := by positivity
    have h5 : 8 * X * 4 ^ M ≤ 8 * 2 ^ (M - 3) * 4 ^ M := by
      calc 8 * X * 4 ^ M = 8 * (4 ^ M * X) := by ring
        _ ≤ 8 * 5 ^ M := Nat.mul_le_mul_left _ hX
        _ ≤ 8 ^ M := h8
        _ = _ := e
    have h6 := Nat.le_of_mul_le_mul_right h5 h4
    omega
  -- the basic monomial
  obtain ⟨Y, hY⟩ : ∃ Y, (a + 1) ^ 2 * M ^ 3 = Y := ⟨_, rfl⟩
  have hXY : X = 10 ^ 6 * Y := by rw [← hX0, ← hY]; ring
  have hM1 : 1 ≤ M := by omega
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hA : a + 1 ≤ (a + 1) ^ 2 := by nlinarith
  have hY1 : (a + 1) * M ^ 3 ≤ Y := by rw [← hY]; exact Nat.mul_le_mul_right _ hA
  have hY2 : M ≤ Y := by
    have : M ≤ (a + 1) * M ^ 3 := by nlinarith
    omega
  have hYa : a + 1 ≤ Y := by
    have : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ (by omega)
    have : a + 1 ≤ (a + 1) * M ^ 3 := by nlinarith
    omega
  generalize hG : 2 * R + 1 + 4 * a * (2 * R * (2 * M) + 1) = G
  have hG' : G ≤ 25 * (a + 1) * M ^ 2 := by
    rw [← hG]
    have h1 : 2 * R * (2 * M) + 1 ≤ 5 * M ^ 2 := by nlinarith
    have h2 : 4 * a * (2 * R * (2 * M) + 1) ≤ 4 * (a + 1) * (5 * M ^ 2) := Nat.mul_le_mul (by omega) h1
    have h3 : 2 * R + 1 ≤ 3 * M ^ 2 := by nlinarith
    have h4 : 3 * M ^ 2 ≤ 3 * ((a + 1) * M ^ 2) := by nlinarith
    nlinarith
  have hGM : 4 * M * G + G ≤ 125 * Y := by
    calc 4 * M * G + G = (4 * M + 1) * G := by ring
      _ ≤ (5 * M) * (25 * (a + 1) * M ^ 2) := Nat.mul_le_mul (by omega) hG'
      _ = 125 * ((a + 1) * M ^ 3) := by ring
      _ ≤ 125 * Y := Nat.mul_le_mul_left _ hY1
  generalize hT : 4 * M * G * (2 * a) = T
  have hT' : T ≤ 200 * Y := by
    rw [← hT, ← hY]
    calc 4 * M * G * (2 * a) = 8 * a * M * G := by ring
      _ ≤ 8 * (a + 1) * M * (25 * (a + 1) * M ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hG'
      _ = 200 * ((a + 1) ^ 2 * M ^ 3) := by ring
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have h1 : 128 * (9 * (2 * (2 * r' + 2 * T)) + 144) ≤ X := by omega
    calc 128 * (9 * (2 * (2 * r' + 2 * T)) + 144) * 4 ^ M ≤ X * 4 ^ M := Nat.mul_le_mul_right _ h1
      _ = 4 ^ M * X := by ring
      _ ≤ 5 ^ M := hX
  · have h1 : 41472 * L ≤ X := by omega
    calc 41472 * L * 4 ^ M ≤ X * 4 ^ M := Nat.mul_le_mul_right _ h1
      _ = 4 ^ M * X := by ring
      _ ≤ 5 ^ M := hX

/-- **The polynomial conditions.** -/
theorem t11num_of_bounds {d' M r' a : ℕ} (hM8 : 8 ≤ M)
    (hc1 : 64 * (r' + 9 * (2 * (⌈2 * Real.pi * √d' * ((2 * r' : ℕ) : ℝ)⌉₊ + 2 * r') +
      8 * (⌈2 * Real.pi * √d' * ((8 * r' : ℕ) : ℝ)⌉₊ + 8 * r')) + 8) + 256 ≤ M)
    (hX : 4 ^ M * (10 ^ 6 * (a + 1) ^ 2 * M ^ 3) ≤ 5 ^ M) :
    T11Num d' M r' a := by
  generalize hL : 2 * (⌈2 * Real.pi * √d' * ((2 * r' : ℕ) : ℝ)⌉₊ + 2 * r') +
      8 * (⌈2 * Real.pi * √d' * ((8 * r' : ℕ) : ℝ)⌉₊ + 8 * r') = L at hc1
  obtain ⟨h2, h3, h4, h5⟩ := poly_conds (a := a) (L := L) (r' := r') (R := r' + 9 * L + 8) hM8
    (by omega) (by omega) (by omega) hX
  unfold T11Num
  simp only
  rw [hL]
  exact ⟨hc1, h2, h3, h4, h5⟩

end X1362
