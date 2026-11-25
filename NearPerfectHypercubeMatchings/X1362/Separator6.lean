import X1362.Separator5

/-!
# Lemma 8: the separator after dispersed edge removal

`packet-transport.md` l. 10–68 (`X1362-proof.md` l. 1003–1061).

**Lemma 8.** Fix `k ≥ 1`. There is `β > 0` such that the following holds in
dimension `d ≥ 1`. Remove edges of `Q_d` with at most `k` removed edges per
vertex and at most `β 2^d` endpoints of removed edges in each coordinate. If
`S, T, U` partition the vertices and no remaining edge joins `S` to `T`,
then `min(|S|, |T|) ≤ 2π √d |U|`.

The proof uses Bonami–Beckner (`BonamiBeckner`, published).

**Deviation.** The early and late parts are made small by choosing `τ` and
`β` directly. The early cutoff is `e^{2τ} - 1 = 1/(64k)`, and the late
exponent is `γ = 1 - 2/(1+e^τ)`. The `S`–`U` part uses the exact integral
`∫₀^∞ (e^{2t}-1)^{-1/2} dt = π/2`, as in the manuscript.
-/

namespace X1362

open Finset Real MeasureTheory intervalIntegral Filter Topology

variable {d : ℕ}

lemma integral_exp_quarter {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, exp (-t / 4) = 4 * (exp (-a / 4) - exp (-b / 4)) := by
  have hF : ∀ t, HasDerivAt (fun t => -4 * exp (-t / 4)) (exp (-t / 4)) t := by
    intro t
    have := ((hasDerivAt_id t).neg.div_const 4).exp.const_mul (-4)
    convert this using 1
    · funext t; simp
    · simp; ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
    ((by fun_prop : Continuous fun t : ℝ => exp (-t / 4)).intervalIntegrable _ _)]
  ring

set_option maxHeartbeats 1600000 in
/-- The `S`-side core of Lemma 8, for `|S| ≤ |T|`. -/
theorem separator_core (hBB : BonamiBeckner) (k : ℕ) (hk : 1 ≤ k) :
    ∃ β > 0, ∀ (d : ℕ) (S T U : Finset (Cube d)), (∀ x, x ∈ S ∨ x ∈ T ∨ x ∈ U) →
      Disjoint S T → Disjoint S U → Disjoint T U → S.card ≤ T.card →
      (∀ x ∈ S, (univ.filter fun i : Fin d => flip i x ∈ T).card ≤ k) →
      (∀ i : Fin d, ((S.filter fun x => flip i x ∈ T).card : ℝ) ≤ β * 2 ^ d) →
      (S.card : ℝ) ≤ 2 * π * √d * U.card := by
  classical
  -- the early cutoff
  set τ : ℝ := log (1 + 1 / (64 * k)) / 2 with hτ_def
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hτ : 0 < τ := by
    apply div_pos _ two_pos
    apply log_pos; have : 0 < 1 / (64 * (k : ℝ)) := by positivity
    linarith
  have hτe : exp (2 * τ) - 1 = 1 / (64 * k) := by
    rw [hτ_def, mul_div_cancel₀ _ two_ne_zero, exp_log (by positivity)]; ring
  set p : ℝ := 1 + exp τ
  have hp1 : 2 < p := by have := one_lt_exp_iff.mpr hτ; simp only [p]; linarith
  set γ : ℝ := 1 - 2 / p with hγ
  have hγ0 : 0 < γ := by
    rw [hγ, sub_pos, div_lt_one (by linarith)]; exact hp1
  -- the late threshold
  set c : ℝ := τ / (2048 * k)
  have hc : 0 < c := by positivity
  refine ⟨c ^ (1 / γ), rpow_pos_of_pos hc _, ?_⟩
  intro d S T U hcover hST hSU hTU hle hkx hdir
  set β := c ^ (1 / γ)
  have hβγ : β ^ γ = c := by
    rw [← rpow_mul hc.le, one_div_mul_cancel hγ0.ne', rpow_one]
  set W : ℝ := (2 : ℝ) ^ d
  have hW0 : 0 < W := by positivity
  set u : ℝ := S.card / W
  have hu0 : 0 ≤ u := by positivity
  -- `u ≤ 1/2`
  have hu2 : u ≤ 1 / 2 := by
    have h1 : S.card + T.card ≤ 2 ^ d := by
      rw [← card_union_of_disjoint hST, ← card_cube d]; exact card_le_univ _
    have h2 : (2 * S.card : ℝ) ≤ W := by
      simp only [W]; exact_mod_cast (by omega : 2 * S.card ≤ 2 ^ d)
    simp only [u]; rw [div_le_iff₀ hW0]; linarith
  -- the variance
  have hvar : u / 2 ≤ var (ind S) := by
    have : var (ind S) = u - u ^ 2 := by
      unfold var
      have h1 : expect (fun x => ind S x * ind S x) = expect (ind S) := by
        congr 1; funext x; unfold ind; split_ifs <;> simp
      rw [h1, expect_ind]
    rw [this]; nlinarith
  -- total removed `S`–`T` edges
  have htot : ∑ i : Fin d, ((S.filter fun x => flip i x ∈ T).card : ℝ) ≤ k * S.card := by
    have : ∑ i : Fin d, (S.filter fun x => flip i x ∈ T).card =
        ∑ x ∈ S, (univ.filter fun i : Fin d => flip i x ∈ T).card := by
      simp only [card_filter]; rw [sum_comm]
    have h2 : ∑ x ∈ S, (univ.filter fun i : Fin d => flip i x ∈ T).card ≤ ∑ x ∈ S, k :=
      sum_le_sum hkx
    rw [sum_const, smul_eq_mul] at h2
    exact_mod_cast (this ▸ h2).trans (le_of_eq (mul_comm _ _))
  set C : ℝ := √(2 * k * β ^ γ / τ)
  have hC : 4 * C ≤ 1 / 8 := by
    have : 2 * k * β ^ γ / τ = 1 / 1024 := by
      rw [hβγ]; simp only [c]; field_simp; ring
    simp only [C]; rw [this]
    have : √(1 / 1024 : ℝ) = 1 / 32 := by
      rw [show (1 / 1024 : ℝ) = (1 / 32) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; norm_num
  have hearly : √k * √(exp (2 * τ) - 1) = 1 / 8 := by
    rw [hτe, ← Real.sqrt_mul hk0.le]
    rw [show (k : ℝ) * (1 / (64 * k)) = (1 / 8) ^ 2 by field_simp; norm_num,
      Real.sqrt_sq (by norm_num)]
  -- the energy bound for each `R ≥ τ`
  have key : ∀ R, τ ≤ R → (1 - exp (-R)) * (u / 2) ≤ U.card * √d * (π / 2) / W + u / 4 := by
    intro R hR
    have hR0 : 0 ≤ R := hτ.le.trans hR
    have hE := integral_energy_ge (ind S) hR0
    have hgi0 := gfun_intervalIntegrable hτ.le
    have hgiR := gfun_intervalIntegrable hR0
    have hEi : ∀ a b, IntervalIntegrable (energy (ind S)) volume a b :=
      fun a b => (continuous_energy _).intervalIntegrable a b
    rw [← integral_add_adjacent_intervals (hEi 0 τ) (hEi τ R)] at hE
    -- early
    have hint1 : ∫ t in (0:ℝ)..τ, energy (ind S) t ≤
        ∫ t in (0:ℝ)..τ, (U.card * √d + S.card * √k) / W * gfun t := by
      apply integral_mono_on_of_le_Ioo hτ.le (hEi 0 τ) (hgi0.const_mul _)
      intro t ht
      have h1 := energy_le S T U hcover hST hSU hTU ht.1
      change W * energy (ind S) t ≤ _ at h1
      have h2 := stSum_le_early S T k hkx ht.1
      rw [div_mul_eq_mul_div, le_div_iff₀ hW0]
      nlinarith [gfun_nonneg t]
    -- late
    have hgτR : IntervalIntegrable gfun volume τ R :=
      (hgi0.symm.trans hgiR)
    have hexpi : IntervalIntegrable (fun t => S.card / W * C * exp (-t / 4)) volume τ R :=
      (by fun_prop : Continuous fun t : ℝ => S.card / W * C * exp (-t / 4)).intervalIntegrable _ _
    have hgi' : IntervalIntegrable (fun t => U.card * √d / W * gfun t) volume τ R :=
      hgτR.const_mul _
    have hint2 : ∫ t in τ..R, energy (ind S) t ≤
        ∫ t in τ..R, (U.card * √d / W * gfun t + S.card / W * C * exp (-t / 4)) := by
      apply integral_mono_on_of_le_Ioo hR (hEi τ R) (hgi'.add hexpi)
      intro t ht
      have ht0 : 0 < t := hτ.trans ht.1
      have h1 := energy_le S T U hcover hST hSU hTU ht0
      change W * energy (ind S) t ≤ _ at h1
      have h2 := stSum_le_late hBB S T k (rpow_pos_of_pos hc _).le hdir htot hτ ht.1.le
      have : energy (ind S) t ≤ (U.card * √d * gfun t + S.card * C * exp (-t / 4)) / W := by
        rw [le_div_iff₀ hW0]; linarith
      exact this.trans (le_of_eq (by ring))
    rw [intervalIntegral.integral_const_mul, integral_gfun hτ.le] at hint1
    rw [intervalIntegral.integral_add hgi' hexpi,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_exp_quarter hR] at hint2
    rw [← intervalIntegral.integral_interval_sub_left hgiR hgi0, integral_gfun hR0,
      integral_gfun hτ.le] at hint2
    -- combine
    have hG1 := Gfun_le_sqrt (R := τ)
    have hG2 := Gfun_lt R
    have hGτ : 0 ≤ Gfun τ := by rw [← integral_gfun hτ.le]; exact
      intervalIntegral.integral_nonneg hτ.le fun t _ => gfun_nonneg t
    have hexpb : 4 * (exp (-τ / 4) - exp (-R / 4)) ≤ 4 := by
      have := exp_pos (-R / 4); have := exp_le_one_iff.mpr (show -τ / 4 ≤ 0 by linarith)
      linarith
    have hvar' := mul_le_mul_of_nonneg_left hvar (show 0 ≤ 1 - exp (-R) by
      have := exp_le_one_iff.mpr (show -R ≤ 0 by linarith); linarith)
    have hUd : 0 ≤ U.card * √d / W := by positivity
    have hSC : 0 ≤ S.card / W * C := by positivity
    have hk' : S.card * √k / W * Gfun τ ≤ u / 8 := by
      have : √k * Gfun τ ≤ 1 / 8 := by
        rw [← hearly]; exact mul_le_mul_of_nonneg_left hG1 (Real.sqrt_nonneg _)
      simp only [u]
      rw [show (S.card : ℝ) * √k / W * Gfun τ = S.card / W * (√k * Gfun τ) by ring]
      nlinarith [div_nonneg (Nat.cast_nonneg S.card) hW0.le]
    have hl' : S.card / W * C * (4 * (exp (-τ / 4) - exp (-R / 4))) ≤ u / 8 := by
      have := mul_le_mul_of_nonneg_left hexpb hSC
      simp only [u]
      nlinarith [div_nonneg (Nat.cast_nonneg S.card) hW0.le]
    have hU' : U.card * √d / W * (Gfun R - Gfun τ) + (U.card * √d + S.card * √k) / W *
        Gfun τ = U.card * √d / W * Gfun R + S.card * √k / W * Gfun τ := by ring
    have hUR : U.card * √d / W * Gfun R ≤ U.card * √d * (π / 2) / W := by
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hW0.le
      exact mul_le_mul_of_nonneg_left hG2.le (by positivity)
    nlinarith
  -- let `R → ∞`
  have hlim : Tendsto (fun R => (1 - exp (-R)) * (u / 2)) atTop (𝓝 (u / 2)) := by
    have : Tendsto (fun R => 1 - exp (-R)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using this.mul_const (u / 2)
  have hfin : u / 2 ≤ U.card * √d * (π / 2) / W + u / 4 :=
    le_of_tendsto hlim (eventually_atTop.mpr ⟨τ, key⟩)
  simp only [u] at hfin
  have h4 := mul_le_mul_of_nonneg_left hfin (show 0 ≤ 4 * W by positivity)
  have e1 : 4 * W * (S.card / W / 2) = 2 * S.card := by field_simp; ring
  have e2 : 4 * W * (U.card * √d * (π / 2) / W + S.card / W / 4) =
      2 * π * √d * U.card + S.card := by field_simp; ring
  rw [e1, e2] at h4
  linarith

open Classical in
/-- **Lemma 8 (separator after dispersed edge removal)**
(`packet-transport.md` l. 10–19). `Rm` is the graph of removed edges. -/
theorem lemma8 (hBB : BonamiBeckner) (k : ℕ) (hk : 1 ≤ k) :
    ∃ β > 0, ∀ (d : ℕ), 1 ≤ d → ∀ Rm : SimpleGraph (Cube d), Rm ≤ cubeGraph d →
      (∀ x, (univ.filter fun i : Fin d => Rm.Adj x (flip i x)).card ≤ k) →
      (∀ i : Fin d, ((univ.filter fun x => Rm.Adj x (flip i x)).card : ℝ) ≤ β * 2 ^ d) →
      ∀ S T U : Finset (Cube d), (∀ x, x ∈ S ∨ x ∈ T ∨ x ∈ U) →
        Disjoint S T → Disjoint S U → Disjoint T U →
        (∀ x ∈ S, ∀ y ∈ T, (cubeGraph d).Adj x y → Rm.Adj x y) →
        (min S.card T.card : ℝ) ≤ 2 * π * √d * U.card := by
  classical
  obtain ⟨β, hβ, hcore⟩ := separator_core hBB k hk
  refine ⟨β, hβ, fun d _ Rm _ hdeg hdir S T U hcover hST hSU hTU hcut => ?_⟩
  -- the hypotheses of the core for an ordered pair
  have go : ∀ A B : Finset (Cube d), (∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ U) → Disjoint A B →
      Disjoint A U → Disjoint B U → A.card ≤ B.card →
      (∀ x ∈ A, ∀ y ∈ B, (cubeGraph d).Adj x y → Rm.Adj x y) →
      (A.card : ℝ) ≤ 2 * π * √d * U.card := by
    intro A B hc hAB hAU hBU hle hcut'
    apply hcore d A B U hc hAB hAU hBU hle
    · intro x hx
      refine (card_le_card fun i hi => ?_).trans (hdeg x)
      have := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _, hcut' x hx _ this (adj_flip i x)⟩
    · intro i
      refine le_trans ?_ (hdir i)
      exact_mod_cast card_le_card fun x hx =>
        mem_filter.mpr ⟨mem_univ _, hcut' x (mem_filter.mp hx).1 _ (mem_filter.mp hx).2
          (adj_flip i x)⟩
  rcases le_total S.card T.card with h | h
  · rw [min_eq_left (by exact_mod_cast h)]
    exact go S T hcover hST hSU hTU h hcut
  · rw [min_eq_right (by exact_mod_cast h)]
    exact go T S (fun x => by rcases hcover x with h | h | h <;> tauto) hST.symm hTU hSU h
      (fun x hx y hy hxy => (hcut y hy x hx hxy.symm).symm)

end X1362
