import X1362.SM2
import X1362.SZ2
import X1362.SN2
import X1362.SN3
import X1362.SM3

/-!
# Survivor master theorem, repaired global test

A copy of `survReady_main` (`X1362/SM3.lean`) with two changes in the sampler interface
(`X1362-proof.md` l. 2660–2687):
* the global phase test runs on the touched labels `globN'` only (`SN3`), so its seed count is
  bounded by `ng ≥ 4 (q smPb + 1)` instead of `2 · 2^d`;
* the global local-lemma condition is the product form `pg ≤ xg (1 - 2p)^Dg` (`SN2`);
* the reserve lower degree is `sF₀ ≤ ⌈ρD/2⌉₊` (`survReady_pack'`) instead of `sF₀ ≤ ρD/2`.
(**`survReady_main'`**). The `smPb` bound is the one of `SM3`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

open Classical in
/-- **Packaging the survivor output**, with `sF₀ ≤ ⌈ρ|Ob|/2⌉₊`. -/
theorem survReady_pack' {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (D t sF₀ sF b sc Jmax sX : ℕ) (ηr dem u κ lamO : ℝ)
    (Ob O : Finset (Fin (d + 1))) (hOO : Ob ⊆ O) (j₀ : Fin (d + 1 - O.card))
    (hObc : Ob.card = D) (hOc : O.card = D + t) (hj₀ : inO O j₀ = j)
    (hlight : ∀ i : Fin O.card, ((univ.filter fun x : Cube (d + 1) => M.Adj x (flip (outO O i) x)).card : ℝ) ≤
      lamO * 2 ^ (d + 1))
    (F : Finset (Cube Ob.card)) {ρ : ℝ}
    (hdeg : ∀ x, ρ * Ob.card / 2 ≤ ((flagD F x).card : ℝ) ∧ (flagD F x).card ≤ ⌊2 * ρ * Ob.card⌋₊)
    (hsF₀ : sF₀ ≤ ⌈ρ * Ob.card / 2⌉₊) (hsF : ⌊2 * ρ * Ob.card⌋₊ ≤ sF)
    (hmass : (((univ.filter fun q : Cube Ob.card × Cube (d + 1 - Ob.card) => q.1 ∈ F).card : ℝ) ≤
        3 * 2 * ρ * 2 ^ (Ob.card + (d + 1 - Ob.card))))
    (hηr : 3 * 2 * ρ ≤ ηr) (hObn : Ob.card ≤ d + 1)
    (hexp : ∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S))
    (J'' : SimpleGraph (Cube (d + 1)))
    (hJm : IsMatchingGraph J'') (hJc : J'' ≤ cubeGraph (d + 1)) (hJM : ∀ x y, J''.Adj x y → ¬ M.spanningCoe.Adj x y)
    (hJa : (M.spanningCoe ⊔ J'').IsAcyclic) (hJs : ∀ h ∈ holes M, ∃ u, J''.Adj h u)
    (hJR : ∀ v ∈ univ.filter (fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F), v ∉ holes M → ∀ u, ¬ J''.Adj v u)
    (hJb : ∀ s, ∑ x ∈ slabC j s, cs j x * exI M.spanningCoe J'' x = 0)
    (hJmax : (univ.filter fun v => ∃ u, J''.Adj v u).card ≤ Jmax)
    (hassign : ∀ (s : Bool) (p : Bool) (X : Finset (Cube (d + 1))),
      (∀ x ∈ X, x ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob x).1 ∉ F ∧ x j = s ∧ decide (IsEven x) = p) →
      X.card ≤ sX →
      ∃ g : Cube (d + 1) → Cube (d + 1) → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph (d + 1)).Adj x y ∧ y j = x j ∧
          y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob y).1 ∉ F ∧
          ¬ (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')).Adj x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u)) :
    SurvReady M j D t sF₀ sF b sc Jmax sX ηr dem u κ lamO := by
  refine ⟨Ob, O, hOO, j₀, F, J'', hObc, hOc, hj₀, hlight, fun x => ⟨?_, (hdeg x).2.trans hsF⟩, hexp, ?_,
    hJm, hJc, hJM, hJa, cover_of_sat hM hJs, ?_, fun v hv => res_exposed _ hJR (by simpa using hv),
    fun s => slab_bal_psg j _ _ s (hJb s), hassign⟩
  · exact hsF₀.trans (Nat.ceil_le.mpr (hdeg x).1)
  · rw [card_res_cube]
    have e : Ob.card + (d + 1 - Ob.card) = d + 1 := by omega
    rw [e] at hmass
    exact hmass.trans (mul_le_mul_of_nonneg_right hηr (by positivity))
  · exact (card_edges_le_matched hJm).trans hJmax


set_option maxHeartbeats 8000000 in
open Classical in
/-- **The survivor master theorem**, repaired global test. -/
theorem survReady_main' (hBC : BrouwerConvex) (hd : 1 ≤ d) {M : (cubeGraph (d + 1)).Subgraph}
    (hM : IsMaximalMatching M) (j : Fin (d + 1)) (k : ℕ) (hk : 0 < k)
    (hk0 : ((holes M).filter fun x => parity x = 0).card = k)
    (hk1 : ((holes M).filter fun x => parity x = 1).card = k)
    -- the witness (`presample`)
    {lam ξ β Dw : ℝ} (hlam : 0 < lam) (hlam1 : 200 * lam ≤ 1) (hlξ : 384 * lam ≤ ξ) (hξ1 : ξ ≤ 1)
    (hξd : 36 ≤ ξ * d) (hexp : 18 * d * exp (-(ξ ^ 2 * d / 54)) ≤ 1) (hlk : 1 ≤ lam * k)
    (hpad : 40 * ⌈lam * k⌉₊ * (9 * d ^ 2 + 1) + 2 * k + 10 * ⌈lam * k⌉₊ ≤ 2 ^ (d - 1))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hD0 : 0 < Dw) (hDd : Dw ≤ d)
    (hθs : 3 * ξ ≤ (Dw / d) ^ 2 / 10000) (hβs : β ≤ (Dw / d) ^ 2 / 10000)
    (hRA : 2000 * d * ErasedChart.R0 d + 200 * d ≤ Dw ^ 2) (hRB : 30000 * d * R7 d + 3000 * d ≤ Dw ^ 2)
    (hlog : logb 2 (64 * d * k) ≤ d - Dw / 2)
    (q : ℕ) (hq : 0 < q) (hqβ : 2 ≤ β * q) {η : ℝ} (hη : 0 ≤ η) (hηp : η ≤ 1 / q / 2)
    (hηb : η ≤ β / 2 / (4 * (q + 1))) {L : ℕ} (hL : (1 - β / 2 / 2) ^ L ≤ η)
    -- the coordinates
    (Ob O : Finset (Fin (d + 1))) (hOO : Ob ⊆ O) (j₀ : Fin (d + 1 - O.card)) {D t : ℕ}
    (hObc : Ob.card = D) (hOc : O.card = D + t) (hj₀ : inO O j₀ = j) {lamO : ℝ}
    (hlight : ∀ i : Fin O.card, ((univ.filter fun x : Cube (d + 1) => M.Adj x (flip (outO O i) x)).card : ℝ) ≤
      lamO * 2 ^ (d + 1))
    -- the class minimizers (`choose_Z`)
    {κ u e γ : ℝ} {sBig sX : ℕ} (hκ : 0 < κ) (hu : 0 < u) (he : 0 < e)
    (hlogZ : logb 2 (sBig * (1 + (1 + 8 * e) / u)) ≤ d - γ)
    (hnumZ : 1 + 8 * e ≤ κ * (d - (1 + (1 + 8 * e) / u) * (d - γ) / 2))
    (hsX : u * (2 * (q * smPb d k lam Dw + 1) + 2 * (100 * lam * k) + (d + 1) * (2 * k)) / (4 * e) + sX ≤ sBig)
    -- the nominal assignment (`nominal_all`)
    {eT δ : ℝ} (heT0 : 0 ≤ eT) (heT1 : eT ≤ 1 / 32) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξδ : 3 * ξ ≤ δ / 8)
    (heβ : 2560 * eT ≤ β * δ) (hlogN : logb 2 (3 * (4 * sBig)) ≤ d - δ * d / 2)
    -- the tests (`run_tests`)
    {cf : ℝ} (hcf : 0 ≤ cf) (hθ : 3 * ξ * d < d)
    {tw th tg : ℝ} (htw : 0 < tw) (hth : 0 < th) (htg : 0 < tg)
    {ng : ℕ} (hngb : 4 * ((q : ℝ) * smPb d k lam Dw + 1) ≤ ng)
    {p pg xg : ℝ} {Dl Dg : ℕ} (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hxg : 0 ≤ xg)
    (hT1 : 2 * exp (-2 * tw ^ 2 / ((max (8 / d / β ^ 2) (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β))) ^ 2 *
      (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 * ((d : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤ p)
    (hT2 : 2 * exp (-2 * th ^ 2 / ((8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      (((d + 1 : ℕ) : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤ p)
    (hT3 : 2 * exp (-2 * tg ^ 2 / ((1 : ℝ) ^ 2 * (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      ((ng : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤ pg)
    (hDl : max d (d + 1) * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) ≤ Dl)
    (hDg : ng * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) ≤ Dg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p) ^ Dg)
    -- the reserve (`forest_stage`)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD6 : 6 ≤ D) (hR : 0 < d + 1 - D) (kt : ℕ) {q₁ q₂ : ℝ}
    (hq1 : 2 * Real.exp (-(ρ ^ 2 * D / 2)) ≤ q₁)
    (hq2 : Real.exp (-((((D : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * D)) ≤ q₁)
    (hq3 : (((2 * (d + 1 + 1)).choose kt : ℕ) : ℝ) * ρ ^ kt ≤ q₂) (hq₁1 : 2 * q₁ < 1) (hq₂1 : 2 * q₂ < 1)
    (hsmall : 2 * q₁ * (((4 * D + 2 * (d + 1 + 1)) * (D + 3 * D ^ 3 + 4 * D ^ 4) : ℕ) : ℝ) +
      2 * q₂ * (((4 * D + 2 * (d + 1 + 1)) * (2 ^ (d + 1 - D) * ((d + 1 + 1) * (d + 1 + 1))) : ℕ) : ℝ) ≤ 1 / 2)
    -- the receiver pools, rearming and switching
    {L0 : ℕ} (hL0 : (L0 : ℝ) ≤ ((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * (β - 1 / q) - th)
    (ℓf : ℕ) (hℓf : 0 < ℓf) (hDk : 0 < (d + 1 - D) + 2 * kt)
    (hCc : ℓf * ((d + 1 - D) + 2 * kt) ≤ L0 - ((d + 1 - D) + ⌊2 * ρ * D⌋₊))
    {ξr tr : ℝ} (htr : 0 < tr) (hξr : ((d + 1 : ℕ) : ℝ) / ℓf + tr ≤ ξr * (d + 1 : ℕ))
    (hLr : Real.exp 1 * Real.exp (-2 * tr ^ 2 / (d + 1 : ℕ)) * (((d + 1) * ((d + 1 + 1) * (d + 1 + 1)) : ℕ) + 2) ≤ 1)
    (hbud : tg + 2 / q + 4 * (3 * 2 * ρ * (2 * (q * smPb d k lam Dw + 1) + 4 * (100 * lam * k))) +
      3 * 2 * ρ * (3 * (100 * lam * k)) + 1 ≤ ⌈lam * k⌉₊)
    -- the assignments (`assign_conj`)
    {dZ0 u0 ℓ1 ℓ2 ℓa dem : ℝ}
    (hgmκ : max (8 / d / β ^ 2) (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β)) ≤ κ)
    (hdZa : dZ0 ≤ 1 + 16 * eT - tw - 1 / q * (d * (8 / d / β ^ 2)))
    (hdZf : dZ0 ≤ cf * (1 - 1 / (q * β)) - tw)
    (hu0a : 1 - 16 * eT + tw + 1 / q * (d * (8 / d / β ^ 2)) +
      ⌊3 * ξ * d⌋₊ * (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β)) ≤ u0)
    (hu00 : 0 ≤ u0) {sF : ℕ}
    (hℓ1 : ((((d + 1 - D) + 2 * kt + ⌊ξr * ((d + 1 : ℕ) : ℝ)⌋₊ + (⌊3 * ξ * d⌋₊ + 1)) + ⌊3 * ξ * d⌋₊ +
      ((d + 1 - D) + sF) + 1 : ℕ) : ℝ) ≤ ℓ1)
    (hℓ2 : ((((d + 1 - D) + 2 * kt + ⌊ξr * ((d + 1 : ℕ) : ℝ)⌋₊ + (⌊3 * ξ * d⌋₊ + 1)) + ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) ≤ ℓ2)
    (hℓa : ((((d + 1 - D) + sF) + 1 : ℕ) : ℝ) ≤ ℓa)
    (hdem0 : 0 ≤ dem)
    (hdemZ : dem ≤ dZ0 - max (8 / d / β ^ 2) (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β)) * ℓ1)
    (hdemX : dem ≤ 1 + 4 * e - κ * ℓa)
    (hu0 : u0 + max (8 / d / β ^ 2) (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β)) * ℓ2 ≤ u)
    -- the packaging (`survReady_pack`)
    {sF₀ b sc Jmax : ℕ} {ηr : ℝ} (hsF₀ : sF₀ ≤ ⌈ρ * D / 2⌉₊) (hsF : ⌊2 * ρ * D⌋₊ ≤ sF)
    (hηr : 3 * 2 * ρ ≤ ηr) (hbsc : (b : ℝ) * 580 ≤ ρ ^ 6 * (D - Real.logb 2 (6 * sc / ρ)))
    (hJmax : 3 * (2 * (q * smPb d k lam Dw + 1) + 4 * (100 * lam * k)) + 2 * (100 * lam * k) ≤ Jmax) :
    SurvReady M j D t sF₀ sF b sc Jmax sX ηr dem u κ lamO := by
  subst hObc
  obtain ⟨Om, arm, Sw, hF, hOm, -, ka, -, hkak, hka0, hka1, pp, hppc, W, hmassW, w', par, dep, hdep,
    hgrid, hw0, hws, hgA, hgB, htot, hrow, hcol, hppos, hroot, hT, hI, x, hx, hm⟩ :=
    presample hBC hd hM j k hk hk0 hk1 hlam hlam1 hlξ hξ1 hξd hexp hlk hpad hβ0 hβ1 hD0 hDd hθs hβs
      hRA hRB hlog q hq hqβ hη hηp hηb hL
  have hdpos : 0 < d := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hξ0 : 0 < ξ := by linarith
  have hlk0 : 0 ≤ lam * k := by positivity
  have hkak' : (ka : ℝ) ≤ k := by exact_mod_cast hkak
  -- the total weight
  have hSp : ∑ a, ∑ b, W.p a b ≤ smPb d k lam Dw := by
    have h1 := ErasedChart.sum_p_le_optP W
    rw [hka0, hka1] at h1
    have hK1 : ErasedChart.K1 (C := chartOf M hM j Om) = ka + 2 * Om.card := by
      unfold ErasedChart.K1; rw [hka0]; rfl
    rw [hK1] at hmassW
    have hm1 : 2 * ((d : ℝ) * (3 * ka + 7 * Om.card)) ≤ 2 * (d * (3 * k + 7 * (100 * lam * k))) := by
      have : (3 * ka + 7 * Om.card : ℝ) ≤ 3 * k + 7 * (100 * lam * k) := by linarith
      have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg d)
      linarith
    have hm2 := div_le_div_of_nonneg_right hm1 hD0.le
    unfold smPb
    linarith
  have hp0' : 0 ≤ ∑ a, ∑ b, W.p a b := sum_nonneg fun a _ => sum_nonneg fun b _ => W.p_nonneg a b
  have hw' : (q : ℝ) * ∑ a, ∑ b, w' a b ≤ q * smPb d k lam Dw + 1 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg hqr.le hp0')
    have h2 := mul_le_mul_of_nonneg_left hSp hqr.le
    linarith
  have hsupp : (((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card : ℝ) ≤
      q * smPb d k lam Dw + 1 := (card_supp_le w' hq hgrid hw0).trans hw'
  have hOmr : (Om.card : ℝ) ≤ 100 * lam * k := hOm
  have hhol : ((holes M).card : ℝ) = 2 * k := by
    rw [card_holes_eq_two_mul hk0 hk1]; push_cast; ring
  have hTb : (((chartOf M hM j Om).Tstar w').card : ℝ) ≤
      2 * (q * smPb d k lam Dw + 1) + 2 * (100 * lam * k) + (d + 1) * (2 * k) := by
    have h := card_Tstar_chartOf_grid hM j Om w' hq hgrid hw0
    rw [hhol] at h
    push_cast at h
    linarith
  -- the class minimizers
  obtain ⟨Z, hZc, hcls⟩ := choose_Z_all hd hκ hu he ((chartOf M hM j Om).Tstar w') hTb sBig sX hlogZ hnumZ hsX
  -- the nominal assignment
  have hρv : ∀ v, (chartOf M hM j Om).Act v → ((chartOf M hM j Om).rho v : ℝ) ≤ 3 * ξ * d := by
    intro v _
    refine le_trans ?_ (hF.nbr_le v)
    unfold ErasedChart.rho
    exact_mod_cast card_le_card fun i hi => Finset.mem_filter.mpr ⟨mem_univ _,
      mem_union_left _ (Finset.mem_filter.mp hi).2⟩
  have hlogN' : logb 2 (3 * (Z.filter (chartOf M hM j Om).Act).card) ≤ d - δ * d / 2 := by
    rcases (Z.filter (chartOf M hM j Om).Act).eq_empty_or_nonempty with h | h
    · rw [h]; simp only [card_empty, Nat.cast_zero, mul_zero, Real.logb_zero]
      have : δ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg d)
      linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    · refine le_trans (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hlogN
      · have : (0 : ℝ) < (Z.filter (chartOf M hM j Om).Act).card := by exact_mod_cast h.card_pos
        positivity
      · have : ((Z.filter (chartOf M hM j Om).Act).card : ℝ) ≤ 4 * sBig := by
          exact_mod_cast (card_filter_le _ _).trans hZc
        linarith
  obtain ⟨g, hg0, hgm, hgs, hrs, hcs⟩ := ErasedChart.nominal_all W (ξ := 3 * ξ) hdpos heT0 heT1 hβ0.le
    (by linarith) hδ hδ1 (by linarith) hξδ heβ hρv (Z.filter (chartOf M hM j Om).Act)
    (fun x hx => (Finset.mem_filter.mp hx).2) hlogN'
  -- the tests
  have hθ0 : 0 ≤ 3 * ξ * (d : ℝ) := by positivity
  have hfl : ⌊3 * ξ * (d : ℝ)⌋₊ < d := by
    have : (⌊3 * ξ * (d : ℝ)⌋₊ : ℝ) < d := (Nat.floor_le hθ0).trans_lt hθ
    exact_mod_cast this
  have hN0 : (0 : ℝ) < ((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) := by
    have : 0 < d - ⌊3 * ξ * (d : ℝ)⌋₊ := by omega
    exact_mod_cast this
  have hN : ∀ x ∈ Z, ¬ (chartOf M hM j Om).Act x → ((chartOf M hM j Om).actN x).Nonempty →
      ((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) ≤ ((chartOf M hM j Om).actN x).card := by
    intro x _ _ _
    exact_mod_cast card_actN_ge hM j hF x
  have hch : ∀ u, ((rfOf par dep hdep (chartOf M hM j Om).holeSet).ch u).card ≤ q := fun u => by
    have := hT.degq u; omega
  have hng : (globN' (chartOf M hM j Om) (rfOf par dep hdep (chartOf M hM j Om).holeSet)).card ≤ ng := by
    have h1 := card_globN'_le (chartOf M hM j Om) w' par dep hdep (chartOf M hM j Om).holeSet hppos
    have h1' : ((globN' (chartOf M hM j Om) (rfOf par dep hdep (chartOf M hM j Om).holeSet)).card : ℝ) ≤
        4 * (((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card : ℝ) := by
      exact_mod_cast h1
    have : ((globN' (chartOf M hM j Om) (rfOf par dep hdep (chartOf M hM j Om).holeSet)).card : ℝ) ≤ ng := by
      linarith
    exact_mod_cast this
  obtain ⟨ω, hωp, hTa, hTf, hTi, hcnt, hglob⟩ := ErasedChart.run_tests' W hq w' hw0 par dep hdep hppos hroot
    (chartOf M hM j Om).holeSet hx (L + 1) hm hrow hcol hdpos hI hch hg0 hgm hβ0 (by linarith) hgs hrs hcs
    hcf hN0 hN (poolN hM j Om) (card_poolN_le hM j Om) (card_poolN_mult_le hM j Om)
    (globN' (chartOf M hM j Om) (rfOf par dep hdep (chartOf M hM j Om).holeSet)) globA globA_abs one_pos hng htw hth htg hp0 hp4 hxg hT1 hT2 hT3 hDl hDg h1 h2
  -- the budget
  have hph := ErasedChart.phase_mean W hq w' hw0 par dep hdep hppos hroot (chartOf M hM j Om).holeSet hx
    (L + 1) hm hws hrow hcol false (hgA false) (hgB false)
  have hact := budget_active' hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) x (L + 1) ω hglob hph
  have hJm : ((univ.filter fun u : Cube (d + 1) =>
      ∃ w, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj u w).card : ℝ) ≤
      2 * (q * smPb d k lam Dw + 1) + 4 * (100 * lam * k) := by
    have h := ErasedChart.card_selJ_matched_le' hM j Om w' par dep hdep hppos (chartOf M hM j Om).holeSet
      (L + 1) ω arm
    have h' : ((univ.filter fun u : Cube (d + 1) =>
        ∃ w, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj u w).card : ℝ) ≤
        2 * (((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card : ℝ) + 4 * Om.card := by
      exact_mod_cast h
    linarith
  have hSwc : (Sw.card : ℝ) ≤ 100 * lam * k := by
    have : Sw.card ≤ Om.card := (card_le_card hF.sw_sub).trans ((chartOf M hM j ∅).card_fixedH_le Om)
    have : (Sw.card : ℝ) ≤ Om.card := by exact_mod_cast this
    linarith
  have hbud' : tg + 2 / q + 4 * (3 * 2 * ρ * (univ.filter fun u : Cube (d + 1) =>
        ∃ w, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj u w).card) +
      3 * 2 * ρ * (3 * Sw.card) + 1 ≤ ⌈lam * k⌉₊ := by
    have e1 := mul_le_mul_of_nonneg_left hJm (by positivity : (0 : ℝ) ≤ 3 * 2 * ρ)
    have e2 := mul_le_mul_of_nonneg_left hSwc (by positivity : (0 : ℝ) ≤ 3 * 2 * ρ * 3)
    nlinarith
  -- the pools
  have hβq : 0 ≤ β - 1 / q := by
    have : 2 / (q : ℝ) ≤ β := by rw [div_le_iff₀ hqr]; linarith
    have : 1 / (q : ℝ) ≤ 2 / q := div_le_div_of_nonneg_right (by norm_num) hqr.le
    linarith
  have hL0' : ∀ h ∈ holes M, L0 ≤ ((poolC hM j Om h).filter fun c =>
      ¬ ∃ u, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj c u).card := by
    intro h hh
    have h1 := pool_unmatched_ge hM j Om W hq w' hw0 par dep hdep hppos hroot hws (chartOf M hM j Om).holeSet
      hx (L + 1) hm hrow hcol hF.arm_mem (by linarith) ω h hh (hcnt h)
    have h2 : ((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) ≤ (poolC hM j Om h).card := by
      exact_mod_cast card_poolC_ge hM j hF h hh
    have h3 := mul_le_mul_of_nonneg_right h2 hβq
    have : (L0 : ℝ) ≤ (((poolC hM j Om h).filter fun c =>
      ¬ ∃ u, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj c u).card : ℝ) := by
      linarith
    exact_mod_cast this
  have hbal : ((holes M).filter fun x => parity x = 0).card = ((holes M).filter fun x => parity x = 1).card := by
    rw [hk0, hk1]
  -- the forest stage
  obtain ⟨F, hdeg, hmassF, hexpF, htag, r, hrC, hload, A, hA, hJ''m, hJ''G, hJ''M, hJ''a, hJ''s, hJ''R, hJ''b,
    hretc, hJ''c⟩ := forest_stage' hM j W w' par dep hdep hppos hws (L + 1) ω hq hw0 hroot hx hm hrow hcol hppc
    hωp hF hbal Ob hρ0 hρ1 hD6 hR kt hq1 hq2 hq3 hq₁1 hq₂1 hsmall (poolC hM j Om) (poolC_props hM j Om) hL0'
    ℓf hℓf hDk hCc htr hξr hLr hact hbud'
  -- the assignment conjunct
  have hsF' : ∀ x, (flagD F x).card ≤ sF := fun x => (hdeg x).2.trans hsF
  have hcand : ∀ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm)
      (holes M) (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F),
      ∀ c ∈ candS Ob (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm) F
        (poolC hM j Om) h,
      (cubeGraph (d + 1)).Adj h c ∧ c ∉ holes M ∧
        (∀ u, ¬ (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj c u) ∧
        c ∉ (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F) := by
    intro h hh c hc
    obtain ⟨hcP, hcu, hcF⟩ := Finset.mem_filter.mp hc
    have hp := poolC_props hM j Om h (SFR.mem_retarg.mp hh).1 c hcP
    exact ⟨hp.1, hp.2.1, fun u hu => hcu ⟨u, hu⟩, fun h' => hcF (Finset.mem_filter.mp h').2⟩
  have hassign := assign_conj hM j W w' par dep hdep hppos hws (chartOf M hM j Om).holeSet (L + 1) ω hF Ob F
    hsF' htag _ hJ''m hJ''M hJ''a hJ''s r _ hcand hrC hload A hA hJ''c Z sBig sX hcls hg0 hgm hβ0 (by linarith)
    hgs hcf hN0 hN hTa hTf hTi hκ.le hu.le hgmκ hθ hdZa hdZf hu0a hu00 hℓ1 hℓ2 hℓa hdem0 hdemZ hdemX hu0
  -- the size of the final selection
  have hJ''c' : ∀ v, _ := fun v => (hJ''c v).imp_right (fun h => h.imp_right (fun h => h.imp_right
    (fun ⟨a, ha, hv⟩ => (show v ∈ A.image (fun a => (labEquiv j).symm (arm a)) ∪
      A.image (fun a => (labEquiv j).symm ((chartOf M hM j ∅).oth arm a)) from by
        rcases hv with rfl | rfl
        · exact mem_union_left _ (mem_image_of_mem _ ha)
        · exact mem_union_right _ (mem_image_of_mem _ ha)))))
  have hfin := card_matched_final_le _ _ _ r hJ''c'
  have hAr : (A.image (fun a => (labEquiv j).symm (arm a)) ∪
      A.image (fun a => (labEquiv j).symm ((chartOf M hM j ∅).oth arm a))).card ≤ 2 * Sw.card :=
    (card_union_le _ _).trans (by
      have := card_image_le (s := A) (f := fun a => (labEquiv j).symm (arm a))
      have := card_image_le (s := A) (f := fun a => (labEquiv j).symm ((chartOf M hM j ∅).oth arm a))
      have := card_le_card hA
      omega)
  have hRm := (card_filter_le (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F)
    (fun v => ∃ u, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj v u))
  have hJmax' : (univ.filter fun v => ∃ u, (swG (SFR.rearmG
      (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm) (holes M)
      (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F) r)
      (A.image (labEquiv j).symm) (armC j arm) (armC j ((chartOf M hM j ∅).oth arm))).Adj v u).card ≤ Jmax := by
    have hsub : ((univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F).filter
        (fun v => ∃ u, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj v u)).card ≤
        (univ.filter fun u : Cube (d + 1) =>
          ∃ w, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj u w).card :=
      card_le_card fun v hv => Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hv).2⟩
    have hnat := hfin.trans (Nat.add_le_add (Nat.add_le_add_left (hretc.trans (Nat.mul_le_mul_left 2 hsub)) _) hAr)
    have hreal : ((univ.filter fun v => ∃ u, (swG (SFR.rearmG
        (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm) (holes M)
        (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F) r)
        (A.image (labEquiv j).symm) (armC j arm) (armC j ((chartOf M hM j ∅).oth arm))).Adj v u).card : ℝ) ≤
        ((univ.filter fun u : Cube (d + 1) =>
          ∃ w, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj u w).card : ℝ) +
        2 * ((univ.filter fun u : Cube (d + 1) =>
          ∃ w, (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm).Adj u w).card : ℝ) +
        2 * (Sw.card : ℝ) := by exact_mod_cast hnat
    have : ((univ.filter fun v => ∃ u, (swG (SFR.rearmG
        (selJ hM j Om (rfOf par dep hdep (chartOf M hM j Om).holeSet) (L + 1) ω arm) (holes M)
        (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F) r)
        (A.image (labEquiv j).symm) (armC j arm) (armC j ((chartOf M hM j ∅).oth arm))).Adj v u).card : ℝ) ≤
        Jmax := by linarith
    exact_mod_cast this
  have hObn : Ob.card ≤ d + 1 := by simpa using Finset.card_le_univ Ob
  exact survReady_pack' hM j Ob.card t sF₀ sF b sc Jmax sX ηr dem u κ lamO Ob O hOO j₀ rfl hOc hj₀ hlight F
    hdeg hsF₀ hsF hmassF hηr hObn (hexpF b sc hbsc) _ hJ''m hJ''G hJ''M hJ''a hJ''s hJ''R hJ''b hJmax' hassign

end X1362
