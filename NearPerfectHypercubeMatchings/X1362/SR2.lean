import X1362.SR1

/-!
# From the survivor output to a finish-ready forest (no weak axis)

`X1362-proof.md` l. 3167–3640 and main-proof l. 64–70, assembled from the survivor output
`SurvReady`. **`finishReady_of_survReady`**: in the manuscript regime `δ = n^{-ε}`
(`0 < ε ≤ 1/4`), for all large `n`, a survivor output for an axis `j` of a matching `M`
of `Q_n` without a weak axis gives a finish-ready forest, under the explicit numerical
hypotheses that remain after `repair_numerics` (RN1), `seed_regime` and `closure_regime`
(RN2), and the finish-stage numerics of `finishReady_of_clock`.

Steps: the repair hypotheses `RepairHyp` are built on the chart `splitIsoO Ob` (colours
`colR`, internal labels the non-exposed labels, pairing and matching transported, reserve
weights `resW F univ`, thickening pairs `thickStd`, small-set estimates from the class
assignments, equal shores from the internal parity balance); then `clockIn_of_repair'`
(with `w1_of_classes` and `surv_box`), then `finishReady_of_clock` (`hsurv` from the row
expansion, `hpairs` from `pairsDir_le`, `havail` from `avail_count`, the no-weak condition
and the new pairs).

The lightness of the outer axes (`pairsDir` bound of the directed finish) is the
`lamO` conjunct of `SurvReady`.
-/

namespace X1362

open Finset SimpleGraph Real

/-- A filter of the subtype of a finset, for any `Fintype` instance on the subtype. -/
lemma card_filter_univ_subtype_le {α : Type*} [Fintype α] (s : Finset α) {inst : Fintype {x // x ∈ s}}
    (p : {x // x ∈ s} → Prop) {_ : DecidablePred p} :
    ((@univ _ inst).filter p).card ≤ Fintype.card α := by
  refine (card_filter_le _ _).trans ?_
  rw [card_univ]
  exact Fintype.card_le_of_injective _ Subtype.val_injective

set_option maxHeartbeats 8000000 in
open Classical in
/-- **A finish-ready forest from the survivor output, without a weak axis.** -/
theorem finishReady_of_survReady (hBB : BonamiBeckner) (hHax : HaxellIT) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 4) {B : ℝ} (hB : 0 ≤ B) (β' C : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ δ : ℝ, δ = (n : ℝ) ^ (-ε) →
    ∀ (M : (cubeGraph n).Subgraph) (j : Fin n) (D t d m sF₀ sF b sc Jmax sX : ℕ) (ηr dem u κ lamO : ℝ),
    M.IsMatching → SurvReady M j D t sF₀ sF b sc Jmax sX ηr dem u κ lamO → D + t = d → n - d = m →
    -- no weak axis
    (∀ (i : Fin n) (c : Bool),
      (((phaseSet i c).filter fun x => M.Adj x (flip i x)).card : ℝ) ≤ 99 / 100 * (2 ^ n / 4)) →
    -- the repair interface (`repair_numerics`)
    ∀ (h K a : ℕ) (δ₄ ηn : ℝ),
    (t : ℝ) ≤ n * δ ^ 20 → (m : ℝ) + 1 ≤ δ⁻¹ → (sF : ℝ) ≤ 2 * δ ^ 40 * D →
    n * δ ^ 30 ≤ ((n - D : ℕ) : ℝ) →
    2 * (Jmax : ℝ) ≤ (n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n) →
    (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) ≤ sX → δ ^ 4 ≤ δ₄ →
    2 * (Jmax : ℝ) ≤ ηn * 2 ^ n → ηn ≤ (n : ℝ) ^ B * 2 ^ (-(δ * n)) →
    ηr ≤ (m + 1) * 2 * δ ^ 40 →
    0 < h → 2 * h ≤ n - D → δ⁻¹ ^ 5 / n ≤ (K : ℝ) / h →
    0 < u → u * (1 + δ₄) ≤ dem → κ / u ≤ (K : ℝ) / h →
    -- the closure (`closure_regime`) and the source sets over the erasure
    (a : ℝ) ≤ δ * n / 16 → (sc : ℝ) ≤ 2 ^ ((n : ℝ) - δ * n / 3) →
    (2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ (n - D) ≤ sX →
    -- the clock opening
    ∀ (ηc ε₁ τ : ℝ) (L : ℕ) [NeZero L],
    (K : ℝ) / h ≤ ηc → κ / dem ≤ ηc → u / dem ≤ 1 - ε₁ → 0 ≤ ε₁ → 0 < ηc →
    2 ^ m * ηc < τ →
    Real.exp 1 * Real.exp (-(τ - 2 ^ m * ηc) ^ 2 / ηc) *
      ((((1 + (d + m) + (d + m) + 2 ^ m + 2 ^ m * (d + m)) *
        (6 + 2 * (d + m) + 4 * (d + m)) : ℕ) : ℝ) + 2) ≤ 1 →
    2 * τ ≤ 1 / (2 * L) * (ε₁ / 2 ^ m) → 3 * τ ≤ 1 / (2 * L) →
    2 * (4 * (2 ^ m * (d * d)) + 8 * (d * d) + 1) ≤ L * (sF₀ * (sF₀ - 3)) →
    -- the directed finish
    ∀ (a₀ γ : ℝ) (Mb Kc ρ Δ Lf Rep T₀ : ℕ) (Bs : Finset (Fin m)),
    a₀ * d + m ≤ min (a : ℝ) (b : ℝ) →
    1 ≤ d → 4 ≤ m → 28 ≤ a₀ * d → 28 ≤ γ * d → 0 < γ → 0 < a₀ → a₀ ≤ 1 →
    Real.logb 2 Mb ≤ (1 - γ) * d → 2 ≤ Kc * a₀ → 2 ≤ Kc * γ →
    Lf = 2 * (Kc * 2 + 2) + 8 * (Kc * 8 + 8) → Rep = Lf + 2 →
    T₀ = 2 + 2 * (Lf + 2 * m * Rep) + 4 * Δ →
    64 * (16 * (Lf + 2 * m * Rep) * (hball (fun _ : Fin m => false) ρ).card + 4) ≤ 2 ^ m →
    3 ≤ Δ → 2 + 1 / a₀ ≤ (Δ : ℝ) - 2 → Bs.card ≤ ρ → 16 < Bs.card →
    C * (3 * √((Bsᶜ).card + 1) + Real.log (T₀ + 2)) ≤ Bs.card →
    T₀ + 4 ≤ 2 ^ m → 2 * T₀ < 2 ^ (Bsᶜ).card →
    -- the numerics depending on the erased rows `Uc` and their live labels `Wc`
    (∀ Uc Wc : ℕ, (Uc : ℝ) ≤ 2 ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t → Wc ≤ Uc * 2 ^ m →
      Uc + 2 ≤ 2 ^ d ∧ 28 * sc + 2 * d * Uc ≤ γ * d * sc ∧
      ((8 * (m + 1) * Wc : ℕ) : ℝ) ≤ 2 * Kc * (Mb / (2 * Real.pi * √(d : ℝ)) - Uc) ∧
      2 * d * Uc ≤ sc ∧
      16 * (lamO * 2 ^ n + 2 * Jmax + 8 * (m + 1) * Wc) ≤ β' * 2 ^ d * 2 ^ m ∧
      8 * (m + 1) * (Wc : ℝ) + Uc + 4 * Jmax / 2 ^ m < 2 ^ d / 100) →
    FinishReady β' C n M := by
  obtain ⟨n₁, hRN⟩ := repair_numerics hε0 (by linarith : ε < 1) hB
  obtain ⟨n₂, hCR⟩ := closure_regime hε0 hε1 (B := B + 3) (C := 10 ^ 24) (by linarith) (by norm_num)
  refine ⟨max (max n₁ n₂) 1, ?_⟩
  intro n hn δ hδ M j D t d m sF₀ sF b sc Jmax sX ηr dem u κ lamO hM hSR hd hmd hnoweak
    h K a δ₄ ηn ht hmδ hsF hTc hJB hsX hδ₄ hηn hηn' hηr hh hh2 hK hu hud hκu ha hsc hsize
    ηc ε₁ τ L _ hKη hκη huε hε₁ hηc hτκ hL h2τ h3τ hnumL a₀ γ Mb Kc ρ Δ Lf Rep T₀ Bs hsurv0
    r1 r2 r4 r5 r6 r7 r8 r9 r11 r12 r14 r15 r16 r17 r19 r20 r21 r22 r23 r24 r25 hU
  obtain ⟨Ob, O, hOO, j₀, F, J, hDc, hOc, -, hlightO, hflag, hexp, hres, hJm, hJc, hJM, hac, hcov, hJmax,
    hFexp, hbal, hcl⟩ := hSR
  subst hDc
  have hOd : O.card = d := hOc.trans hd
  subst hOd
  subst hmd
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hOn : O.card ≤ n := by simpa using card_le_univ O
  have hObO : Ob.card ≤ O.card := card_le_card hOO
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ₄0 : 0 < δ₄ := lt_of_lt_of_le (by positivity) hδ₄
  have hdem : 0 < dem := lt_of_lt_of_le (mul_pos hu (by linarith)) hud
  -- the forest `M ⊔ J`
  set Mn := M.spanningCoe with hMn
  set Wn := exposedBy Mn J with hWn
  set Pn := endPairing (Mn ⊔ J) Wn with hPn
  have hMg := isMatchingGraph_spanningCoe hM
  have hdisj : Disjoint Mn J := by
    rw [disjoint_iff_inf_le]; intro x y ⟨h1, h2⟩; exact hJM x y h2 h1
  have hPD0 : PathData (Mn ⊔ J) Pn Wn := pathData_exposedBy hMg hJm hdisj hac hcov
  obtain ⟨hPDc, hFp, hMF, hPP, hW, hbalc⟩ :=
    surv_box hn1 hM Ob O hOO hJm hJc hJM hac hcov j hbal
  -- internal labels and new pairs
  set Int0 := univ.filter fun u : Cube n => u ∉ Wn with hInt0
  have hI : Int0.card ≤ 2 * Jmax := (card_internal_le (M := Mn) (J := J)).trans (by omega)
  set Nw := Wn.filter fun u => ∃ v, Pn.Adj u v ∧ ¬ Mn.Adj u v with hNwdef
  have hNw : Nw.card ≤ 2 * Jmax := (card_new_ends_le hMg hJm hdisj hac hcov).trans (by omega)
  have hsupp : ∀ x y, Pn.Adj x y → Mn.Adj x y ∨ x ∈ Nw := by
    intro x y hxy
    by_cases hm : Mn.Adj x y
    · exact Or.inl hm
    · exact Or.inr (Finset.mem_filter.mpr ⟨hxy.1, y, hxy, hm⟩)
  -- the numerical fields of the repair
  have hIR : (Int0.card : ℝ) ≤ (n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n) := by
    have : (Int0.card : ℝ) ≤ 2 * Jmax := by exact_mod_cast hI
    linarith
  obtain ⟨c₁, c₂, κr, ηi, q, lam₂, εX, hD10, hs₀0, hc₁, hc₂, hNw1, hκr, hκ0, hκ1, hIc, hnumr, hq0,
    hq1, hqδ, hq2, hlam₁, hlam₂, hX, hεX, hfc, hrg1, hrg2, hK1, hqinv⟩ :=
    hRN n hn₁ δ hδ n Ob.card (n - Ob.card) (n - O.card) t sF n Int0.card K h
      ((Ob.card : ℝ) + ((n - Ob.card : ℕ) : ℝ)) ((n - Ob.card : ℕ) : ℝ)
      ((sF : ℝ) / ((n - Ob.card : ℕ) : ℝ)) sX δ₄ ηn ηr
      (by omega) ht hmδ (by omega) (by omega) rfl hsF hTc le_rfl (by positivity) le_rfl hIR hsX
      hδ₄0 hηn' hηr hh hK
  -- the reserve weights
  have hT : 0 < (univ : Finset (Fin (n - Ob.card))).card := by
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨w1, w2, w3, w4, w5⟩ :=
    reserve_weights F (univ : Finset (Fin (n - Ob.card))) hT sF (fun x => (hflag x).2)
  rw [card_univ, Fintype.card_fin] at w4
  -- the colouring
  have hbipR : ∀ u v, (boxHost Ob.card (n - Ob.card)).Adj u v → colR Ob u ≠ colR Ob v := by
    intro u v huv
    have h1 : (boxHost Ob.card (n - Ob.card)).Adj (splitIsoO Ob ((splitO Ob).symm u))
        (splitIsoO Ob ((splitO Ob).symm v)) := by
      simpa [splitIsoO_apply] using huv
    obtain ⟨i, hi⟩ := cubeGraph_adj_iff_flip.mp ((splitIsoO Ob).map_adj_iff.mp h1)
    unfold colR
    rw [hi]
    by_cases he : IsEven ((splitO Ob).symm u) <;> simp [he, isEven_flip]
  have hcolR : ∀ x, colR Ob (splitIsoO Ob x) = true ↔ IsEven x := by
    intro x; simp [colR, splitIsoO_apply]
  -- the internal labels on the repair box
  set Int' := Int0.map (splitO Ob).toEmbedding with hInt'
  have hIcard : Int'.card = Int0.card := card_map _
  have hIntF : Int' ⊆ univ.filter fun q : Cube Ob.card × Cube (n - Ob.card) => q.1 ∉ F := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hq
    have hx' := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨mem_univ _, fun hF => hx' (hFexp x hF)⟩
  have hIb : (Int'.filter fun q => colR Ob q = true).card =
      (Int'.filter fun q => colR Ob q = false).card := by
    rw [filter_map, filter_map, card_map, card_map]
    have := internal_balanced hn1 Wn j hbal
    convert this using 2
    · apply filter_congr; intro x _; simp [colR]
    · apply filter_congr; intro x _; simp [colR]
  have hshores := shores_of_int (colR Ob) hbipR (by omega : 1 ≤ n - Ob.card) F Int' hIntF hIb
  -- the transported counts
  have hnwX : ∀ (i : Fin n) (c : Bool), (((phaseSet i c).filter fun x =>
      (Mn.comap (splitO Ob).symm).Adj (splitIsoO Ob x) (splitIsoO Ob (flip i x))).card : ℝ) ≤
        99 / 100 * (2 ^ n / 4) := by
    intro i c
    have e : ∀ x, (Mn.comap (splitO Ob).symm).Adj (splitIsoO Ob x) (splitIsoO Ob (flip i x)) ↔
        M.Adj x (flip i x) := by
      intro x; simp [splitIsoO_apply, hMn]
    simp only [e]; exact hnoweak i c
  have hnewX : ∀ (i : Fin n) (c : Bool), (((phaseSet i c).filter fun x =>
      (Pn.comap (splitO Ob).symm).Adj (splitIsoO Ob x) (splitIsoO Ob (flip i x)) ∧
      ¬ (Mn.comap (splitO Ob).symm).Adj (splitIsoO Ob x) (splitIsoO Ob (flip i x))).card : ℝ) ≤
        ηn * 2 ^ n := by
    intro i c
    have hsub : ((phaseSet i c).filter fun x =>
        (Pn.comap (splitO Ob).symm).Adj (splitIsoO Ob x) (splitIsoO Ob (flip i x)) ∧
        ¬ (Mn.comap (splitO Ob).symm).Adj (splitIsoO Ob x) (splitIsoO Ob (flip i x))) ⊆ Nw := by
      intro x hx
      have hx' := (Finset.mem_filter.mp hx).2
      simp only [comap_adj, splitIsoO_apply, Equiv.symm_apply_apply] at hx'
      exact Finset.mem_filter.mpr ⟨hx'.1.1, _, hx'.1, hx'.2⟩
    have h1 : (((phaseSet i c).filter fun x =>
        (Pn.comap (splitO Ob).symm).Adj (splitIsoO Ob x) (splitIsoO Ob (flip i x)) ∧
        ¬ (Mn.comap (splitO Ob).symm).Adj (splitIsoO Ob x) (splitIsoO Ob (flip i x))).card : ℝ) ≤
        Nw.card := by exact_mod_cast card_le_card hsub
    have h2 : (Nw.card : ℝ) ≤ 2 * Jmax := by exact_mod_cast hNw
    linarith
  have hresX : ((univ.filter fun q : Cube Ob.card × Cube (n - Ob.card) => q.1 ∈ F).card : ℝ) ≤
      ηr * 2 ^ n := by
    rw [card_reserve_labels, ← card_rows_split]; exact hres
  have hΔm : ∀ v : Cube Ob.card × Cube (n - Ob.card),
      (univ.filter fun u => (boxHost Ob.card (n - Ob.card)).Adj v u).card ≤ n := by
    intro v; have := card_box_nbrs_le (d := Ob.card) (m := n - Ob.card) v; omega
  -- the repair hypotheses
  let X : RepairHyp n Ob.card (n - Ob.card) h :=
    { ψ := splitIsoO Ob
      hN2 := by omega
      F := F
      sF := sF
      hsF := fun x => (hflag x).2
      hD := hD10
      P := Pn.comap (splitO Ob).symm
      M := Mn.comap (splitO Ob).symm
      hP := fun x y z h1 h2 => (splitO Ob).symm.injective
        (hPD0.pairing.isMatchingGraph _ _ _ h1 h2)
      col := colR Ob
      hbip := hbipR
      hcol := hcolR
      Int' := Int'
      hInt := hIntF
      w := resW F univ
      Nw := (Ob.card : ℝ) + ((n - Ob.card : ℕ) : ℝ)
      ω := (sF : ℝ) / ((n - Ob.card : ℕ) : ℝ)
      hsymm := w1
      hsupp := w2
      hw1 := w3
      hwω := w4
      hω := by positivity
      hdeg := w5
      Δm := n
      hΔm := hΔm
      tp := thickStd (n - Ob.card) h hh2
      K := K
      s₀ := sX
      c₁ := c₁
      c₂ := c₂
      κ := κr
      η := ηn
      ηr := ηr
      ηi := ηi
      q := q
      δ₄ := δ₄
      lam₂ := lam₂
      ε := εX
      hs₀ := hs₀0
      hc₁ := hc₁
      hc₂ := hc₂
      hNw := hNw1
      hκ := by rw [hIcard]; exact hκr
      hκ0 := hκ0
      hκ1 := hκ1
      hnoweak := hnwX
      hnew := hnewX
      hres := hresX
      hIc := by rw [hIcard]; exact hIc
      hnum := hnumr
      hshores := hshores
      hsmallS := fun S T _ _ hS => small_S_of_classes j Wn Pn F hcl hu hud hκu le_rfl S T hS
      hsmallT := by
        have hs : ((univ.filter fun q : Cube Ob.card × Cube (n - Ob.card) => q.1 ∉ F) \ Int') =
            liveR Wn F := rfl
        have hsh := hshores
        rw [hs] at hsh ⊢
        intro S T hS hT hTc
        convert small_T_of_classes j Wn Pn F hcl hu hud hκu le_rfl (by convert hsh) S T hS hT
          (by convert hTc)
      hδ := hδ₄0.le
      hq0 := hq0
      hq1 := hq1
      hqδ := hqδ
      hq2 := hq2
      hlam₁ := hlam₁
      hlam₂ := hlam₂
      hX := by rw [hIcard]; exact hX
      hε := hεX
      hfc := hfc
      hrg1 := hrg1
      hrg2 := hrg2
      hK := hK1
      hh := hh }
  -- the seed bound
  set Cb₀ := seedBound X with hCb₀def
  have hNwn : (Ob.card : ℝ) + ((n - Ob.card : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' (hObO.trans hOn)]
  have hseed : (Cb₀ : ℝ) ≤ 10 ^ 24 * (n : ℝ) ^ 3 * Int'.card := by
    rw [hCb₀def]; unfold seedBound
    refine seed_regime hε0 hε1 hn1 hδ hq0 hqinv hδ₄ hNwn (by omega : h ≤ n) (le_refl n) ?_
    refine (card_filter_univ_subtype_le (α := Cube Ob.card × Cube (n - Ob.card)) _ _).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_add]; congr 1; omega
  have hCb0b : (Cb₀ : ℝ) ≤ 10 ^ 24 * (n : ℝ) ^ (B + 3) * 2 ^ ((n : ℝ) - δ * n) := by
    have e3 : (n : ℝ) ^ (B + 3) = (n : ℝ) ^ B * (n : ℝ) ^ 3 := by
      rw [Real.rpow_add hnpos]; norm_num
    have hI' : (Int'.card : ℝ) ≤ (n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n) := by rw [hIcard]; exact hIR
    calc (Cb₀ : ℝ) ≤ 10 ^ 24 * (n : ℝ) ^ 3 * Int'.card := hseed
      _ ≤ 10 ^ 24 * (n : ℝ) ^ 3 * ((n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n)) := by gcongr
      _ = _ := by rw [e3]; ring
  obtain ⟨haδ, hCb₀Cb, hCbb, hclos⟩ :=
    hCR n hn₂ δ hδ Ob.card (n - O.card) t sF a sc Cb₀ (by omega) ht hmδ hsF ha hsc hCb0b
  set Cb := ⌈16 * (Cb₀ : ℝ) / δ⌉₊ with hCbdef
  -- the source sets over an erasure are small
  have hsizeU : ∀ U : Finset (Cube Ob.card), U.card ≤ Cb →
      (univ.filter fun x : Cube n => x ∈ Wn ∧ (splitO Ob x).1 ∈ U).card ≤ sX := by
    intro U hUC
    have h1 : (univ.filter fun x : Cube n => x ∈ Wn ∧ (splitO Ob x).1 ∈ U).card ≤
        U.card * 2 ^ (n - Ob.card) := by
      rw [← card_rows_split]
      exact card_le_card (fun x hx => by
        simp only [Finset.mem_filter, mem_univ, true_and] at hx ⊢; exact hx.2)
    have h2 : ((U.card * 2 ^ (n - Ob.card) : ℕ) : ℝ) ≤ sX := by
      push_cast
      have : (U.card : ℝ) ≤ 2 ^ ((n : ℝ) - 3 * (δ * n) / 4) :=
        (Nat.cast_le.mpr hUC).trans hCbb
      calc (U.card : ℝ) * 2 ^ (n - Ob.card) ≤ 2 ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ (n - Ob.card) := by
            gcongr
        _ ≤ sX := hsize
    exact le_trans h1 (by exact_mod_cast h2)
  -- the clock input
  obtain ⟨U, hUC, hUF, w, hCI, hcert⟩ := clockIn_of_repair' hBB hOO X a b sc Cb₀ Cb haδ
    (by rw [hCb₀def]; unfold seedBound; apply le_of_eq; congr)
    hCb₀Cb hclos hexp hPDc hFp hPP hW hbalc (η := ηc) (ε₁ := ε₁) (g := sF₀) hKη hε₁
    (fun x => (hflag x).1)
    (fun U hUC hUF => w1_of_classes hOO j Wn Pn F hdem hκη huε hcl U hUF (hsizeU U hUC))
  -- the erased rows and their live labels
  set Uo := rowsOver hOO U with hUodef
  set Wo := Wn.map (splitO O).toEmbedding with hWodef
  set Po := Pn.comap (splitO O).symm with hPodef
  have hUo : (Uo.card : ℝ) ≤ 2 ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t := by
    have e := card_rowsOver hOO U
    have e2 : n - Ob.card = t + (n - O.card) := by omega
    rw [e2, pow_add, ← mul_assoc] at e
    have e3 : Uo.card = U.card * 2 ^ t := Nat.eq_of_mul_eq_mul_right (by positivity) e
    rw [e3]; push_cast
    gcongr
    exact (Nat.cast_le.mpr hUC).trans hCbb
  have hWo : (Wo.filter fun q => q.1 ∈ Uo).card ≤ Uo.card * 2 ^ (n - O.card) := by
    rw [← card_reserve_labels]
    exact card_le_card (fun q hq => by
      simp only [Finset.mem_filter, mem_univ, true_and] at hq ⊢; exact hq.2)
  obtain ⟨r3, r10, r13, r18, hpn, havn⟩ := hU _ _ hUo hWo
  -- prescribed pairs along the outer directions
  have hpairs : ∀ i : Fin O.card, ((16 * (pairsDir Po i + 8 * (n - O.card + 1) *
      (Wo.filter fun q => q.1 ∈ Uo).card) : ℕ) : ℝ) ≤ β' * 2 ^ O.card * 2 ^ (n - O.card) := by
    intro i
    have h1 := pairsDir_le O Pn Mn Nw hsupp i
    have h2 := hlightO i
    have e : (univ.filter fun x => Mn.Adj x (flip (outO O i) x)) =
        univ.filter fun x => M.Adj x (flip (outO O i) x) := by
      apply filter_congr; intro x _; simp [hMn]
    rw [e] at h1
    have h1' : (pairsDir Po i : ℝ) ≤ lamO * 2 ^ n + 2 * Jmax := by
      have h3 : (pairsDir Po i : ℝ) ≤ (univ.filter fun x => M.Adj x (flip (outO O i) x)).card +
          Nw.card := by exact_mod_cast h1
      have h4 : (Nw.card : ℝ) ≤ 2 * Jmax := by exact_mod_cast hNw
      linarith
    push_cast
    linarith
  -- rows with an available rung
  have havail : ∀ i, i ∉ (∅ : Finset (Fin (n - O.card))) → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      8 * (n - O.card + 1) * (Wo.filter fun q => q.1 ∈ Uo).card < (rowsAvail Po Uo i s).card := by
    intro i _ s hs
    have h1 := avail_count (by omega : 2 ≤ n - O.card) Po Uo i hs
    obtain ⟨c, hc⟩ := rungsSigned_le O Pn Mn Nw hsupp i hs
    have h3 := hnoweak (inO O i) c
    have e : ((phaseSet (inO O i) c).filter fun x => Mn.Adj x (flip (inO O i) x)) =
        (phaseSet (inO O i) c).filter fun x => M.Adj x (flip (inO O i) x) := by
      apply filter_congr; intro x _; simp [hMn]
    rw [e] at hc
    set Q := (univ.filter fun q : Cube O.card × Cube (n - O.card) =>
      moment q.1 q.2 (some i) = s ∧ Po.Adj q (q.1, flip i q.2)).card
    have hc' : (Q : ℝ) ≤ 2 * (99 / 100 * (2 ^ n / 4)) + 2 * Jmax := by
      have h4 : (Q : ℝ) ≤ 2 * (((phaseSet (inO O i) c).filter fun x =>
          M.Adj x (flip (inO O i) x)).card : ℝ) + Nw.card := by exact_mod_cast hc
      have h5 : (Nw.card : ℝ) ≤ 2 * Jmax := by exact_mod_cast hNw
      linarith
    have h2n : (2 : ℝ) ^ n = 2 ^ O.card * 2 ^ (n - O.card) := by
      rw [← pow_add]; congr 1; omega
    have hm0 : (0 : ℝ) < 2 ^ (n - O.card) := by positivity
    have hQ : 2 / 2 ^ (n - O.card) * (Q : ℝ) ≤
        99 / 100 * 2 ^ O.card + 4 * Jmax / 2 ^ (n - O.card) := by
      calc 2 / 2 ^ (n - O.card) * (Q : ℝ) ≤
            2 / 2 ^ (n - O.card) * (2 * (99 / 100 * (2 ^ n / 4)) + 2 * Jmax) :=
            mul_le_mul_of_nonneg_left hc' (by positivity)
        _ = _ := by rw [h2n]; field_simp; ring
    have h1' : (2 : ℝ) ^ O.card ≤ (rowsAvail Po Uo i s).card + Uo.card + 2 / 2 ^ (n - O.card) * Q := by
      convert h1 using 4
      simp only [Q]; congr
    have : ((8 * (n - O.card + 1) * (Wo.filter fun q => q.1 ∈ Uo).card : ℕ) : ℝ) <
        (rowsAvail Po Uo i s).card := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linarith
    exact_mod_cast this
  -- the surviving-row expansion
  have hsurv : ∀ Y : Finset (Cube O.card), Disjoint Y Uo → Y.card ≤ sc →
      a₀ * O.card * Y.card ≤ survBdry Uo Y := by
    intro Y hYU hYc
    have h1 := hcert Y hYU hYc
    have h1' : (min (a : ℝ) (b : ℝ)) * Y.card ≤ survBdry Uo Y + ((n - O.card : ℕ) : ℝ) * Y.card := by
      have := (Nat.cast_le (α := ℝ)).mpr h1
      push_cast at this
      exact this
    have hY : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
    nlinarith [hsurv0]
  exact finishReady_of_clock hHax M O hCI hMF (by omega) hηc (by positivity) hτκ hL h2τ h3τ hnumL
    havail a₀ γ sc Mb Kc ρ Δ Lf Rep T₀ Bs hsurv hpairs r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14
    r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25

end X1362
