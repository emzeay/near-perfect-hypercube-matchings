import X1362.SR2
import X1362.CN6

/-!
# From the survivor output to a finish-ready forest, with the clock and finish numerics discharged

`finishReady_of_survReady` (`SR2.lean`) with its last step `finishReady_of_clock` replaced
by `finishReady_of_clock_num` (`CN6.lean`), which supplies the clock and finish numerics
(**`finishReady_of_survReady_num`**). The remaining hypotheses are the survivor/repair-side
inequalities (the `repair_numerics` / `closure_regime` interface) and the size conditions
of `finishReady_of_clock_num` read on the survivor data.
-/

namespace X1362

open Finset SimpleGraph Real

set_option maxHeartbeats 8000000 in
open Classical in
/-- **A finish-ready forest from the survivor output, without a weak axis, with the clock and
finish numerics discharged.** -/
theorem finishReady_of_survReady_num (hBB : BonamiBeckner) (hHax : HaxellIT) (Kd : ℕ) (hKd : 1 ≤ Kd)
    {β' C : ℝ} (hβ : 0 < β') (hC : 0 < C) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Cm₀ : ℝ, 0 < Cm₀ ∧ ∀ Cm : ℝ, Cm₀ ≤ Cm → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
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
    -- the clock opening and the directed finish (`finishReady_of_clock_num`)
    ∀ (ηc εc a₀ : ℝ),
    (K : ℝ) / h ≤ ηc → κ / dem ≤ ηc → u / dem ≤ 1 - εc → 0 ≤ εc → 0 < ηc →
    ηc * n * δ ^ Kd ≤ 1 → δ ^ Kd ≤ εc → δ ^ Kd * n ≤ sF₀ → δ ^ Kd ≤ a₀ → a₀ ≤ 1 →
    Cm * Real.logb 2 (1 / δ) ≤ m → (m : ℝ) ≤ Cm * Real.logb 2 (1 / δ) + 1 → 2 ≤ m →
    (2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t ≤ 2 ^ ((n : ℝ) - δ * n / 2) →
    2 * d * ((2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t) ≤ sc →
    a₀ * d + m ≤ min (a : ℝ) (b : ℝ) →
    32 * (lamO * 2 ^ n + 2 * Jmax) ≤ β' * 2 ^ d * 2 ^ m →
    8 * (m + 1) * ((2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t * 2 ^ m) +
      (2 : ℝ) ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t + 4 * Jmax / 2 ^ m < 2 ^ d / 100 →
    FinishReady β' C n M := by
  obtain ⟨Cm₀, hCm₀, hCN⟩ := finishReady_of_clock_num hHax Kd hKd hβ hC
  refine ⟨Cm₀, hCm₀, fun Cm hCm => ?_⟩
  obtain ⟨εN, hεN, hCN⟩ := hCN Cm hCm
  refine ⟨min εN (1 / 4), lt_min hεN (by norm_num), fun ε hε0 hεε => ?_⟩
  have hε1 : ε ≤ 1 / 4 := hεε.trans (min_le_right _ _)
  obtain ⟨n₃, hCN⟩ := hCN ε hε0 (hεε.trans (min_le_left _ _))
  obtain ⟨n₁, hRN⟩ := repair_numerics hε0 (by linarith : ε < 1) hB
  obtain ⟨n₂, hCR⟩ := closure_regime hε0 hε1 (B := B + 3) (C := 10 ^ 24) (by linarith) (by norm_num)
  refine ⟨max (max n₁ n₂) (max n₃ 1), ?_⟩
  intro n hn δ hδ M j D t d m sF₀ sF b sc Jmax sX ηr dem u κ lamO hM hSR hd hmd hnoweak
    h K a δ₄ ηn ht hmδ hsF hTc hJB hsX hδ₄ hηn hηn' hηr hh hh2 hK hu hud hκu ha hsc hsize
    ηc ε₁ a₀ hKη hκη huε hε₁ hηc hηn₀ hδε hg ha₀ ha₀1 hm1 hm2 hm22 hUb hsc2 hsurv0 hpr havn0
  obtain ⟨Ob, O, hOO, j₀, F, J, hDc, hOc, -, hlightO, hflag, hexp, hres, hJm, hJc, hJM, hac, hcov, hJmax,
    hFexp, hbal, hcl⟩ := hSR
  subst hDc
  have hOd : O.card = d := hOc.trans hd
  subst hOd
  subst hmd
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn₃ : n₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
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
  have hWr : ((Wo.filter fun q => q.1 ∈ Uo).card : ℝ) ≤
      2 ^ ((n : ℝ) - 3 * (δ * n) / 4) * 2 ^ t * 2 ^ (n - O.card) := by
    have : ((Wo.filter fun q => q.1 ∈ Uo).card : ℝ) ≤ Uo.card * 2 ^ (n - O.card) := by
      exact_mod_cast hWo
    exact this.trans (mul_le_mul_of_nonneg_right hUo (by positivity))
  have havn : 8 * (((n - O.card : ℕ) : ℝ) + 1) * ((Wo.filter fun q => q.1 ∈ Uo).card : ℝ) +
      Uo.card + 4 * Jmax / 2 ^ (n - O.card) < 2 ^ O.card / 100 := by
    have := mul_le_mul_of_nonneg_left hWr (by positivity : (0 : ℝ) ≤ 8 * (((n - O.card : ℕ) : ℝ) + 1))
    linarith
  -- prescribed pairs along the outer directions
  have hpairs : ∀ i : Fin O.card, 32 * (pairsDir Po i : ℝ) ≤ β' * 2 ^ O.card * 2 ^ (n - O.card) := by
    intro i
    have h1 := pairsDir_le O Pn Mn Nw hsupp i
    have h2 := hlightO i
    have e : (univ.filter fun x => Mn.Adj x (flip (outO O i) x)) =
        univ.filter fun x => M.Adj x (flip (outO O i) x) := by
      apply filter_congr; intro x _; simp [hMn]
    rw [e] at h1
    have h3 : (pairsDir Po i : ℝ) ≤ (univ.filter fun x => M.Adj x (flip (outO O i) x)).card +
        Nw.card := by exact_mod_cast h1
    have h4 : (Nw.card : ℝ) ≤ 2 * Jmax := by exact_mod_cast hNw
    linarith
  -- rows with an available rung
  have havail : ∀ i, i ∉ (∅ : Finset (Fin (n - O.card))) → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      8 * (n - O.card + 1) * (Wo.filter fun q => q.1 ∈ Uo).card < (rowsAvail Po Uo i s).card := by
    intro i _ s hs
    have h1 := avail_count hm22 Po Uo i hs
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
  have hsc' : 2 * O.card * Uo.card ≤ sc := by
    have : ((2 * O.card * Uo.card : ℕ) : ℝ) ≤ sc := by
      push_cast
      exact (mul_le_mul_of_nonneg_left hUo (by positivity)).trans hsc2
    exact_mod_cast this
  have hεc1 : ε₁ ≤ 1 := by
    have : 0 ≤ u / dem := div_nonneg hu.le hdem.le
    linarith
  have hm0 : (0 : ℝ) < 2 ^ (n - O.card) := by positivity
  exact hCN n hn₃ δ hδ M O a₀ hCI hMF hm1 hm2 (hUo.trans hUb) hg hηc hηn₀
    (by rw [div_mul_cancel₀ _ hm0.ne']; exact hδε)
    (div_le_one_of_le₀ (hεc1.trans (one_le_pow₀ (by norm_num))) hm0.le) ha₀ ha₀1 havail
    (fun X hXU hXc => hsurv X hXU (hXc.trans hsc')) hpairs

end X1362
