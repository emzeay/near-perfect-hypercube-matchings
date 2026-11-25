import X1362.SR7

/-!
# Weak axis, part 5: the finish-ready forest when the axis `j` is weak

`X1362-proof.md` l. 3176–3187, 3300–3305: when the axis `j` of the survivor output is a weak
axis of `M` (more than `99/100 · 2^n/4` labels of one phase matched along `j`), the repair is
run on the two `j`-slabs separately (`slab_repair`) with the common reserve, the clock input
comes from `clockIn_of_repair_weak'` with `J = {j₀}`, and `finishReady_of_clock_num` gives
the finish-ready forest (**`finishReady_of_survReady_weak_num`**). The moment `j₀` of the
internal labels vanishes by the exact slab balance (`internal_moment_k`); the class
assignments keep the `j` bit, so the survivor assignment is transverse
(`w1_of_classes_weak`); no axis other than `j` is weak (`noweak_other`).
-/

namespace X1362

open Finset SimpleGraph Real

set_option maxHeartbeats 8000000 in
open Classical in
/-- **A finish-ready forest from the survivor output when `j` is a weak axis, with the clock and
finish numerics discharged.** -/
theorem finishReady_of_survReady_weak_num (hBB : BonamiBeckner) (hHax : HaxellIT) (Kd : ℕ) (hKd : 1 ≤ Kd)
    {β' C : ℝ} (hβ : 0 < β') (hC : 0 < C) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Cm₀ : ℝ, 0 < Cm₀ ∧ ∀ Cm : ℝ, Cm₀ ≤ Cm → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ δ : ℝ, δ = (n : ℝ) ^ (-ε) →
    ∀ (M : (cubeGraph n).Subgraph) (j : Fin n) (D t d m sF₀ sF b sc Jmax sX : ℕ) (ηr dem u κ lamO : ℝ),
    M.IsMatching → SurvReady M j D t sF₀ sF b sc Jmax sX ηr dem u κ lamO → D + t = d → n - d = m →
    -- `j` is a weak axis
    ∀ c₀ : Bool, 99 / 100 * ((2 : ℝ) ^ n / 4) <
      (((phaseSet j c₀).filter fun x => M.Adj x (flip j x)).card : ℝ) →
    -- the repair interface (`repair_numerics`)
    ∀ (h K a : ℕ) (δ₄ ηn : ℝ),
    (t : ℝ) ≤ n * δ ^ 20 → (m : ℝ) + 1 ≤ δ⁻¹ → (sF : ℝ) ≤ 2 * δ ^ 40 * D →
    n * δ ^ 30 ≤ ((n - 1 - D : ℕ) : ℝ) →
    2 * (Jmax : ℝ) ≤ (n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n) →
    (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) ≤ sX → δ ^ 4 ≤ δ₄ →
    2 * (Jmax : ℝ) ≤ ηn * 2 ^ (n - 1) → ηn ≤ (n : ℝ) ^ B * 2 ^ (-(δ * n)) →
    ηr ≤ (m + 1) * 2 * δ ^ 40 →
    0 < h → 2 * h ≤ n - 1 - D → δ⁻¹ ^ 5 / n ≤ (K : ℝ) / h →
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
  obtain ⟨n₁, hSL⟩ := slab_repair hε0 hε1 hB
  obtain ⟨n₂, hCR⟩ := closure_regime hε0 hε1 (B := B + 3) (C := 2 * 10 ^ 24) (by linarith) (by norm_num)
  refine ⟨max (max n₁ n₂) (max n₃ 3), ?_⟩
  intro n hn δ hδ M j D t d m sF₀ sF b sc Jmax sX ηr dem u κ lamO hM hSR hd hmd c₀ hw
    h K a δ₄ ηn ht hmδ hsF hTc hJB hsX hδ₄ hηn hηn' hηr hh hh2 hK hu hud hκu ha hsc hsize
    ηc ε₁ a₀ hKη hκη huε hε₁ hηc hηn₀ hδε hg ha₀ ha₀1 hm1 hm2 hm22 hUb hsc2 hsurv0 hpr havn0
  obtain ⟨Ob, O, hOO, j₀, F, J, hDc, hOc, hj, hlightO, hflag, hexp, hres, hJm, hJc, hJM, hac, hcov, hJmax,
    hFexp, hbal, hcl⟩ := hSR
  subst hDc
  have hOd : O.card = d := hOc.trans hd
  subst hOd
  subst hmd
  subst hj
  have hn₁ : n₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₂ : n₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : 3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := by omega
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
    surv_box hn1 hM Ob O hOO hJm hJc hJM hac hcov (inO O j₀) hbal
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

  have hNwP : ∀ x y, Pn.Adj x y → ¬ Mn.Adj x y → x ∈ Nw := fun x y hxy hm =>
    Finset.mem_filter.mpr ⟨hxy.1, y, hxy, hm⟩
  have hPm : IsMatchingGraph Pn := hPD0.pairing.isMatchingGraph
  have hw' : 99 / 100 * ((2 : ℝ) ^ n / 4) <
      ((phaseSet (inO O j₀) c₀).filter fun x => Mn.Adj x (flip (inO O j₀) x)).card := by
    have e : ((phaseSet (inO O j₀) c₀).filter fun x => Mn.Adj x (flip (inO O j₀) x)) =
        (phaseSet (inO O j₀) c₀).filter fun x => M.Adj x (flip (inO O j₀) x) := by
      apply filter_congr; intro x _; simp [hMn]
    rw [e]; exact hw
  -- the repair hypotheses on the two slabs
  have hXs := fun s => hSL n hn₁ δ hδ Ob O hOO j₀ F Wn Pn Mn Nw t sF Jmax sX h K c₀ ηr dem u κ δ₄ ηn
    hOc hn3 hPm hMg hNwP hNw hI (fun x => (hflag x).2) hFexp hres hbal hcl hw' ht hmδ hsF hTc hJB hsX
    hδ₄ hηn hηn' hηr hh hh2 hK hu hud hκu s
  choose X hXF hXsF hXK hXP hXI hXseed using hXs
  -- the seed and the closure
  set Cb₀ := seedBound (X false) + seedBound (X true) with hCb₀def
  have hCb0b : (Cb₀ : ℝ) ≤ 2 * 10 ^ 24 * (n : ℝ) ^ (B + 3) * 2 ^ ((n : ℝ) - δ * n) := by
    have e3 : (n : ℝ) ^ (B + 3) = (n : ℝ) ^ B * (n : ℝ) ^ 3 := by
      rw [Real.rpow_add hnpos]; norm_num
    have h1 := hXseed false
    have h2 := hXseed true
    have h3 : (10 : ℝ) ^ 24 * (n : ℝ) ^ 3 * (2 * Jmax) ≤
        10 ^ 24 * (n : ℝ) ^ 3 * ((n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n)) := by gcongr
    have : (Cb₀ : ℝ) = (seedBound (X false) : ℝ) + seedBound (X true) := by
      rw [hCb₀def]; push_cast; ring
    rw [this, e3]
    nlinarith
  obtain ⟨haδ, hCb₀Cb, hCbb, hclos⟩ :=
    hCR n hn₂ δ hδ Ob.card (n - O.card) t sF a sc Cb₀ (by omega) ht hmδ hsF ha hsc hCb0b
  set Cb := ⌈16 * (Cb₀ : ℝ) / δ⌉₊ with hCbdef
  -- the moments of the internal labels
  have hbalw : ∀ k, KeptMom ({j₀} : Finset (Fin (n - O.card))) k →
      ∑ q ∈ (Wn.map (splitO O).toEmbedding)ᶜ, moment q.1 q.2 k = 0 := by
    intro k hk
    rcases hk with rfl | ⟨j', hj', rfl⟩
    · exact hbalc none (Or.inl rfl)
    · rw [mem_singleton] at hj'
      rw [hj']
      have hre : ∑ q ∈ (Wn.map (splitO O).toEmbedding)ᶜ, moment q.1 q.2 (some j₀) =
          ∑ u ∈ Wnᶜ, psg u * zsgn (u (inO O j₀)) := by
        symm
        apply Finset.sum_equiv (splitO O)
        · intro u
          simp only [mem_compl, mem_map_equiv, Equiv.symm_apply_apply]
        · intro u _
          simp only [moment]
          rw [psgn_splitO, psgn_eq_psg, splitO_snd]
      rw [hre]
      exact internal_moment_k (by omega) Wn (inO O j₀) hbal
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
  obtain ⟨U, hUC, hUF, w, hCI, hcert⟩ := clockIn_of_repair_weak' hBB hOO j₀ X F hXF a b sc Cb₀ Cb
    (by rw [hXsF]; exact haδ) le_rfl hCb₀Cb (by rw [hXsF]; exact hclos) hexp hPDc hFp
    (fun s p q => by rw [hXP, comap_adj, splitO_symm_slabBox, splitO_symm_slabBox])
    (fun s p => by rw [hXI, not_not, mem_map_equiv, splitO_symm_slabBox])
    hbalw (η := ηc) (ε₁ := ε₁) (g := sF₀) (fun s => by rw [hXK]; exact hKη) hε₁
    (fun x => (hflag x).1)
    (fun U hUC hUF => w1_of_classes_weak hOO j₀ Wn Pn F hdem hκη huε hcl U hUF (hsizeU U hUC))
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
  have havail : ∀ i, i ∉ ({j₀} : Finset (Fin (n - O.card))) → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      8 * (n - O.card + 1) * (Wo.filter fun q => q.1 ∈ Uo).card < (rowsAvail Po Uo i s).card := by
    intro i hi s hs
    have h1 := avail_count hm22 Po Uo i hs
    obtain ⟨c, hc⟩ := rungsSigned_le O Pn Mn Nw hsupp i hs
    have hik : inO O i ≠ inO O j₀ := fun e => hi (mem_singleton.mpr (inO_injective O e))
    have h3 := noweak_other Mn hMg hn3 (inO O j₀) c₀ hw' (inO O i) hik c
    set Q := (univ.filter fun q : Cube O.card × Cube (n - O.card) =>
      moment q.1 q.2 (some i) = s ∧ Po.Adj q (q.1, flip i q.2)).card
    have hc' : (Q : ℝ) ≤ 2 * (99 / 100 * (2 ^ n / 4)) + 2 * Jmax := by
      have h4 : (Q : ℝ) ≤ 2 * (((phaseSet (inO O i) c).filter fun x =>
          Mn.Adj x (flip (inO O i) x)).card : ℝ) + Nw.card := by exact_mod_cast hc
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
