import X1362.SG1

/-!
# Survivor assembly, stage G2: the assignment conjunct of `SurvReady`

`X1362-proof.md` l. 3123–3160. For the actual forest `M ⊔ J''` after
rearming and switching (`survivor_forest`), with `J = selJ` the selected
matching at the sampled outcome `ω`, the sampled exposure `eS = exF`, the
test weights `G = Gt` with the outbound and inbound bounds of `run_tests`,
and the per-class minimizers of `choose_Z`, every small live nonreserve
source class has the strict outward assignment (**`assign_conj`**), in the
exact form of the last conjunct of `SurvReady`.

The losses feeding `final_classes`:
* changed neighbours (`card_changed_le`): rearming `(n - |Ob|) + 2 kt`, new
  receivers `⌊ξ n1⌋` (receiver load test on `nbrS`), switched arms
  `⌊θd⌋ + 1` (arms and other arms of switched holes are erased labels);
* fixed neighbours `⌊θd⌋` (the footprint bound `FixedPart.nbr_le`);
* reserve neighbours `(n - |Ob|) + sF` (`card_nbr_res_le`);
* at most one partner (the end pairing is a matching).
-/

namespace X1362

open Finset SimpleGraph ErasedChart

variable {d : ℕ}

set_option maxHeartbeats 4000000 in
open Classical in
/-- **The assignment conjunct of `SurvReady`** for the actual forest. -/
theorem assign_conj {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M)
    (j : Fin (d + 1)) {Om : Finset (Cube d)} {β : ℝ} {pp : Lab d → ℝ}
    (W : (chartOf M hM j Om).PWit β pp) (w' : Lab d → Lab d → ℝ)
    (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
    (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
    (hws : ∀ a b, 0 < w' a b → 0 < W.p a b) (H : Finset (Lab d ⊕ Lab d))
    (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) {arm : Lab d → Lab d}
    {m : ℕ} {θd : ℝ} {Sw : Finset (Lab d)} (hF : (chartOf M hM j ∅).FixedPart m θd Om arm Sw)
    -- the reserve on the actual sample
    (Ob : Finset (Fin (d + 1))) (F : Finset (Cube Ob.card)) {sF kt : ℕ}
    (hsF : ∀ x, (flagD F x).card ≤ sF)
    (htag : ∀ v, ((tagA Ob (selJ hM j Om (rfOf par dep hdep H) L ω arm) v).filter fun z => z ∈ F).card < kt)
    -- the actual forest after rearming and switching
    (J'' : SimpleGraph (Cube (d + 1))) (hJ'' : IsMatchingGraph J'')
    (hMJ'' : ∀ x y, J''.Adj x y → ¬ M.spanningCoe.Adj x y) (hac'' : (M.spanningCoe ⊔ J'').IsAcyclic)
    (hsat'' : ∀ h ∈ holes M, ∃ u, J''.Adj h u)
    (r : Cube (d + 1) → Cube (d + 1)) (Cand : Cube (d + 1) → Finset (Cube (d + 1)))
    (hcand : ∀ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M)
        (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F), ∀ c ∈ Cand h,
      (cubeGraph (d + 1)).Adj h c ∧ c ∉ holes M ∧
        (∀ u, ¬ (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj c u) ∧
        c ∉ (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F))
    (hr : ∀ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M)
        (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F), r h ∈ Cand h)
    {ξ : ℝ} {n1 : ℕ}
    (hload : ∀ y, (((SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M)
        (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F)).filter
        fun h => r h ∈ nbrS y).card : ℝ) < ξ * n1)
    (A : Finset (Lab d)) (hA : A ⊆ Sw)
    (hchg : ∀ v, ((∃ y, J''.Adj v y) ↔ (∃ y, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj v y)) ∨
      v ∈ chg (selJ hM j Om (rfOf par dep hdep H) L ω arm)
        (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F) ∨
      (∃ h ∈ SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M)
        (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F), r h = v) ∨
      ∃ u ∈ A, v = (labEquiv j).symm (arm u) ∨ v = (labEquiv j).symm ((chartOf M hM j ∅).oth arm u))
    -- the per-class minimizers (`choose_Z`) on the targets outside `T*`
    (Z : Finset (Lab d)) {κ u e : ℝ} (sBig sX : ℕ)
    (hcls : ∀ (s : Bool) (p : ZMod 2), ∃ Zc : Finset (SrcCls d s p), (∀ a ∈ Zc, a.1 ∈ Z) ∧
      (∀ a : SrcCls d s p, a.1 ∈ Z → a ∈ Zc) ∧ Zc.card + sX ≤ sBig ∧
      ∀ X' : Finset (SrcCls d s p), (Zc ∪ X').card ≤ sBig →
        (1 + 4 * e) * (X' \ Zc).card ≤ gT adjC κ u ((chartOf M hM j Om).Tstar w') (Zc ∪ X') -
          gT adjC κ u ((chartOf M hM j Om).Tstar w') Zc)
    -- the nominal weights and the test outputs (`run_tests`)
    {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hgm : ∀ x y, g x y ≤ 8 / d)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hgs : ∀ x y, g x y ≠ 0 → x ∈ Z.filter (chartOf M hM j Om).Act ∧ (chartOf M hM j Om).Act y ∧
      ∃ i, y = flipL (some i) x)
    {cf Nmin : ℝ} (hcf : 0 ≤ cf) (hN0 : 0 < Nmin)
    (hN : ∀ x ∈ Z, ¬ (chartOf M hM j Om).Act x → ((chartOf M hM j Om).actN x).Nonempty →
      Nmin ≤ ((chartOf M hM j Om).actN x).card)
    {q : ℕ} {eT tw : ℝ}
    (hTa : ∀ x0 ∈ Z, (chartOf M hM j Om).Act x0 → 1 + 16 * eT - tw - 1 / q * ∑ y, W.gn g x0 y ≤
        ∑ y, (chartOf M hM j Om).Gt W g Z cf x0 y * (chartOf M hM j Om).exF (rfOf par dep hdep H) L ω y)
    (hTf : ∀ x0 ∈ Z, ¬ (chartOf M hM j Om).Act x0 → ((chartOf M hM j Om).actN x0).Nonempty →
      cf * (1 - 1 / (q * β)) - tw ≤
        ∑ y, (chartOf M hM j Om).Gt W g Z cf x0 y * (chartOf M hM j Om).exF (rfOf par dep hdep H) L ω y)
    (hTi : ∀ y0, (chartOf M hM j Om).Act y0 →
      ∑ x', (chartOf M hM j Om).Gt W g Z cf x' y0 * (chartOf M hM j Om).exF (rfOf par dep hdep H) L ω x' ≤
        1 - 16 * eT + tw + 1 / q * ∑ x', W.gn g x' y0 +
          ∑ x' ∈ Z.filter (fun x => ¬ (chartOf M hM j Om).Act x),
            fixedRow ((chartOf M hM j Om).actN x') W.nomb cf y0)
    -- numerics
    {dZ0 u0 ℓ1 ℓ2 ℓ dem : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u)
    (hgmκ : max (8 / d / β ^ 2) (cf / (Nmin * β)) ≤ κ) (hθ : θd < d)
    (hdZa : dZ0 ≤ 1 + 16 * eT - tw - 1 / q * (d * (8 / d / β ^ 2)))
    (hdZf : dZ0 ≤ cf * (1 - 1 / (q * β)) - tw)
    (hu0a : 1 - 16 * eT + tw + 1 / q * (d * (8 / d / β ^ 2)) + ⌊θd⌋₊ * (cf / (Nmin * β)) ≤ u0)
    (hu00 : 0 ≤ u0)
    (hℓ1 : ((((d + 1 - Ob.card) + 2 * kt + ⌊ξ * n1⌋₊ + (⌊θd⌋₊ + 1)) + ⌊θd⌋₊ +
      ((d + 1 - Ob.card) + sF) + 1 : ℕ) : ℝ) ≤ ℓ1)
    (hℓ2 : ((((d + 1 - Ob.card) + 2 * kt + ⌊ξ * n1⌋₊ + (⌊θd⌋₊ + 1)) + ⌊θd⌋₊ : ℕ) : ℝ) ≤ ℓ2)
    (hℓ : ((((d + 1 - Ob.card) + sF) + 1 : ℕ) : ℝ) ≤ ℓ)
    (hdem0 : 0 ≤ dem) (hdemZ : dem ≤ dZ0 - max (8 / d / β ^ 2) (cf / (Nmin * β)) * ℓ1)
    (hdemX : dem ≤ 1 + 4 * e - κ * ℓ)
    (hu0 : u0 + max (8 / d / β ^ 2) (cf / (Nmin * β)) * ℓ2 ≤ u) :
    ∀ (s p : Bool) (X : Finset (Cube (d + 1))),
      (∀ x ∈ X, x ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob x).1 ∉ F ∧ x j = s ∧ decide (IsEven x) = p) →
      X.card ≤ sX →
      ∃ g : Cube (d + 1) → Cube (d + 1) → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph (d + 1)).Adj x y ∧ y j = x j ∧
          y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob y).1 ∉ F ∧
          ¬ (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')).Adj x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u) := by
  -- the fixed part
  have harmJ : ∀ u ∈ (chartOf M hM j Om).fixedH Om, (arm u = cap u ∨ arm u = (chartOf M hM j Om).rrcv u) ∧ (arm u).2 ∈ Om ∧ (chartOf M hM j Om).Cov (arm u) :=
    hF.arm_mem
  have hJc : (selJ hM j Om (rfOf par dep hdep H) L ω arm) ≤ cubeGraph (d + 1) := selJ_le hM j Om W w' par dep hdep hpp hws H L ω arm harmJ
  have hθ0 : 0 ≤ θd := le_trans (by positivity) (hF.nbr_le (false, fun _ => false))
  have hfloor : ⌊θd⌋₊ < d := by
    have h1 : (⌊θd⌋₊ : ℝ) < d := (Nat.floor_le hθ0).trans_lt hθ
    exact_mod_cast h1
  have hOm : ∀ v : Lab d, (univ.filter fun i : Fin d => flip i v.2 ∈ Om).card ≤ ⌊θd⌋₊ := by
    intro v
    apply Nat.le_floor
    refine le_trans ?_ (hF.nbr_le v)
    exact_mod_cast card_le_card (fun i hi => Finset.mem_filter.mpr ⟨mem_univ _,
      mem_union_left _ (Finset.mem_filter.mp hi).2⟩)
  have hfixL : ∀ y : Lab d, (univ.filter fun x => adjT y x ∧ ¬ (chartOf M hM j Om).Act x).card ≤ ⌊θd⌋₊ :=
    fun y => (card_adjT_inact_le (chartOf M hM j Om) y).trans (hOm y)
  -- the end pairing is a matching
  have hMg := isMatchingGraph_spanningCoe hM.1
  have hd : Disjoint M.spanningCoe J'' := by
    rw [disjoint_iff_inf_le]; intro x y ⟨h1, h2⟩; exact hMJ'' x y h2 h1
  have hPm : IsMatchingGraph (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')) :=
    (pathData_exposedBy hMg hJ'' hd hac'' (fun v => cover_of_sat hM hsat'' v)).pairing.isMatchingGraph
  have hpar : ∀ x : Cube (d + 1), (univ.filter fun k : Fin (d + 1) => (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')).Adj x (flip k x)).card ≤ 1 :=
    fun x => card_flip_partner_le hPm x
  have hres : ∀ x : Cube (d + 1),
      (univ.filter fun k : Fin (d + 1) => (splitO Ob (flip k x)).1 ∈ F).card ≤ (d + 1 - Ob.card) + sF :=
    fun x => (card_flip_res_le Ob F x).trans (card_nbr_res_le Ob F hsF x)
  -- the changed set
  have hchg' : ∀ v, ((∃ y, J''.Adj v y) ↔ (∃ y, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj v y)) ∨ v ∈ chg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F) ∨ (∃ h ∈ (SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F)), r h = v) ∨
      v ∈ (univ.filter fun v : Cube (d + 1) => (labEquiv j v).2 ∈ Om) := by
    intro v
    rcases hchg v with h | h | h | ⟨a, ha, hv⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · refine Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩)))
      have haS := hF.sw_sub (hA ha)
      rcases hv with rfl | rfl
      · rw [Equiv.apply_symm_apply]; exact (hF.arm_mem a haS).2.1
      · rw [Equiv.apply_symm_apply]
        unfold ErasedChart.oth
        split_ifs
        · exact (hF.sw_mem a (hA ha)).2
        · exact (hF.sw_mem a (hA ha)).1
  have hCh : ∀ x : Cube (d + 1), (splitO Ob x).1 ∉ F →
      (univ.filter fun k : Fin (d + 1) => Chd (selJ hM j Om (rfOf par dep hdep H) L ω arm) J'' (flip k x)).card ≤
        (d + 1 - Ob.card) + 2 * kt + ⌊ξ * n1⌋₊ + (⌊θd⌋₊ + 1) := by
    intro x hx
    have h := card_changed_le Ob hJc F htag (SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F)) r (univ.filter fun v : Cube (d + 1) => (labEquiv j v).2 ∈ Om) hchg' x hx (Γrec := ⌊ξ * n1⌋₊)
      (Γarm := ⌊θd⌋₊ + 1) (Nat.le_floor (hload x).le) (by
        refine le_trans (card_le_card ?_) ((card_flip_tag_le j Om x).trans
          (Nat.add_le_add_right (hOm _) 1))
        intro i hi
        exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2⟩)
    convert h using 3
    exact Iff.rfl
  -- the sampled exposure
  have hS1 : ∀ v, (chartOf M hM j Om).Act v → ¬ (chartOf M hM j Om).Hole v → ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) v = 1 → ¬ ∃ z, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj ((labEquiv j).symm v) z := by
    intro v ha hnh he1
    have hi := selJ_iff_not_expo hM j Om W w' par dep hdep hpp hws H L ω arm harmJ
      (x := (labEquiv j).symm v) (by rw [Equiv.apply_symm_apply]; exact ha)
    rw [Equiv.apply_symm_apply] at hi
    intro hJ
    have hne := hi.mp hJ
    simp only [ErasedChart.exF, hnh, hne, ↓reduceIte] at he1
    norm_num at he1
  have hS0 : ∀ v, (chartOf M hM j Om).Act v → ¬ (chartOf M hM j Om).Hole v → ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) v = 0 → ∃ z, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj ((labEquiv j).symm v) z := by
    intro v ha hnh he0
    have hi := selJ_iff_not_expo hM j Om W w' par dep hdep hpp hws H L ω arm harmJ
      (x := (labEquiv j).symm v) (by rw [Equiv.apply_symm_apply]; exact ha)
    rw [Equiv.apply_symm_apply] at hi
    apply hi.mpr
    intro hex
    simp only [ErasedChart.exF, hnh, hex, ↓reduceIte] at he0
    norm_num at he0
  have hSh : ∀ v, (chartOf M hM j Om).Hole v → ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) v = 1 := by
    intro v hh; simp only [ErasedChart.exF, hh, ↓reduceIte]
  have heS : ∀ v, ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) v = 0 ∨ ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) v = 1 := by
    intro v; simp only [ErasedChart.exF]; split_ifs <;> simp
  -- outside `T*`
  have hT : ∀ y, y ∉ ((chartOf M hM j Om).Tstar w') → (splitO Ob ((labEquiv j).symm y)).1 ∉ F →
      ¬ ∃ z, J''.Adj ((labEquiv j).symm y) z := by
    intro y hy hyF
    refine unmatched_of_notT j ((chartOf M hM j Om).Tstar w') (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F) (SFR.retarg (selJ hM j Om (rfOf par dep hdep H) L ω arm) (holes M) (univ.filter fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F)) r (univ.filter fun v : Cube (d + 1) => (labEquiv j v).2 ∈ Om) ?_ ?_ ?_ hchg' (by rw [Equiv.apply_symm_apply]; exact hy)
      (by rw [Finset.mem_filter]; exact fun h => hyF h.2)
    · intro v z hvz
      exact JL_mem_Tstar (C := chartOf M hM j Om) w' par dep hdep hpp H L ω (fun u hu => (harmJ u hu).2.1) hvz
    · intro h hh
      refine mem_Tstar.mpr (Or.inr (Or.inr ⟨labEquiv j h, ?_, ?_⟩))
      · exact (chartOf_not_cov_iff hM j Om h).mpr (Finset.mem_filter.mp hh).1
      · exact (labEquiv_adj_iff j).mpr (hcand h hh (r h) (hr h hh)).1
    · intro v hv
      exact mem_Tstar.mpr (Or.inr (Or.inl (fun ha => ha (Finset.mem_filter.mp hv).2)))
  -- the test weights
  have hsA : ∀ x y, g x y ≠ 0 → (chartOf M hM j Om).Act x ∧ (chartOf M hM j Om).Act y := fun x y h =>
    ⟨(Finset.mem_filter.mp (hgs x y h).1).2, (hgs x y h).2.1⟩
  have hadj : ∀ x y, g x y ≠ 0 → adjT x y := fun x y h => (hgs x y h).2.2
  have hG0 := Gt_nonneg W hg0 hβ0 hβ1 hsA hcf (Z := Z)
  have hGm := Gt_le W hg0 hgm hβ0 hβ1 hsA hcf hN0 hN
  have hGs : ∀ x y, (chartOf M hM j Om).Gt W g Z cf x y ≠ 0 → x ∈ Z ∧ adjT x y := by
    intro x y h
    refine ⟨?_, Gt_supp W (fun x y h => (hgs x y h).2.2) x y h⟩
    by_contra hz
    apply h
    unfold ErasedChart.Gt
    split_ifs with ha
    · exact gn_eq_zero W (by by_contra h'; exact hz (Finset.mem_filter.mp (hgs x y h').1).1)
    · rfl
  have hout : ∀ x ∈ Z, dZ0 ≤ ∑ y, (chartOf M hM j Om).Gt W g Z cf x y * ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) y := by
    intro x hx
    by_cases ha : (chartOf M hM j Om).Act x
    · refine le_trans ?_ (hTa x hx ha)
      have h1 := sum_gn_row_le W hg0 hgm hβ0 hβ1 hsA hadj x
      have hq0 : (0 : ℝ) ≤ 1 / q := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hq0]
    · have hne : ((chartOf M hM j Om).actN x).Nonempty := by
        by_contra hne
        rw [not_nonempty_iff_eq_empty] at hne
        have hsub : (univ.filter fun y => adjT x y) ⊆ univ.filter fun y => adjT x y ∧ ¬ (chartOf M hM j Om).Act y := by
          intro y hy
          refine Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hy).2, fun hay => ?_⟩
          have hm : y ∈ (chartOf M hM j Om).actN x := Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hy).2, hay⟩
          rw [hne] at hm; exact absurd hm (Finset.notMem_empty _)
        have h1 := card_le_card hsub
        rw [card_adjT_eq] at h1
        have h2 := h1.trans (hfixL x)
        omega
      exact hdZf.trans (hTf x hx ha hne)
  have hin : ∀ y, ∑ x, (chartOf M hM j Om).Gt W g Z cf x y * ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) x ≤ u0 := by
    intro y
    by_cases ha : (chartOf M hM j Om).Act y
    · refine le_trans (hTi y ha) ?_
      have h1 := sum_gn_col_le W hg0 hgm hβ0 hβ1 hsA hadj y
      have h2 := sum_fixedRow_col_le W hβ0 hβ1 hcf hN0 hN hfixL y
      have hq0 : (0 : ℝ) ≤ 1 / q := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hq0]
    · have h0 : ∀ x, (chartOf M hM j Om).Gt W g Z cf x y * ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) x = 0 := by
        intro x
        have : (chartOf M hM j Om).Gt W g Z cf x y = 0 := by
          unfold ErasedChart.Gt
          split_ifs with hx hz
          · exact gn_eq_zero W (by by_contra h'; exact ha (hsA x y h').2)
          · unfold fixedRow
            have : y ∉ (chartOf M hM j Om).actN x := fun hy => ha (Finset.mem_filter.mp hy).2.2
            simp only [this, ↓reduceIte]
          · rfl
        rw [this, zero_mul]
      rw [sum_eq_zero fun x _ => h0 x]; exact hu00
  -- the losses
  have hL1 : ∀ x ∈ Z, ((labEquiv j).symm x ∈ exposedBy M.spanningCoe J'' ∧
      (splitO Ob ((labEquiv j).symm x)).1 ∉ F) →
      ((univ.filter fun y => adjT x y ∧ ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) y = 1 ∧
        ¬ ((labEquiv j).symm y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob ((labEquiv j).symm y)).1 ∉ F ∧
          ¬ (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')).Adj ((labEquiv j).symm x) ((labEquiv j).symm y))).card : ℝ) ≤ ℓ1 := by
    intro x _ hlive
    have h := loss_out hM j Om (selJ hM j Om (rfOf par dep hdep H) L ω arm) J'' Ob F (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')) ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) x hS1 (hCh _ hlive.2) (hfixL x) (hres _) (hpar _)
    exact le_trans (by exact_mod_cast h) hℓ1
  have hL2 : ∀ y, (∃ x, (labEquiv j).symm y ∈ exposedBy M.spanningCoe J'' ∧
      (splitO Ob ((labEquiv j).symm y)).1 ∉ F ∧ ¬ (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')).Adj ((labEquiv j).symm x) ((labEquiv j).symm y)) →
      (((Z.filter fun x => adjT x y ∧ ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) x = 0 ∧ ((labEquiv j).symm x ∈ exposedBy M.spanningCoe J'' ∧
        (splitO Ob ((labEquiv j).symm x)).1 ∉ F))).card : ℝ) ≤ ℓ2 := by
    rintro y ⟨x, -, hyF, -⟩
    have h := loss_in (hM := hM) (j := j) (Om := Om) (J := selJ hM j Om (rfOf par dep hdep H) L ω arm) (J'' := J'') (Ob := Ob) (F := F) (eS := (chartOf M hM j Om).exF (rfOf par dep hdep H) L ω)
      Z y hS0 hSh (hCh _ hyF) (hfixL y)
    exact le_trans (by exact_mod_cast h) hℓ2
  have hL : ∀ x, ((labEquiv j).symm x ∈ exposedBy M.spanningCoe J'' ∧
      (splitO Ob ((labEquiv j).symm x)).1 ∉ F) →
      ((((chartOf M hM j Om).Tstar w')ᶜ.filter fun y => adjT x y ∧
        ¬ ((labEquiv j).symm y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob ((labEquiv j).symm y)).1 ∉ F ∧
          ¬ (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')).Adj ((labEquiv j).symm x) ((labEquiv j).symm y))).card : ℝ) ≤ ℓ := by
    intro x _
    have h := loss_new (M := M) (j := j) (J'' := J'') (Ob := Ob) (F := F) (Pn := endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')) ((chartOf M hM j Om).Tstar w') x hT
      (hres _) (hpar _)
    exact le_trans (by exact_mod_cast h) hℓ
  have hgm0 : 0 ≤ (max (8 / d / β ^ 2) (cf / (Nmin * β))) := le_trans (by positivity) (le_max_left _ _)
  have key := final_classes j
    (fun x y => y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob y).1 ∉ F ∧ ¬ (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')).Adj x y)
    (fun x => x ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob x).1 ∉ F)
    hκ hu hgmκ hgm0 ((chartOf M hM j Om).Tstar w') sBig sX Z hcls ((chartOf M hM j Om).Gt W g Z cf) hG0 hGm hGs ((chartOf M hM j Om).exF (rfOf par dep hdep H) L ω) heS hout hin
    (fun x hx hl => by convert hL1 x hx hl) (fun y hy => by convert hL2 y hy)
    (fun x hl => by convert hL x hl) hdem0 hdemZ hdemX hu0
  intro s p X hX hXc
  obtain ⟨g', h1, h2, h3, h4, h5⟩ := key s p X
    (fun x hx => ⟨⟨(hX x hx).1, (hX x hx).2.1⟩, (hX x hx).2.2⟩) hXc
  exact ⟨g', h1, h2, h3, h4, h5⟩

end X1362
