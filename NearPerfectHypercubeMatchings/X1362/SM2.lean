import X1362.SM1

/-!
# Survivor master theorem, part 2: auxiliary bounds

* `card_holes_eq_two_mul`: `|holes M| = 2k` when there are `k` holes of each parity;
* `sum_p_le_optP`: the total preparatory weight is the optional weight plus at most one unit
  per active hole;
* `card_actN_ge`, `card_poolC_ge`: the footprint bounds `d - ⌊θd⌋` on the active transverse
  neighbours of a label and on the receiver pool of an old hole;
* `choose_Z_all`: the per-class minimizers of `choose_Z`, combined into one set `Z` of labels,
  in the exact form required by `assign_conj`.
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
lemma card_holes_eq_two_mul {M : (cubeGraph (d + 1)).Subgraph} {k : ℕ}
    (hk0 : ((holes M).filter fun x => parity x = 0).card = k)
    (hk1 : ((holes M).filter fun x => parity x = 1).card = k) : (holes M).card = 2 * k := by
  rw [← card_filter_add_card_filter_not (s := holes M) (fun x => parity x = 0)]
  have e : ((holes M).filter fun x => ¬ parity x = 0) = (holes M).filter fun x => parity x = 1 := by
    apply filter_congr; intro x _
    have : ∀ z : ZMod 2, ¬ z = 0 ↔ z = 1 := by decide
    exact this _
  rw [e, hk0, hk1]; ring

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

open Classical in
lemma sum_row_hole (W : C.PWit β pp) (x : Lab d) :
    ∑ y, (if C.Hole x then W.p x y else 0) = if C.Hole x ∧ lpar x = 0 then 1 else 0 := by
  by_cases hh : C.Hole x
  · by_cases h0 : lpar x = 0
    · simp only [hh, h0, and_self, ↓reduceIte]; exact W.phole0 x hh h0
    · simp only [hh, ↓reduceIte, h0, and_false]
      exact sum_eq_zero fun y _ => by
        by_contra h; exact h0 (W.p_supp x y h).2.2.1
  · simp [hh]

open Classical in
lemma sum_col_hole (W : C.PWit β pp) (y : Lab d) :
    ∑ x, (if C.Hole y then W.p x y else 0) = if C.Hole y ∧ lpar y = 1 then 1 else 0 := by
  by_cases hh : C.Hole y
  · by_cases h1 : lpar y = 1
    · simp only [hh, h1, and_self, ↓reduceIte]; exact W.phole1 y hh h1
    · simp only [hh, ↓reduceIte, h1, and_false]
      exact sum_eq_zero fun x _ => by
        by_contra h; exact h1 (lpar_parc_one (W.p_supp x y h))
  · simp [hh]

open Classical in
/-- **The total preparatory weight.** -/
theorem sum_p_le_optP (W : C.PWit β pp) :
    ∑ x, ∑ y, W.p x y ≤ ∑ x, ∑ y, optP W x y +
      ((univ.filter fun v => C.Hole v ∧ lpar v = 0).card +
        (univ.filter fun v => C.Hole v ∧ lpar v = 1).card) := by
  have hpt : ∀ x y, W.p x y ≤ optP W x y + ((if C.Hole x then W.p x y else 0) +
      (if C.Hole y then W.p x y else 0)) := by
    intro x y
    have h0 := W.p_nonneg x y
    have : armP W x y ≤ (if C.Hole x then W.p x y else 0) + (if C.Hole y then W.p x y else 0) := by
      unfold armP
      by_cases hx : C.Hole x <;> by_cases hy : C.Hole y <;> simp [hx, hy, h0]
    have e := p_split W x y
    linarith
  calc ∑ x, ∑ y, W.p x y ≤ ∑ x, ∑ y, (optP W x y + ((if C.Hole x then W.p x y else 0) +
        (if C.Hole y then W.p x y else 0))) := sum_le_sum fun x _ => sum_le_sum fun y _ => hpt x y
    _ = ∑ x, ∑ y, optP W x y + (∑ x, ∑ y, (if C.Hole x then W.p x y else 0) +
        ∑ y, ∑ x, (if C.Hole y then W.p x y else 0)) := by
        simp only [sum_add_distrib]; rw [sum_comm (f := fun x y => if C.Hole y then W.p x y else 0)]
    _ = _ := by
        rw [sum_congr rfl fun x _ => sum_row_hole W x, sum_congr rfl fun y _ => sum_col_hole W y]
        rw [sum_boole, sum_boole]

end ErasedChart

section Foot

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
  {Om : Finset (Cube d)} {m : ℕ} {θd : ℝ} {arm : Lab d → Lab d} {Sw : Finset (Lab d)}

open Classical in
lemma card_bad_le (hF : (chartOf M hM j ∅).FixedPart m θd Om arm Sw) (v : Lab d) :
    (univ.filter fun i : Fin d => flip i v.2 ∈ Om ∪ (chartOf M hM j Om).PO).card ≤ ⌊θd⌋₊ := by
  apply Nat.le_floor
  have := hF.nbr_le v
  rwa [withOm_chartOf] at this

open Classical in
/-- **Active transverse neighbours.** -/
lemma card_actN_ge (hF : (chartOf M hM j ∅).FixedPart m θd Om arm Sw) (x : Lab d) :
    d - ⌊θd⌋₊ ≤ ((chartOf M hM j Om).actN x).card := by
  have h1 := card_filter_add_card_filter_not (s := univ.filter fun y => adjT x y)
    (fun y => (chartOf M hM j Om).Act y)
  rw [card_adjT_eq, filter_filter, filter_filter] at h1
  have h2 := card_adjT_inact_le (chartOf M hM j Om) x
  have h3 : (univ.filter fun i : Fin d => flip i x.2 ∈ (chartOf M hM j Om).Om).card ≤ ⌊θd⌋₊ :=
    le_trans (card_le_card fun i hi => Finset.mem_filter.mpr ⟨mem_univ _,
      mem_union_left _ (Finset.mem_filter.mp hi).2⟩) (card_bad_le hM j hF x)
  unfold ErasedChart.actN
  omega

open Classical in
/-- **The receiver pool of an old hole.** -/
lemma card_poolC_ge (hF : (chartOf M hM j ∅).FixedPart m θd Om arm Sw) (h : Cube (d + 1))
    (hh : h ∈ holes M) : d - ⌊θd⌋₊ ≤ (poolC hM j Om h).card := by
  set v := labEquiv j h
  set G := univ.filter fun i : Fin d => ¬ flip i v.2 ∈ Om ∪ (chartOf M hM j Om).PO
  have hG : d - ⌊θd⌋₊ ≤ G.card := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
      (fun i => flip i v.2 ∈ Om ∪ (chartOf M hM j Om).PO)
    rw [card_univ, Fintype.card_fin] at h1
    change _ + G.card = d at h1
    have h2 := card_bad_le hM j hF v
    omega
  refine hG.trans (le_of_eq_of_le (card_image_of_injective G
    (f := fun i => flip (j.succAbove i) h) ?_).symm (card_le_card ?_))
  · intro a b hab
    exact Fin.succAbove_right_injective (flip_inj_index hab)
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
    have hi' := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_union, not_or] at hi'
    unfold poolC; rw [if_pos hh]
    have hadj : (cubeGraph (d + 1)).Adj h (flip (j.succAbove i) h) :=
      cubeGraph_adj_iff_flip.mpr ⟨_, rfl⟩
    have hl : labEquiv j (flip (j.succAbove i) h) = (v.1, flip i v.2) := by
      rw [labEquiv_flip_succAbove]; rfl
    refine Finset.mem_filter.mpr ⟨mem_univ _, hadj, ?_, ?_, ?_⟩
    · rw [chartOf_act_iff, hl]; exact hi'.1
    · rw [chartOf_cov_iff hM]
      by_contra hc'
      exact hM.indep (mem_holes.mp hh) hc' hadj
    · rw [hl]; exact hi'.2

end Foot

open Classical in
/-- **The minimizing sets of the four classes**, combined. -/
theorem choose_Z_all (hd : 1 ≤ d) {κ u e γ : ℝ} (hκ : 0 < κ) (hu : 0 < u) (he : 0 < e)
    (Tb : Finset (Lab d)) {TB : ℝ} (hTB : (Tb.card : ℝ) ≤ TB) (sBig sX : ℕ)
    (hlog : Real.logb 2 (sBig * (1 + (1 + 8 * e) / u)) ≤ d - γ)
    (hnum : 1 + 8 * e ≤ κ * (d - (1 + (1 + 8 * e) / u) * (d - γ) / 2))
    (hsX : u * TB / (4 * e) + sX ≤ sBig) :
    ∃ Z : Finset (Lab d), Z.card ≤ 4 * sBig ∧
      ∀ (s : Bool) (p : ZMod 2), ∃ Zc : Finset (SrcCls d s p), (∀ a ∈ Zc, a.1 ∈ Z) ∧
        (∀ a : SrcCls d s p, a.1 ∈ Z → a ∈ Zc) ∧ Zc.card + sX ≤ sBig ∧
        ∀ X' : Finset (SrcCls d s p), (Zc ∪ X').card ≤ sBig →
          (1 + 4 * e) * (X' \ Zc).card ≤ gT adjC κ u Tb (Zc ∪ X') - gT adjC κ u Tb Zc := by
  choose Zc hZc hZs hZi using fun (sp : Bool × ZMod 2) =>
    choose_Z hd sp.1 sp.2 hκ hu he Tb sBig hlog hnum
  set Z : Finset (Lab d) := (univ : Finset (Bool × ZMod 2)).biUnion fun sp =>
    (Zc sp).map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨Z, ?_, fun s p => ⟨Zc (s, p), fun a ha => ?_, fun a ha => ?_, ?_, hZi (s, p)⟩⟩
  · refine card_biUnion_le.trans ?_
    calc ∑ sp : Bool × ZMod 2, ((Zc sp).map ⟨Subtype.val, Subtype.val_injective⟩).card
        ≤ ∑ _sp : Bool × ZMod 2, sBig := sum_le_sum fun sp _ => by rw [card_map]; exact hZc sp
      _ = 4 * sBig := by
        rw [sum_const, card_univ, smul_eq_mul]
        have : Fintype.card (Bool × ZMod 2) = 4 := by rfl
        rw [this]
  · exact mem_biUnion.mpr ⟨(s, p), mem_univ _, mem_map_of_mem _ ha⟩
  · obtain ⟨⟨s', p'⟩, -, hb⟩ := mem_biUnion.mp ha
    obtain ⟨b, hbm, hba⟩ := mem_map.mp hb
    have hs : s' = s := by
      have h1 : b.1.1 = s' := b.2.1
      have h2 : a.1.1 = s := a.2.1
      simp only [Function.Embedding.coeFn_mk] at hba
      rw [hba] at h1; exact h1.symm.trans h2
    have hp : p' = p := by
      have h1 : lpar b.1 = p' := b.2.2
      have h2 : lpar a.1 = p := a.2.2
      simp only [Function.Embedding.coeFn_mk] at hba
      rw [hba] at h1; exact h1.symm.trans h2
    subst hs; subst hp
    have : b = a := Subtype.ext hba
    subst this; exact hbm
  · have h1 := hZs (s, p)
    have h2 : u * Tb.card / (4 * e) ≤ u * TB / (4 * e) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hTB hu.le
    have h3 : ((Zc (s, p)).card : ℝ) + sX ≤ sBig := by linarith
    exact_mod_cast h3

end X1362
