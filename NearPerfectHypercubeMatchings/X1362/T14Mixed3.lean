import X1362.T14Mixed2

/-!
# The mixed case, part 3: the hole surplus is large

`X1362-proof.md` l. 2300–2356. Combining the blockers, the orphan bound,
the slab decompositions of `A, B, X, Y` and their holes, the covered
inclusions between raw and diffuse deviations, and the growth of `T'` and
`P'`:
`h' ≥ (D/2d)(k_a - 2r) + (1 + D/2d)(Δ₀ - S_*) - 4 e_F/d - 8r`
(**`hprime_lower`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
lemma filter_sdiff_cov (F S : Finset (Lab d)) :
    (F.filter fun v => ¬ C.Cov v) \ (S.filter fun v => ¬ C.Cov v) = (F \ S).filter fun v => ¬ C.Cov v := by
  ext v; simp only [mem_sdiff, mem_filter]; tauto

open Classical in
/-- Decomposition of the holes of a set. -/
lemma holes_decomp (S F0 : Finset (Lab d)) (hS : ∀ v ∈ S, v.1 = false → v ∈ F0) (hF : ∀ v ∈ F0, v.1 = false) :
    ((S.filter fun v => ¬ C.Cov v).card : ℝ) = (F0.filter fun v => ¬ C.Cov v).card -
      ((F0 \ S).filter fun v => ¬ C.Cov v).card +
      ((S.filter fun v => v.1 = true).filter fun v => ¬ C.Cov v).card := by
  have := card_decomp (S.filter fun v => ¬ C.Cov v) (F0.filter fun v => ¬ C.Cov v)
    (fun v hv h => mem_filter.mpr ⟨hS v (mem_filter.mp hv).1 h, (mem_filter.mp hv).2⟩)
    (fun v hv => hF v (mem_filter.mp hv).1)
  rw [filter_sdiff_cov, filter_comm] at this
  exact this

open Classical in
/-- Covered parts: `|S| = |S_cov| + h(S)`. -/
lemma card_cov_split (S : Finset (Lab d)) :
    (S.card : ℝ) = (S.filter fun v => C.Cov v).card + (S.filter fun v => ¬ C.Cov v).card := by
  exact_mod_cast (card_filter_add_card_filter_not (s := S) (fun v => C.Cov v)).symm

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The hole surplus in the mixed case.** -/
theorem hprime_lower (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {D : ℝ} (hd : 0 < d) (hD0 : 0 ≤ D)
    (hDd : D ≤ d) (ka : ℕ)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hlogT : logb 2 ((((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ Y).card : ℝ) +
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ X).card) ≤ d - D / 2)
    (hlogP : logb 2 (((X.filter fun v => v.1 = true).card : ℝ) + (Y.filter fun v => v.1 = true).card) ≤ d - D / 2) :
    D / (2 * d) * (ka - 2 * C.Om.card) +
      (1 + D / (2 * d)) * ((((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false).card : ℝ) -
        (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false).card) -
        ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card)) -
      4 * eF C X Y / d - 8 * C.Om.card ≤
    ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card := by
  set E0 := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false
  set O0 := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false
  set U := E0 \ A
  set T := O0 \ B
  set P := A.filter fun v => v.1 = true
  set Q := B.filter fun v => v.1 = true
  set U' := E0 \ X
  set T' := O0 \ Y
  set P' := X.filter fun v => v.1 = true
  set Q' := Y.filter fun v => v.1 = true
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set r : ℝ := (C.Om.card : ℝ)
  have hE0s : ∀ v ∈ E0, v.1 = false := fun v hv => (mem_filter.mp hv).2.2.2
  have hO0s : ∀ v ∈ O0, v.1 = false := fun v hv => (mem_filter.mp hv).2.2.2
  have hAs : ∀ v ∈ A, v.1 = false → v ∈ E0 := fun v hv h =>
    mem_filter.mpr ⟨mem_univ _, (hN.hA v hv).1, (hN.hA v hv).2, h⟩
  have hXs : ∀ v ∈ X, v.1 = false → v ∈ E0 := fun v hv h =>
    mem_filter.mpr ⟨mem_univ _, (hN.hX v hv).1, (hN.hX v hv).2, h⟩
  have hBs : ∀ v ∈ B, v.1 = false → v ∈ O0 := fun v hv h =>
    mem_filter.mpr ⟨mem_univ _, (hN.hB v hv).1, (lpar_cases v).resolve_left (hN.hB v hv).2, h⟩
  have hYs : ∀ v ∈ Y, v.1 = false → v ∈ O0 := fun v hv h =>
    mem_filter.mpr ⟨mem_univ _, (hN.hY v hv).1, (lpar_cases v).resolve_left (hN.hY v hv).2, h⟩
  -- decompositions
  have dA := card_decomp A E0 hAs hE0s
  have dB := card_decomp B O0 hBs hO0s
  have hA' := C.holes_decomp A E0 hAs hE0s
  have hB' := C.holes_decomp B O0 hBs hO0s
  have hX' := C.holes_decomp X E0 hXs hE0s
  have hY' := C.holes_decomp Y O0 hYs hO0s
  -- covered inclusions
  have cT : ((T.filter fun v => C.Cov v).card : ℝ) ≤ (T'.filter fun v => C.Cov v).card := by
    exact_mod_cast card_le_card fun v hv => by
      obtain ⟨hT, hc⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hT).1, fun hy => ?_⟩, hc⟩
      exact (mem_sdiff.mp hT).2 (hN.normY v hy hc)
  have cP : ((P.filter fun v => C.Cov v).card : ℝ) ≤ (P'.filter fun v => C.Cov v).card := by
    exact_mod_cast card_le_card fun v hv => by
      obtain ⟨hP, hc⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hN.normA v (mem_filter.mp hP).1 hc, (mem_filter.mp hP).2⟩, hc⟩
  have cU : ((U'.filter fun v => C.Cov v).card : ℝ) ≤ (U.filter fun v => C.Cov v).card := by
    exact_mod_cast card_le_card fun v hv => by
      obtain ⟨hU, hc⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hU).1, fun ha => ?_⟩, hc⟩
      exact (mem_sdiff.mp hU).2 (hN.normA v ha hc)
  have cQ : ((Q'.filter fun v => C.Cov v).card : ℝ) ≤ (Q.filter fun v => C.Cov v).card := by
    exact_mod_cast card_le_card fun v hv => by
      obtain ⟨hQ, hc⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hN.normY v (mem_filter.mp hQ).1 hc, (mem_filter.mp hQ).2⟩, hc⟩
  have sT := C.card_cov_split T
  have sT' := C.card_cov_split T'
  have sP := C.card_cov_split P
  have sP' := C.card_cov_split P'
  have sU := C.card_cov_split U
  have sU' := C.card_cov_split U'
  have sQ := C.card_cov_split Q
  have sQ' := C.card_cov_split Q'
  -- blockers and orphans
  have hbl := blockers_le hN
  set H0 := univ.filter fun v : Lab d => C.Hole v ∧ ((lpar v = 0 ∧ v.1 = false) ∨ (lpar v = 1 ∧ v.1 = true))
  set HP := A.filter fun x => x.1 = true ∧ ¬ C.Cov x ∧ C.Act (C.mate (cap x))
  set HT := univ.filter fun y : Lab d => C.Act y ∧ lpar y = 1 ∧ y.1 = false ∧ y ∉ B ∧ ¬ C.Cov y ∧
    C.Act (C.mate (cap y))
  set PO := A.filter fun x => x.1 = true ∧ ¬ C.Cov x ∧ ¬ C.Act (C.mate (cap x))
  set TO := univ.filter fun y : Lab d => C.Act y ∧ lpar y = 1 ∧ y.1 = false ∧ y ∉ B ∧ ¬ C.Cov y ∧
    ¬ C.Act (C.mate (cap y))
  have hPsplit : ((P.filter fun v => ¬ C.Cov v).card : ℝ) = HP.card + PO.card := by
    rw [← Nat.cast_add, ← card_union_of_disjoint (disjoint_filter.mpr fun v _ h1 h2 => h2.2.2 h1.2.2)]
    congr 2; ext v; simp only [P, HP, PO, mem_filter, mem_union]; tauto
  have hTsplit : ((T.filter fun v => ¬ C.Cov v).card : ℝ) = HT.card + TO.card := by
    rw [← Nat.cast_add, ← card_union_of_disjoint (disjoint_filter.mpr fun v _ h1 h2 => h2.2.2.2.2.2 h1.2.2.2.2.2)]
    congr 2; ext v; simp only [T, O0, HT, TO, mem_filter, mem_union, mem_sdiff, mem_univ, true_and]; tauto
  have horph : ((PO ∪ TO).card : ℝ) ≤ 2 * r := by
    have h1 : (PO ∪ TO).card ≤ (univ.filter fun v : Lab d => C.Act v ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).card := by
      refine card_le_card_of_injOn cap ?_ (fun a _ b _ h => cap_inj h)
      intro v hv
      simp only [coe_union, Set.mem_union, mem_coe, PO, TO, mem_filter, mem_univ, true_and] at hv
      simp only [coe_filter, Set.mem_setOf_eq]
      rcases hv with ⟨hA, -, hc, hm⟩ | ⟨ha, -, -, -, hc, hm⟩
      · have hh : C.Hole v := ⟨(hN.hA v hA).1, hc⟩
        exact ⟨mem_univ _, cap_act hh.1, cap_cov hh, hm⟩
      · have hh : C.Hole v := ⟨ha, hc⟩
        exact ⟨mem_univ _, cap_act hh.1, cap_cov hh, hm⟩
    have h2 := C.card_orphans_le
    have : ((PO ∪ TO).card : ℝ) ≤ ((2 * C.Om.card : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    push_cast at this; exact this
  have hdPT : Disjoint PO TO := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (mem_filter.mp h1).2.1; have b := (mem_filter.mp h2).2.2.2.1
    rw [a] at b; exact absurd b (by simp)
  rw [card_union_of_disjoint hdPT] at horph
  push_cast at horph
  -- hole counts by slab and parity
  set hE0 := ((E0.filter fun v => ¬ C.Cov v).card : ℝ)
  set hO0 := ((O0.filter fun v => ¬ C.Cov v).card : ℝ)
  set hE1 := ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0 ∧ v.1 = true).card : ℝ)
  set hO1 := ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1 ∧ v.1 = true).card : ℝ)
  have hk0 : hE0 + hE1 = ka := by
    rw [← hka0]
    have h := card_filter_add_card_filter_not (s := univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0)
      (fun v => v.1 = false)
    have e1 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).filter fun v => v.1 = false) =
        E0.filter fun v => ¬ C.Cov v := by
      simp only [E0, filter_filter]; apply filter_congr; intro v _; simp only [Hole]; tauto
    have e2 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).filter fun v => ¬ v.1 = false) =
        univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0 ∧ v.1 = true := by
      simp only [filter_filter]; apply filter_congr; intro v _; simp only [Bool.not_eq_false]; tauto
    rw [e1, e2] at h
    simp only [hE0, hE1]; exact_mod_cast h
  have hk1 : hO0 + hO1 = ka := by
    rw [← hka1]
    have h := card_filter_add_card_filter_not (s := univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1)
      (fun v => v.1 = false)
    have e1 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).filter fun v => v.1 = false) =
        O0.filter fun v => ¬ C.Cov v := by
      simp only [O0, filter_filter]; apply filter_congr; intro v _; simp only [Hole]; tauto
    have e2 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).filter fun v => ¬ v.1 = false) =
        univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1 ∧ v.1 = true := by
      simp only [filter_filter]; apply filter_congr; intro v _; simp only [Bool.not_eq_false]; tauto
    rw [e1, e2] at h
    simp only [hO0, hO1]; exact_mod_cast h
  have hH0 : (H0.card : ℝ) = hE0 + hO1 := by
    have h := card_filter_add_card_filter_not (s := H0) (fun v => v.1 = false)
    have e1 : H0.filter (fun v => v.1 = false) = E0.filter fun v => ¬ C.Cov v := by
      simp only [H0, E0, filter_filter]; apply filter_congr; intro v _; simp only [Hole]
      rcases lpar_cases v with hl | hl <;> cases hb : v.1 <;> simp [hl, hb, one_ne_zero]
    have e2 : H0.filter (fun v => ¬ v.1 = false) =
        univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1 ∧ v.1 = true := by
      simp only [H0, filter_filter]; apply filter_congr; intro v _
      rcases lpar_cases v with hl | hl <;> cases hb : v.1 <;> simp [hl, hb, one_ne_zero]
    rw [e1, e2] at h
    simp only [hE0, hO1]; exact_mod_cast h.symm
  have hbl' : (H0.card : ℝ) + HP.card + HT.card ≤ U.card + Q.card := by exact_mod_cast hbl
  -- growth of `T'` into `U'` (slab zero) and of `P'` into `Q'` (slab one)
  have hTodd : ∀ y ∈ T', lpar y = 1 := fun y hy => (mem_filter.mp (mem_sdiff.mp hy).1).2.2.1
  have hρT : ∑ y ∈ T', (C.rho y : ℝ) ≤ d * r := rho_sum_le hN T' (fun _ _ => Or.inr trivial)
    (fun u hu v hv h => side_inj hN.hev (iff_of_false (by rw [hTodd u hu]; decide) (by rw [hTodd v hv]; decide)) h)
  have hρP : ∑ x ∈ P', (C.rho x : ℝ) ≤ d * r := rho_sum_le hN P' (fun _ _ => Or.inr trivial)
    (fun u hu v hv h => side_inj hN.hev (iff_of_true (hN.hX u (mem_filter.mp hu).1).2
      (hN.hX v (mem_filter.mp hv).1).2) h)
  have hinact : ∀ S : Finset (Lab d), (((S ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℝ) =
      ∑ v ∈ S, (C.rho v : ℝ) := by
    intro S
    rw [card_eq_sum_ones, sum_filter, sum_product]; push_cast
    apply sum_congr rfl; intro v _; unfold rho; rw [card_eq_sum_ones, sum_filter]; push_cast
    apply sum_congr rfl; intro i _; simp [tgt, Act]
  have hTinc : (d : ℝ) * T'.card - (d * r + C.eFs X Y false) ≤
      ((T' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ U').card := by
    have hcov : T' ×ˢ (univ : Finset (Fin d)) ⊆ ((T' ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)) ∪
        ((T' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ X) ∪
        ((T' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ U') := by
      intro p hp
      simp only [mem_union, mem_filter, hp, true_and]
      by_cases ha : C.Act (tgt p)
      · by_cases hx : tgt p ∈ X
        · exact Or.inl (Or.inr hx)
        · right
          have hp1 := (mem_product.mp hp).1
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ha, ?_, ?_⟩, hx⟩
          · rw [lpar_tgt, hTodd _ hp1]; rfl
          · rw [tgt_slab]; exact (mem_filter.mp (mem_sdiff.mp hp1).1).2.2.2
      · exact Or.inl (Or.inl ha)
    have h1 := (card_le_card hcov).trans (card_union_le _ _)
    have h2 := card_union_le ((T' ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p))
      ((T' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ X)
    have h3 : ((T' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ X).card ≤ C.eFs X Y false := by
      refine card_le_card_of_injOn img1 ?_ (fun p _ q _ h => img1_inj h)
      intro p hp
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true] at hp
      simp only [mem_coe, eFs, mem_filter, mem_product, mem_univ, and_true, slab]
      refine ⟨⟨hp.2, by rw [img1, tgt_slab]; exact (mem_filter.mp (mem_sdiff.mp hp.1).1).2.2.2⟩, ?_, ?_⟩
      · rw [show tgt (img1 p) = p.1 by simp [img1, tgt, flip_flip]]
        exact (mem_filter.mp (mem_sdiff.mp hp.1).1).2.1
      · rw [show tgt (img1 p) = p.1 by simp [img1, tgt, flip_flip]]
        exact (mem_sdiff.mp hp.1).2
    have hc : (T' ×ˢ (univ : Finset (Fin d))).card = d * T'.card := by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    have h1' : ((d * T'.card : ℕ) : ℝ) ≤ (((T' ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℝ) +
        C.eFs X Y false + ((T' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ U').card := by
      rw [← hc]; exact_mod_cast h1.trans (by omega)
    push_cast at h1'
    rw [hinact] at h1'
    linarith
  have hPinc : (d : ℝ) * P'.card - (d * r + C.eFs X Y true) ≤
      ((P' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ Q').card := by
    have hcov : P' ×ˢ (univ : Finset (Fin d)) ⊆ ((P' ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)) ∪
        ((P' ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y) ∪
        ((P' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ Q') := by
      intro p hp
      simp only [mem_union, mem_filter, hp, true_and]
      by_cases ha : C.Act (tgt p)
      · by_cases hy : tgt p ∈ Y
        · right; exact mem_filter.mpr ⟨hy, by rw [tgt_slab]; exact (mem_filter.mp (mem_product.mp hp).1).2⟩
        · exact Or.inl (Or.inr ⟨ha, hy⟩)
      · exact Or.inl (Or.inl ha)
    have h1 := (card_le_card hcov).trans (card_union_le _ _)
    have h2 := card_union_le ((P' ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p))
      ((P' ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y)
    have h3 : ((P' ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y).card = C.eFs X Y true := rfl
    have hc : (P' ×ˢ (univ : Finset (Fin d))).card = d * P'.card := by
      rw [card_product, card_univ, Fintype.card_fin, mul_comm]
    have h1' : ((d * P'.card : ℕ) : ℝ) ≤ (((P' ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℝ) +
        C.eFs X Y true + ((P' ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ Q').card := by
      rw [← hc]; exact_mod_cast h1.trans (by omega)
    push_cast at h1'
    rw [hinact] at h1'
    linarith
  have hb0 : 0 ≤ (d : ℝ) * r + C.eFs X Y false :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hb1 : 0 ≤ (d : ℝ) * r + C.eFs X Y true :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have gT := slab_growth T' U' false (fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.2.2)
    (fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.2.2)
    (by rw [Finset.disjoint_left]; intro v h1 h2
        have a := (mem_filter.mp (mem_sdiff.mp h1).1).2.2.1
        have b := (mem_filter.mp (mem_sdiff.mp h2).1).2.2.1
        rw [a] at b; exact absurd b (by decide))
    hb0 hd hD0 hDd hTinc (by rw [add_comm]; simpa [add_comm] using hlogT)
  have gP := slab_growth P' Q' true (fun v hv => (mem_filter.mp hv).2) (fun v hv => (mem_filter.mp hv).2)
    (by rw [Finset.disjoint_left]; intro v h1 h2
        have a := (hN.hX v (mem_filter.mp h1).1).2
        exact (hN.hY v (mem_filter.mp h2).1).2 a)
    hb1 hd hD0 hDd hPinc hlogP
  have heF := C.eFs_add X Y
  -- the algebra
  set c := D / (2 * d)
  have hc0 : 0 ≤ c := div_nonneg hD0 (by linarith)
  set K0 : ℝ := U.card + Q.card - (hE0 + hO1) + ka + (((U'.filter fun v => ¬ C.Cov v).card : ℝ) +
    (Q'.filter fun v => ¬ C.Cov v).card) - (((T.filter fun v => ¬ C.Cov v).card : ℝ) + (P.filter fun v => ¬ C.Cov v).card)
  have hK0 : (ka : ℝ) - 2 * r ≤ K0 := by
    have : (0 : ℝ) ≤ ((U'.filter fun v => ¬ C.Cov v).card : ℝ) + (Q'.filter fun v => ¬ C.Cov v).card :=
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp only [K0]; linarith
  have G2 : (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false).card : ℝ) -
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false).card) -
      ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) + K0 ≤
      T'.card + P'.card := by
    simp only [K0]; linarith
  have G3 : (U'.card : ℝ) + Q'.card ≤ K0 + (((A.filter fun a => ¬ C.Cov a).card : ℝ) -
      (B.filter fun b => ¬ C.Cov b).card) := by
    simp only [K0]; linarith
  have e4 : ∀ x : ℝ, 4 * (d * r + x) / d = 4 * r + 4 * x / d := by intro x; field_simp
  rw [e4] at gT gP
  have hsum : (1 + c) * (T'.card + P'.card) - (8 * r + 4 * eF C X Y / d) ≤ U'.card + Q'.card := by
    have e5 : 4 * (C.eFs X Y false : ℝ) / d + 4 * C.eFs X Y true / d = 4 * eF C X Y / d := by
      rw [← heF]; ring
    have e6 : (1 + c) * ((T'.card : ℝ) + P'.card) = (1 + c) * T'.card + (1 + c) * P'.card := by ring
    linarith
  have hmono := mul_le_mul_of_nonneg_left G2 (show (0 : ℝ) ≤ 1 + c by linarith)
  have hcK := mul_le_mul_of_nonneg_left hK0 hc0
  set Δ0S := (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false).card : ℝ) -
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false).card) -
      ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card)
  have e7 : (1 + c) * (Δ0S + K0) = (1 + c) * Δ0S + K0 + c * K0 := by ring
  linarith

end ErasedChart

end X1362
