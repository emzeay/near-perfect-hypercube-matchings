import X1362.M2Net1

/-!
# The unused budgets of the weighted identity

`X1362-proof.md` l. 1847–1868. The successes of the reflected count number
at least `d|A| + d|X_H| - L_src - e_F - e_⊥ - L_orph - L_img`
(`succ_lower`), and the incidences at `Y_H` from `A_cov` and from outside `A`
are distinct (`ded_unspent`). Hence the two budgets of `weighted_identity`
satisfy `U_B + U_H' ≤ d S_* + e_F + L_*` (**`budgets_le`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

open Classical in
/-- **The successes of the reflected count.** -/
theorem succ_lower (hN : C.NormCut ev X Y A B) :
    d * A.card + d * (X.filter fun x => ¬ C.Cov x).card ≤
      (S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card + Lsrc C X A + eF C X Y +
        ((A ×ˢ (univ : Finset (Fin d))).filter fun p => C.Cov p.1 ∧ tgt p ∈ Y ∧ ¬ C.Cov (tgt p)).card +
        Lorph C A B + Limg C A B := by
  set XH := X.filter fun x => ¬ C.Cov x
  set YH := Y.filter fun y => ¬ C.Cov y
  set LA := A ×ˢ (univ : Finset (Fin d))
  set LX := XH ×ˢ (univ : Finset (Fin d))
  set F1 := LA.filter fun p => ¬ C.Act (tgt p)
  set F3 := LX.filter fun p => ¬ C.Act (tgt p)
  set E1 := LA.filter fun p => C.Cov p.1 ∧ C.Act (tgt p) ∧ tgt p ∉ Y
  set E3 := LX.filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y
  set Dd := LA.filter fun p => C.Cov p.1 ∧ tgt p ∈ Y ∧ ¬ C.Cov (tgt p)
  set Lo := LA.filter fun p => C.Good B p.1 ∧ C.Act (tgt p) ∧ C.Cov (tgt p) ∧ ¬ C.Act (C.mate (tgt p))
  set Li := LA.filter fun p => C.Good B p.1 ∧ C.Act (tgt p) ∧ C.Cov (tgt p) ∧ C.Act (C.mate (tgt p)) ∧
      ¬ C.Act (flipL (C.mdir (tgt p)) p.1)
  -- covering the incidences from `A`
  have hcovA : LA ⊆ S1 C Y A B ∪ S2 C A B ∪ F1 ∪ E1 ∪ Dd ∪ Lo ∪ Li := by
    intro p hp
    have hpA : p.1 ∈ A := (mem_product.mp hp).1
    simp only [mem_union]
    by_cases ha : C.Act (tgt p)
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hp, ha⟩)))))
    by_cases hg : C.Good B p.1
    · by_cases hc : C.Cov (tgt p)
      · by_cases hm : C.Act (C.mate (tgt p))
        · by_cases hs : C.Act (flipL (C.mdir (tgt p)) p.1)
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (mem_filter.mpr ⟨hp, hg, ha, hc, hm, hs⟩))))))
          · exact Or.inr (mem_filter.mpr ⟨hp, hg, ha, hc, hm, hs⟩)
        · exact Or.inl (Or.inr (mem_filter.mpr ⟨hp, hg, ha, hc, hm⟩))
      · have hpc : C.Cov p.1 := by
          by_contra h
          exact C.holes_indep ⟨(hN.hA _ hpA).1, h⟩ ⟨ha, hc⟩ (tgt_adj p)
        by_cases hy : tgt p ∈ Y
        · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hp, hpc, hy, hc⟩)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hp, hpc, ha, hy⟩))))
    · have hpc : C.Cov p.1 := by
        by_contra h; exact hg (Or.inl h)
      by_cases hy : tgt p ∈ Y
      · by_cases hc : C.Cov (tgt p)
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (mem_filter.mpr ⟨hp, hpc, hg, ha, hy, hc⟩))))))
        · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hp, hpc, hy, hc⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨hp, hpc, ha, hy⟩))))
  have hcovX : LX ⊆ S3 C X Y ∪ F3 ∪ E3 := by
    intro p hp
    simp only [mem_union]
    by_cases ha : C.Act (tgt p)
    · by_cases hy : tgt p ∈ Y
      · exact Or.inl (Or.inl (mem_filter.mpr ⟨hp, ha, hy⟩))
      · exact Or.inr (mem_filter.mpr ⟨hp, ha, hy⟩)
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hp, ha⟩))
  have hcA := card_le_card hcovA
  have hcX := card_le_card hcovX
  have u1 := card_union_le (S1 C Y A B ∪ S2 C A B ∪ F1 ∪ E1 ∪ Dd ∪ Lo) Li
  have u2 := card_union_le (S1 C Y A B ∪ S2 C A B ∪ F1 ∪ E1 ∪ Dd) Lo
  have u3 := card_union_le (S1 C Y A B ∪ S2 C A B ∪ F1 ∪ E1) Dd
  have u4 := card_union_le (S1 C Y A B ∪ S2 C A B ∪ F1) E1
  have u5 := card_union_le (S1 C Y A B ∪ S2 C A B) F1
  have u6 := card_union_le (S1 C Y A B) (S2 C A B)
  have v1 := card_union_le (S3 C X Y ∪ F3) E3
  have v2 := card_union_le (S3 C X Y) F3
  have hLA : LA.card = d * A.card := by rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  have hLX : LX.card = d * XH.card := by rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  -- escapes
  have hesc : E1.card + E3.card ≤ eF C X Y := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro p hp
      simp only [eF, mem_union, E1, E3, LA, LX, XH, mem_filter, mem_product, mem_univ, and_true] at hp ⊢
      rcases hp with ⟨hA, hc, ha, hy⟩ | ⟨⟨hX, -⟩, ha, hy⟩
      · exact ⟨hN.normA _ hA hc, ha, hy⟩
      · exact ⟨hX, ha, hy⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [E1, E3, LX, XH, mem_filter, mem_product] at h1 h2
      exact h2.1.1.2 h1.2.1
  have hF : F1.card + F3.card = Lsrc C X A := rfl
  have hLo : Lo.card = Lorph C A B := rfl
  have hLi : Li.card = Limg C A B := rfl
  have hDd : Dd.card = ((A ×ˢ (univ : Finset (Fin d))).filter fun p =>
      C.Cov p.1 ∧ tgt p ∈ Y ∧ ¬ C.Cov (tgt p)).card := rfl
  omega

open Classical in
/-- **Deductions and the unspent hole budget.** -/
theorem ded_unspent (hN : C.NormCut ev X Y A B) :
    ((A ×ˢ (univ : Finset (Fin d))).filter fun p => C.Cov p.1 ∧ tgt p ∈ Y ∧ ¬ C.Cov (tgt p)).card +
      (((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
        (fun p => C.Act (tgt p) ∧ tgt p ∉ A)).card ≤ d * (Y.filter fun y => ¬ C.Cov y).card := by
  set YH := Y.filter fun y => ¬ C.Cov y
  set Dd := (A ×ˢ (univ : Finset (Fin d))).filter fun p => C.Cov p.1 ∧ tgt p ∈ Y ∧ ¬ C.Cov (tgt p)
  set UH := (YH ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p) ∧ tgt p ∉ A)
  have hdisj : Disjoint (Dd.image img1) UH := by
    rw [Finset.disjoint_left]; intro q h1 h2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h1
    have hpA : p.1 ∈ A := (mem_product.mp (mem_filter.mp hp).1).1
    have := (mem_filter.mp h2).2.2
    rw [tgt_eq_back, back_img1] at this
    exact this hpA
  have hsub : Dd.image img1 ∪ UH ⊆ YH ×ˢ (univ : Finset (Fin d)) := by
    intro q hq
    rcases mem_union.mp hq with h | h
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp h
      obtain ⟨-, -, hy, hc⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hy, hc⟩, mem_univ _⟩
    · exact (mem_filter.mp h).1
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun a b h => img1_inj h), card_product,
    card_univ, Fintype.card_fin] at this
  rw [mul_comm]; exact this

open Classical in
/-- **The two unused budgets.** -/
theorem budgets_le (hN : C.NormCut ev X Y A B) :
    ((((B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))).card : ℝ) -
        ((S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card)) +
      (((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
        (fun p => C.Act (tgt p) ∧ tgt p ∉ A)).card ≤
      d * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
        eF C X Y + Lsrc C X A + Lorph C A B + Limg C A B := by
  have h1 := succ_lower hN
  have h2 := ded_unspent hN
  have h3 : ((B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))).card ≤ d * B.card := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  have h1' : ((d * A.card + d * (X.filter fun x => ¬ C.Cov x).card : ℕ) : ℝ) ≤
      (((S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card + Lsrc C X A + eF C X Y +
        ((A ×ˢ (univ : Finset (Fin d))).filter fun p => C.Cov p.1 ∧ tgt p ∈ Y ∧ ¬ C.Cov (tgt p)).card +
        Lorph C A B + Limg C A B : ℕ) : ℝ) := by exact_mod_cast h1
  have h2' : (((A ×ˢ (univ : Finset (Fin d))).filter fun p => C.Cov p.1 ∧ tgt p ∈ Y ∧ ¬ C.Cov (tgt p)).card +
      (((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
        (fun p => C.Act (tgt p) ∧ tgt p ∉ A)).card : ℝ) ≤ d * (Y.filter fun y => ¬ C.Cov y).card := by
    exact_mod_cast h2
  have h3' : (((B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))).card : ℝ) ≤ d * B.card := by
    exact_mod_cast h3
  push_cast at h1'
  linarith

end ErasedChart

end X1362
