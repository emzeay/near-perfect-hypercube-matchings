import X1362.Reflect3

/-!
# The weighted reflected count

`X1362-proof.md` l. 2080–2111. For any incidence weight `w ∈ [0, 1]`, put
`wIn w v i = w (v^i) i`. Summing `wIn w` over the active incidences of `B`
and reading each image through its source gives
`I_B = O_{A_bad} + O_{X_H} + I_G - O_{Y_H} + error`, where the error is at
most the old-pair transfer error `E₂` on the reflected class, the unused
budget `U_B`, the unspent hole budget `U_H'`, the escapes `e_F` and the two
erasure losses (**`weighted_identity`**). Applied to the outward and the
inward entropy weights and subtracted, it gives the net identity.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

open Classical in
/-- Sum of a weight over the active incidences of `S`. -/
noncomputable def sumAct (C : ErasedChart d) (w : Lab d → Fin d → ℝ) (S : Finset (Lab d)) : ℝ :=
  ∑ p ∈ (S ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p)), w p.1 p.2

/-- The inward weight. -/
def wIn (w : Lab d → Fin d → ℝ) (v : Lab d) (i : Fin d) : ℝ := w (flipL (some i) v) i

lemma wIn_eq (w : Lab d → Fin d → ℝ) (p : Lab d × Fin d) : wIn w p.1 p.2 = w (tgt p) p.2 := rfl

lemma wIn_back (w : Lab d → Fin d → ℝ) (q : Lab d × Fin d) : wIn w q.1 q.2 = w (back q) q.2 := rfl


lemma img1_back (q : Lab d × Fin d) : img1 (back q, q.2) = q := by
  simp [img1, back, tgt, flip_flip]

lemma mem_image_img1 (S : Finset (Lab d × Fin d)) (q : Lab d × Fin d) :
    q ∈ S.image img1 ↔ (back q, q.2) ∈ S := by
  constructor
  · intro h; obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    rw [back_img1]; exact hp
  · intro h; exact mem_image.mpr ⟨_, h, img1_back q⟩

lemma sum_image_img1 (S : Finset (Lab d × Fin d)) (f : Lab d × Fin d → ℝ) :
    ∑ q ∈ S.image img1, f q = ∑ q, if (back q, q.2) ∈ S then f q else 0 := by
  rw [← sum_filter]; congr 1; ext q; simp only [mem_filter, mem_univ, true_and, mem_image_img1]

lemma tgt_eq_back (q : Lab d × Fin d) : tgt q = back q := rfl

lemma tgt_back (q : Lab d × Fin d) : tgt (back q, q.2) = q.1 := by
  simp [tgt, back, flip_flip]

lemma sum_filter_univ {β : Type*} [Fintype β] [DecidableEq β] (s : Finset β) (P : β → Prop) [DecidablePred P]
    (f : β → ℝ) : ∑ x ∈ s.filter P, f x = ∑ x, if x ∈ s ∧ P x then f x else 0 := by
  rw [← sum_filter]; congr 1; ext x; simp

set_option maxHeartbeats 4000000 in
open Classical in
/-- **The weighted identity.** -/
theorem weighted_identity (hN : C.NormCut ev X Y A B) (w : Lab d → Fin d → ℝ)
    (hw0 : ∀ v i, 0 ≤ w v i) (hw1 : ∀ v i, w v i ≤ 1) :
    |C.sumAct (wIn w) B - (C.sumAct w (A.filter fun a => C.Cov a ∧ ¬ C.Good B a) +
        C.sumAct w (X.filter fun x => ¬ C.Cov x) + C.sumAct (wIn w) (A.filter fun a => C.Good B a) -
        C.sumAct w (Y.filter fun y => ¬ C.Cov y))| ≤
      ∑ p ∈ S2 C A B, |w (C.mate (tgt p)) p.2 - w (tgt p) p.2| +
      (((B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))).card -
        ((S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card) : ℝ) +
      (((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
        (fun p => C.Act (tgt p) ∧ tgt p ∉ A)).card +
      eF C X Y + Lorph C A B + Limg C A B := by
  -- the pieces
  set T := (B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))
  set Dd1 := (A ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Cov p.1 ∧ ¬ C.Good B p.1 ∧ C.Act (tgt p) ∧ tgt p ∈ Y ∧ ¬ C.Cov (tgt p)
  set E1b := (A ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Cov p.1 ∧ ¬ C.Good B p.1 ∧ C.Act (tgt p) ∧ tgt p ∉ Y
  set E3 := ((X.filter fun x => ¬ C.Cov x) ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Act (tgt p) ∧ tgt p ∉ Y
  set Dd2 := (A ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Good B p.1 ∧ C.Act (tgt p) ∧ ¬ C.Cov (tgt p) ∧ tgt p ∈ Y
  set E2s := (A ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Good B p.1 ∧ C.Act (tgt p) ∧ ¬ C.Cov (tgt p) ∧ tgt p ∉ Y
  set Lo := (A ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Good B p.1 ∧ C.Act (tgt p) ∧ C.Cov (tgt p) ∧ ¬ C.Act (C.mate (tgt p))
  set Li := (A ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Good B p.1 ∧ C.Act (tgt p) ∧ C.Cov (tgt p) ∧ C.Act (C.mate (tgt p)) ∧
      ¬ C.Act (flipL (C.mdir (tgt p)) p.1)
  set UH := ((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
    (fun p => C.Act (tgt p) ∧ tgt p ∉ A)
  -- (b) bad sources
  have hb : C.sumAct w (A.filter fun a => C.Cov a ∧ ¬ C.Good B a) =
      ∑ p ∈ S1 C Y A B, w p.1 p.2 + ∑ p ∈ E1b, w p.1 p.2 + ∑ p ∈ Dd1, w p.1 p.2 := by
    unfold sumAct
    simp only [S1, E1b, Dd1, sum_filter_univ, ← sum_add_distrib]
    apply sum_congr rfl; intro p _
    simp only [mem_product, mem_filter, mem_univ, and_true]
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : C.Cov p.1 <;> by_cases h3 : C.Good B p.1 <;>
      by_cases h4 : C.Act (tgt p) <;> by_cases h5 : tgt p ∈ Y <;> by_cases h6 : C.Cov (tgt p) <;>
      simp [h1, h2, h3, h4, h5, h6]
  -- (c) hole sources in `X`
  have hc : C.sumAct w (X.filter fun x => ¬ C.Cov x) = ∑ p ∈ S3 C X Y, w p.1 p.2 + ∑ p ∈ E3, w p.1 p.2 := by
    unfold sumAct
    simp only [S3, E3, sum_filter_univ, ← sum_add_distrib]
    apply sum_congr rfl; intro p _
    simp only [mem_product, mem_filter, mem_univ, and_true]
    by_cases h1 : p.1 ∈ X <;> by_cases h2 : C.Cov p.1 <;> by_cases h4 : C.Act (tgt p) <;>
      by_cases h5 : tgt p ∈ Y <;> simp [h1, h2, h4, h5]
  -- (d) good sources
  have hd : C.sumAct (wIn w) (A.filter fun a => C.Good B a) =
      ∑ p ∈ S2 C A B, w (tgt p) p.2 + ∑ p ∈ Dd2, w (tgt p) p.2 + ∑ p ∈ E2s, w (tgt p) p.2 +
        ∑ p ∈ Lo, w (tgt p) p.2 + ∑ p ∈ Li, w (tgt p) p.2 := by
    unfold sumAct
    simp only [wIn_eq]
    simp only [S2, Dd2, E2s, Lo, Li, sum_filter_univ, ← sum_add_distrib]
    apply sum_congr rfl; intro p _
    simp only [mem_product, mem_filter, mem_univ, and_true]
    by_cases h1 : p.1 ∈ A <;> by_cases h3 : C.Good B p.1 <;> by_cases h4 : C.Act (tgt p) <;>
      by_cases h6 : C.Cov (tgt p) <;> by_cases h5 : tgt p ∈ Y <;>
      by_cases h7 : C.Act (C.mate (tgt p)) <;> by_cases h8 : C.Act (flipL (C.mdir (tgt p)) p.1) <;>
      simp [h1, h3, h4, h5, h6, h7, h8]
  -- (e) hole targets in `Y`
  have he : C.sumAct w (Y.filter fun y => ¬ C.Cov y) =
      ∑ p ∈ Dd2, w (tgt p) p.2 + ∑ p ∈ Dd1, w (tgt p) p.2 + ∑ p ∈ UH, w p.1 p.2 := by
    have e2 : ∑ p ∈ Dd2, w (tgt p) p.2 = ∑ q ∈ Dd2.image img1, w q.1 q.2 := by
      rw [sum_image (fun a _ b _ h => img1_inj h)]; rfl
    have e1 : ∑ p ∈ Dd1, w (tgt p) p.2 = ∑ q ∈ Dd1.image img1, w q.1 q.2 := by
      rw [sum_image (fun a _ b _ h => img1_inj h)]; rfl
    rw [e2, e1, sum_image_img1, sum_image_img1]
    unfold sumAct
    simp only [UH, sum_filter_univ, ← sum_add_distrib]
    apply sum_congr rfl; intro q _
    simp only [Dd2, Dd1, mem_product, mem_filter, mem_univ, and_true, tgt_back]
    rw [tgt_eq_back]
    have hYa : q.1 ∈ Y → C.Act q.1 := fun h => (hN.hY _ h).1
    have hkey : q.1 ∈ Y → ¬ C.Cov q.1 → C.Act (back q) → back q ∈ A → C.Cov (back q) := by
      intro hy hc ha hA
      by_contra h
      exact C.holes_indep ⟨(hN.hA _ hA).1, h⟩ ⟨(hN.hY _ hy).1, hc⟩
        (by have := tgt_adj (back q, q.2); rw [tgt_back] at this; exact this)
    by_cases h1 : q.1 ∈ Y <;> by_cases h2 : C.Cov q.1 <;> by_cases h3 : C.Act (back q) <;>
      by_cases h4 : back q ∈ A <;> by_cases h5 : C.Good B (back q) <;> by_cases h6 : C.Cov (back q) <;>
      by_cases h7 : C.Act q.1 <;>
      first
        | exact absurd (hkey h1 h2 h3 h4) h6
        | exact absurd (hYa h1) h7
        | exact absurd (hN.hA _ h4).1 h3
        | simp [h1, h2, h3, h4, h5, h6, h7]
  -- (a) the incidences of `B`: images and the rest
  set I1 := (S1 C Y A B).image img1
  set I2 := (S2 C A B).image (img2 C)
  set I3 := (S3 C X Y).image img1
  set ID := Dd1.image img1
  set cls : Lab d × Fin d → ℕ := fun q => if back q ∈ A ∧ C.Cov (back q) ∧ ¬ C.Good B (back q) then
    (if C.Cov q.1 then 1 else 4) else (if C.Cov (back q) then 2 else 3)
  have hI1 : ∀ q ∈ I1, q ∈ T ∧ cls q = 1 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    simp only [S1, mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨hA, hc, hg, ha, hy, hyc⟩ := hp
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hN.normY _ hy hyc, mem_univ _⟩, ?_⟩, ?_⟩
    · rw [tgt_eq_back, back_img1]; exact (hN.hA _ hA).1
    · simp only [cls]
      rw [back_img1, if_pos ⟨hA, hc, hg⟩, if_pos (show C.Cov (img1 p).1 from hyc)]
  have hI2 : ∀ q ∈ I2, q ∈ T ∧ cls q = 2 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    simp only [S2, mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨hA, hg, ha, hc, hm, hs⟩ := hp
    have hb := back_img2 (C := C) hc
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hN.close _ hA hg _ ⟨_, rfl⟩ hs, mem_univ _⟩, ?_⟩, ?_⟩
    · rw [tgt_eq_back, hb]; exact hm
    · have hgood : C.Good B (C.mate (tgt p)) := by
        right; rw [C.mate_mate hc]; exact ⟨ha, hN.close _ hA hg _ (tgt_adj p) ha⟩
      simp only [cls, hb]
      rw [if_neg (fun h => h.2.2 hgood), if_pos (C.cov_mate hc)]
  have hI3 : ∀ q ∈ I3, q ∈ T ∧ cls q = 3 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    simp only [S3, mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨⟨hX, hh⟩, ha, hy⟩ := hp
    have hyc : C.Cov (tgt p) := by
      by_contra hc
      exact C.holes_indep ⟨(hN.hX _ hX).1, hh⟩ ⟨ha, hc⟩ (tgt_adj p)
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hN.normY _ hy hyc, mem_univ _⟩, ?_⟩, ?_⟩
    · rw [tgt_eq_back, back_img1]; exact (hN.hX _ hX).1
    · simp only [cls]
      rw [back_img1, if_neg (fun h => hh h.2.1), if_neg hh]
  have hID : ∀ q ∈ ID, q ∈ T ∧ cls q = 4 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    simp only [Dd1, mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨hA, hc, hg, ha, hy, hyc⟩ := hp
    have hB : tgt p ∈ B := by
      by_contra hB
      exact hN.conv _ ⟨ha, hyc⟩ (hN.hY _ hy).2 hB _ hA (tgt_adj p)
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hB, mem_univ _⟩, ?_⟩, ?_⟩
    · rw [tgt_eq_back, back_img1]; exact (hN.hA _ hA).1
    · simp only [cls]
      rw [back_img1, if_pos ⟨hA, hc, hg⟩, if_neg (show ¬ C.Cov (img1 p).1 from hyc)]
  have hdisj : ∀ (U V : Finset (Lab d × Fin d)) (a b : ℕ), a ≠ b → (∀ q ∈ U, q ∈ T ∧ cls q = a) →
      (∀ q ∈ V, q ∈ T ∧ cls q = b) → Disjoint U V := by
    intro U V a b hab hU hV
    rw [Finset.disjoint_left]; intro q h1 h2
    exact hab ((hU q h1).2.symm.trans (hV q h2).2)
  have d12 := hdisj I1 I2 1 2 (by norm_num) hI1 hI2
  have d123 : Disjoint (I1 ∪ I2) I3 := by
    rw [disjoint_union_left]
    exact ⟨hdisj I1 I3 1 3 (by norm_num) hI1 hI3, hdisj I2 I3 2 3 (by norm_num) hI2 hI3⟩
  have d1234 : Disjoint (I1 ∪ I2 ∪ I3) ID := by
    rw [disjoint_union_left, disjoint_union_left]
    exact ⟨⟨hdisj I1 ID 1 4 (by norm_num) hI1 hID, hdisj I2 ID 2 4 (by norm_num) hI2 hID⟩,
      hdisj I3 ID 3 4 (by norm_num) hI3 hID⟩
  have hsubU : I1 ∪ I2 ∪ I3 ∪ ID ⊆ T := by
    intro q hq
    simp only [mem_union] at hq
    rcases hq with ((h | h) | h) | h
    · exact (hI1 q h).1
    · exact (hI2 q h).1
    · exact (hI3 q h).1
    · exact (hID q h).1
  have hT : C.sumAct (wIn w) B = ∑ q ∈ I1, wIn w q.1 q.2 + ∑ q ∈ I2, wIn w q.1 q.2 +
      ∑ q ∈ I3, wIn w q.1 q.2 + ∑ q ∈ ID, wIn w q.1 q.2 + ∑ q ∈ T \ (I1 ∪ I2 ∪ I3 ∪ ID), wIn w q.1 q.2 := by
    unfold sumAct
    rw [← sum_sdiff hsubU, add_comm, sum_union d1234, sum_union d123, sum_union d12]
  have hs1 : ∑ q ∈ I1, wIn w q.1 q.2 = ∑ p ∈ S1 C Y A B, w p.1 p.2 := by
    rw [sum_image (fun a _ b _ h => img1_inj h)]
    apply sum_congr rfl; intro p _; rw [wIn_back, back_img1]; rfl
  have hs2 : ∑ q ∈ I2, wIn w q.1 q.2 = ∑ p ∈ S2 C A B, w (C.mate (tgt p)) p.2 := by
    rw [sum_image (fun a ha b hb h => img2_inj (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1 h)]
    apply sum_congr rfl; intro p hp; rw [wIn_back, back_img2 (mem_filter.mp hp).2.2.2.1]; rfl
  have hs3 : ∑ q ∈ I3, wIn w q.1 q.2 = ∑ p ∈ S3 C X Y, w p.1 p.2 := by
    rw [sum_image (fun a _ b _ h => img1_inj h)]
    apply sum_congr rfl; intro p _; rw [wIn_back, back_img1]; rfl
  have hsD : ∑ q ∈ ID, wIn w q.1 q.2 = ∑ p ∈ Dd1, w p.1 p.2 := by
    rw [sum_image (fun a _ b _ h => img1_inj h)]
    apply sum_congr rfl; intro p _; rw [wIn_back, back_img1]; rfl
  have hcardU : ((T \ (I1 ∪ I2 ∪ I3 ∪ ID)).card : ℝ) = T.card - ((S1 C Y A B).card + (S2 C A B).card +
      (S3 C X Y).card + Dd1.card) := by
    rw [card_sdiff_of_subset hsubU, card_union_of_disjoint d1234, card_union_of_disjoint d123,
      card_union_of_disjoint d12, card_image_of_injective _ (fun a b h => img1_inj h),
      card_image_of_injOn (fun a ha b hb h => img2_inj (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1 h),
      card_image_of_injective _ (fun a b h => img1_inj h), card_image_of_injective _ (fun a b h => img1_inj h)]
    rw [Nat.cast_sub (by
      have := card_le_card hsubU
      rw [card_union_of_disjoint d1234, card_union_of_disjoint d123,
        card_union_of_disjoint d12, card_image_of_injective _ (fun a b h => img1_inj h),
        card_image_of_injOn (fun a ha b hb h => img2_inj (mem_filter.mp ha).2.2.2.1 (mem_filter.mp hb).2.2.2.1 h),
        card_image_of_injective _ (fun a b h => img1_inj h),
        card_image_of_injective _ (fun a b h => img1_inj h)] at this
      exact this)]
    push_cast; ring
  -- bounds
  have hR0 : 0 ≤ ∑ q ∈ T \ (I1 ∪ I2 ∪ I3 ∪ ID), wIn w q.1 q.2 := sum_nonneg fun q _ => hw0 _ _
  have hR1 : ∑ q ∈ T \ (I1 ∪ I2 ∪ I3 ∪ ID), wIn w q.1 q.2 ≤ (T \ (I1 ∪ I2 ∪ I3 ∪ ID)).card := by
    calc _ ≤ ∑ q ∈ T \ (I1 ∪ I2 ∪ I3 ∪ ID), (1 : ℝ) := sum_le_sum fun q _ => hw1 _ _
      _ = _ := by simp
  have hD0 : 0 ≤ ∑ p ∈ Dd1, w (tgt p) p.2 := sum_nonneg fun q _ => hw0 _ _
  have hD1 : ∑ p ∈ Dd1, w (tgt p) p.2 ≤ Dd1.card := by
    calc _ ≤ ∑ p ∈ Dd1, (1 : ℝ) := sum_le_sum fun q _ => hw1 _ _
      _ = _ := by simp
  have hUH0 : 0 ≤ ∑ p ∈ UH, w p.1 p.2 := sum_nonneg fun q _ => hw0 _ _
  have hUH1 : ∑ p ∈ UH, w p.1 p.2 ≤ UH.card := by
    calc _ ≤ ∑ p ∈ UH, (1 : ℝ) := sum_le_sum fun q _ => hw1 _ _
      _ = _ := by simp
  have hE : |∑ p ∈ S2 C A B, w (C.mate (tgt p)) p.2 - ∑ p ∈ S2 C A B, w (tgt p) p.2| ≤
      ∑ p ∈ S2 C A B, |w (C.mate (tgt p)) p.2 - w (tgt p) p.2| := by
    rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  -- escapes and losses
  have hesc : ∑ p ∈ E1b, w p.1 p.2 + ∑ p ∈ E3, w p.1 p.2 + ∑ p ∈ E2s, w (tgt p) p.2 ≤ eF C X Y := by
    have b1 : ∑ p ∈ E1b, w p.1 p.2 ≤ E1b.card := by
      calc _ ≤ ∑ p ∈ E1b, (1 : ℝ) := sum_le_sum fun q _ => hw1 _ _
        _ = _ := by simp
    have b3 : ∑ p ∈ E3, w p.1 p.2 ≤ E3.card := by
      calc _ ≤ ∑ p ∈ E3, (1 : ℝ) := sum_le_sum fun q _ => hw1 _ _
        _ = _ := by simp
    have b2 : ∑ p ∈ E2s, w (tgt p) p.2 ≤ E2s.card := by
      calc _ ≤ ∑ p ∈ E2s, (1 : ℝ) := sum_le_sum fun q _ => hw1 _ _
        _ = _ := by simp
    have hc : E1b.card + E3.card + E2s.card ≤ eF C X Y := by
      have dA : Disjoint E1b E2s := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (mem_filter.mp h1).2.2.1 (mem_filter.mp h2).2.1
      have dB : Disjoint (E1b ∪ E2s) E3 := by
        rw [disjoint_union_left]; constructor
        · rw [Finset.disjoint_left]; intro p h1 h2
          exact (mem_filter.mp (mem_product.mp (mem_filter.mp h2).1).1).2 (mem_filter.mp h1).2.1
        · rw [Finset.disjoint_left]; intro p h1 h2
          have hpA : p.1 ∈ A := (mem_product.mp (mem_filter.mp h1).1).1
          have hc : C.Cov p.1 := by
            by_contra h
            exact (mem_filter.mp h1).2.2.2.1 (by
              by_contra h'
              exact C.holes_indep ⟨(hN.hA _ hpA).1, h⟩ ⟨(mem_filter.mp h1).2.2.1, h'⟩ (tgt_adj p))
          exact (mem_filter.mp (mem_product.mp (mem_filter.mp h2).1).1).2 hc
      have := card_le_card (show E1b ∪ E2s ∪ E3 ⊆ (X ×ˢ (univ : Finset (Fin d))).filter
          (fun p => C.Act (tgt p) ∧ tgt p ∉ Y) by
        intro p hp
        simp only [mem_union] at hp
        rcases hp with (h | h) | h
        · obtain ⟨hpp, hc, -, ha, hy⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hN.normA _ (mem_product.mp hpp).1 hc, mem_univ _⟩, ha, hy⟩
        · obtain ⟨hpp, hg, ha, hnc, hy⟩ := mem_filter.mp h
          have hpA : p.1 ∈ A := (mem_product.mp hpp).1
          have hc : C.Cov p.1 := by
            by_contra h'
            exact C.holes_indep ⟨(hN.hA _ hpA).1, h'⟩ ⟨ha, hnc⟩ (tgt_adj p)
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hN.normA _ hpA hc, mem_univ _⟩, ha, hy⟩
        · obtain ⟨hpp, ha, hy⟩ := mem_filter.mp h
          exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hpp).1).1, mem_univ _⟩, ha, hy⟩)
      rw [card_union_of_disjoint dB, card_union_of_disjoint dA] at this
      unfold eF; omega
    have : ((E1b.card + E3.card + E2s.card : ℕ) : ℝ) ≤ eF C X Y := by exact_mod_cast hc
    push_cast at this
    linarith
  have hLo : ∑ p ∈ Lo, w (tgt p) p.2 ≤ Lorph C A B := by
    calc _ ≤ ∑ p ∈ Lo, (1 : ℝ) := sum_le_sum fun q _ => hw1 _ _
      _ = _ := by simp [Lorph, Lo]
  have hLi : ∑ p ∈ Li, w (tgt p) p.2 ≤ Limg C A B := by
    calc _ ≤ ∑ p ∈ Li, (1 : ℝ) := sum_le_sum fun q _ => hw1 _ _
      _ = _ := by simp [Limg, Li]
  have hLo0 : 0 ≤ ∑ p ∈ Lo, w (tgt p) p.2 := sum_nonneg fun q _ => hw0 _ _
  have hLi0 : 0 ≤ ∑ p ∈ Li, w (tgt p) p.2 := sum_nonneg fun q _ => hw0 _ _
  have hE10 : 0 ≤ ∑ p ∈ E1b, w p.1 p.2 := sum_nonneg fun q _ => hw0 _ _
  have hE30 : 0 ≤ ∑ p ∈ E3, w p.1 p.2 := sum_nonneg fun q _ => hw0 _ _
  have hE20 : 0 ≤ ∑ p ∈ E2s, w (tgt p) p.2 := sum_nonneg fun q _ => hw0 _ _
  rw [hT, hs1, hs2, hs3, hsD, hb, hc, hd, he]
  rw [abs_le]
  constructor
  · rw [abs_le] at hE; linarith [hE.1]
  · rw [abs_le] at hE; rw [hcardU] at hR1; linarith [hE.2]

end ErasedChart

end X1362
