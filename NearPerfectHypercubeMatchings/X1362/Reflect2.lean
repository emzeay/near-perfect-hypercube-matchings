import X1362.Reflect1

/-!
# The reflected incidence count: losses

`X1362-proof.md` l. 1768–1890. Every source incidence is a success or one
of the listed losses. Escapes from `A` (covered sources, hence in `X`) and
from `X_H` are distinct escapes of `X`; hole-target deductions land in
`Y_H ∩ B` by the converse hole restriction. Together with `images_le` this
gives **`reflect_count`**:
`d|A| + d|X_H| + |W| + d|Y_H \ B| ≤ d|B| + d|Y_H| + L_src + e_F + L_orph + L_img`,
i.e. `|W| + d|Y_H \ B| ≤ d S_* + e_F + L_*`.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

open Classical in
/-- Source incidences onto erased targets. -/
noncomputable def Lsrc (C : ErasedChart d) (X A : Finset (Lab d)) : ℕ :=
  ((A ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card +
  (((X.filter fun x => ¬ C.Cov x) ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card

open Classical in
/-- Diffuse escapes: active transverse incidences from `X` to targets outside `Y`. -/
noncomputable def eF (C : ErasedChart d) (X Y : Finset (Lab d)) : ℕ :=
  ((X ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y).card

open Classical in
/-- Incidences from good sources onto orphan targets. -/
noncomputable def Lorph (C : ErasedChart d) (A B : Finset (Lab d)) : ℕ :=
  ((A ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Good B p.1 ∧ C.Act (tgt p) ∧ C.Cov (tgt p) ∧ ¬ C.Act (C.mate (tgt p))).card

open Classical in
/-- Missing reflected images. -/
noncomputable def Limg (C : ErasedChart d) (A B : Finset (Lab d)) : ℕ :=
  ((A ×ˢ (univ : Finset (Fin d))).filter fun p =>
    C.Good B p.1 ∧ C.Act (tgt p) ∧ C.Cov (tgt p) ∧ C.Act (C.mate (tgt p)) ∧
      ¬ C.Act (flipL (C.mdir (tgt p)) p.1)).card

open Classical in
/-- **The reflected incidence count.** -/
theorem reflect_count (hN : C.NormCut ev X Y A B) :
    d * A.card + d * (X.filter fun x => ¬ C.Cov x).card + (Wst C X A).card +
        d * ((Y.filter fun y => ¬ C.Cov y) \ B).card ≤
      d * B.card + d * (Y.filter fun y => ¬ C.Cov y).card + Lsrc C X A + eF C X Y +
        Lorph C A B + Limg C A B := by
  have himg := images_le hN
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
  -- hole-target deductions land in `Y_H ∩ B`
  have hded : Dd.card + d * (YH \ B).card ≤ d * YH.card := by
    have hsub : Dd.card ≤ ((YH.filter fun y => y ∈ B) ×ˢ (univ : Finset (Fin d))).card := by
      refine card_le_card_of_injOn img1 ?_ (fun p _ q _ h => img1_inj h)
      intro p hp
      simp only [Dd, LA, mem_coe, mem_filter, mem_product, mem_univ, and_true] at hp
      obtain ⟨hA, hc, hy, hh⟩ := hp
      simp only [mem_coe, mem_product, mem_filter, mem_univ, and_true, img1, YH]
      refine ⟨⟨hy, hh⟩, ?_⟩
      by_contra hB
      exact hN.conv _ ⟨(hN.hY _ hy).1, hh⟩ (hN.hY _ hy).2 hB _ hA (tgt_adj p)
    rw [card_product, card_univ, Fintype.card_fin] at hsub
    have hsplit := card_filter_add_card_filter_not (s := YH) (fun y => y ∈ B)
    have e : YH.filter (fun y => ¬ y ∈ B) = YH \ B := by ext; simp
    rw [e] at hsplit
    nlinarith
  have hF : F1.card + F3.card = Lsrc C X A := rfl
  have hLo : Lo.card = Lorph C A B := rfl
  have hLi : Li.card = Limg C A B := rfl
  omega

end ErasedChart

end X1362
