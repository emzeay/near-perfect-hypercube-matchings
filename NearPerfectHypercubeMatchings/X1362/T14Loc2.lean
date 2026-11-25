import X1362.T14Loc1
import X1362.M2Net1

/-!
# Localization, part 2: the slab boundary (Theorem 14, step 4)

`X1362-proof.md` l. 2214–2219. For the diffuse threshold set of one slab,
with tags `T_s`, the cube boundary satisfies
`outDeg T_s + d|X_s| = 2 e_F(s) + 2 · (erased incidences of X_s) + d|Y_s|`
(**`slab_bdry`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
/-- Incidences of `S` onto erased tags. -/
noncomputable def inS (S : Finset (Lab d)) : ℕ :=
  ((S ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card

lemma lpar_tgt (p : Lab d × Fin d) : lpar (tgt p) = lpar p.1 + 1 := lpar_flipL _ _

open Classical in
/-- Counting the incidences of `S` by a predicate on the target. -/
lemma card_inc (S : Finset (Lab d)) (P : Lab d → Prop) :
    ((S ×ˢ (univ : Finset (Fin d))).filter fun p => P (tgt p)).card =
      ∑ v ∈ S, (univ.filter fun i : Fin d => P (flipL (some i) v)).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl; intro v _; rw [card_eq_sum_ones, sum_filter]; rfl

open Classical in
/-- **The slab boundary.** -/
theorem slab_bdry (X Y : Finset (Lab d)) (s : Bool) (hX : ∀ x ∈ X, C.Act x ∧ lpar x = 0)
    (hY : ∀ y ∈ Y, C.Act y ∧ lpar y = 1) :
    outDeg ((slab X s ∪ slab Y s).image Prod.snd) + d * (slab X s).card =
      2 * C.eFs X Y s + 2 * C.inS (slab X s) + d * (slab Y s).card := by
  set Ds := slab X s ∪ slab Y s
  set T := Ds.image Prod.snd
  have hsl : ∀ v ∈ Ds, v.1 = s := by
    intro v hv; rcases mem_union.mp hv with h | h <;> exact (mem_filter.mp h).2
  have hinj : Set.InjOn Prod.snd (Ds : Set (Lab d)) := by
    intro a ha b hb h; exact Prod.ext ((hsl a ha).trans (hsl b hb).symm) h
  have hmemT : ∀ v : Lab d, v.1 = s → (v.2 ∈ T ↔ v ∈ Ds) := by
    intro v hv
    constructor
    · intro h; obtain ⟨w, hw, he⟩ := mem_image.mp h
      have : w = v := Prod.ext ((hsl w hw).trans hv.symm) he
      rw [← this]; exact hw
    · intro h; exact mem_image_of_mem _ h
  have hdisj : Disjoint (slab X s) (slab Y s) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (hX v (mem_filter.mp h1).1).2; have b := (hY v (mem_filter.mp h2).1).2
    rw [a] at b; exact absurd b (by decide)
  -- the boundary, label by label
  have hout : outDeg T = ∑ v ∈ Ds, (univ.filter fun i : Fin d => flipL (some i) v ∉ Ds).card := by
    unfold outDeg
    rw [sum_image hinj]
    apply sum_congr rfl; intro v hv
    congr 1; ext i
    simp only [mem_filter, mem_univ, true_and]
    have := hmemT (flipL (some i) v) (by simp [hsl v hv])
    simp only [flipL_some] at this ⊢
    rw [this]
  rw [hout, sum_union hdisj]
  -- from `X_s`: the targets outside `Y`
  have hXs : ∑ v ∈ slab X s, (univ.filter fun i : Fin d => flipL (some i) v ∉ Ds).card =
      C.eFs X Y s + C.inS (slab X s) := by
    unfold eFs inS
    simp only [card_eq_sum_ones, sum_filter, sum_product]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro v hv
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _
    have hv0 := (hX v (mem_filter.mp hv).1).2
    have hpar : lpar (flipL (some i) v) = 1 := by rw [lpar_flipL, hv0]; rfl
    have hnX : flipL (some i) v ∉ X := fun hx => by
      have := (hX _ hx).2; rw [hpar] at this; exact absurd this (by decide)
    have hmem : flipL (some i) v ∈ Ds ↔ flipL (some i) v ∈ Y := by
      simp only [Ds, mem_union, slab, mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact absurd h hnX
        · exact h
      · intro h; exact Or.inr ⟨h, by simp [(mem_filter.mp hv).2]⟩
    show (if flipL (some i) v ∉ Ds then 1 else 0) =
      (if C.Act (flipL (some i) v) ∧ flipL (some i) v ∉ Y then 1 else 0) +
      (if ¬ C.Act (flipL (some i) v) then 1 else 0)
    simp only [hmem]
    by_cases hy : flipL (some i) v ∈ Y
    · have ha : C.Act (flipL (some i) v) := (hY _ hy).1
      simp only [flipL_some] at hy ha ⊢; simp [hy, ha]
    · by_cases ha : C.Act (flipL (some i) v) <;> simp only [flipL_some] at hy ha ⊢ <;> simp [hy, ha]
  -- the incidences from `X_s` into `Y` and the rest
  have hXY : ((slab X s ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ Y).card + C.eFs X Y s +
      C.inS (slab X s) = d * (slab X s).card := by
    unfold eFs inS
    rw [show d * (slab X s).card = ∑ v ∈ slab X s, ∑ _i : Fin d, (1 : ℕ) by simp [mul_comm]]
    simp only [card_eq_sum_ones, sum_filter, sum_product]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro v _
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    show (if flipL (some i) v ∈ Y then 1 else 0) +
      (if C.Act (flipL (some i) v) ∧ flipL (some i) v ∉ Y then 1 else 0) +
      (if ¬ C.Act (flipL (some i) v) then 1 else 0) = 1
    by_cases hy : flipL (some i) v ∈ Y
    · have ha : C.Act (flipL (some i) v) := (hY _ hy).1
      simp only [flipL_some] at hy ha ⊢; simp [hy, ha]
    · by_cases ha : C.Act (flipL (some i) v) <;> simp only [flipL_some] at hy ha ⊢ <;> simp [hy, ha]
  -- from `Y_s`: the targets outside `X`, by the bijection with the incidences from `X_s` into `Y`
  have hb : ((slab X s ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ Y).card =
      ((slab Y s ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ X).card := by
    apply card_bij (fun p _ => img1 p)
    · intro p hp
      simp only [mem_filter, mem_product, mem_univ, and_true, slab] at hp ⊢
      refine ⟨⟨hp.2, ?_⟩, ?_⟩
      · rw [img1, tgt_slab]; exact hp.1.2
      · simp only [img1]; rw [show tgt (tgt p, p.2) = p.1 by simp [tgt, flip_flip]]; exact hp.1.1
    · intro p _ q _ h; exact img1_inj h
    · intro q hq
      simp only [mem_filter, mem_product, mem_univ, and_true, slab] at hq
      refine ⟨(back q, q.2), ?_, img1_back q⟩
      simp only [mem_filter, mem_product, mem_univ, and_true, slab, tgt_back]
      exact ⟨⟨hq.2, by rw [show back q = tgt q from rfl, tgt_slab]; exact hq.1.2⟩, hq.1.1⟩
  have hYs : ∑ v ∈ slab Y s, (univ.filter fun i : Fin d => flipL (some i) v ∉ Ds).card +
      ((slab Y s ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ X).card = d * (slab Y s).card := by
    rw [show d * (slab Y s).card = ∑ v ∈ slab Y s, ∑ _i : Fin d, (1 : ℕ) by simp [mul_comm]]
    simp only [card_eq_sum_ones, sum_filter, sum_product]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro v hv
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _
    have hv1 := (hY v (mem_filter.mp hv).1).2
    have hnY : flipL (some i) v ∉ Y := fun hy => by
      have := (hY _ hy).2; rw [lpar_flipL, hv1] at this; exact absurd this (by decide)
    have hmem : flipL (some i) v ∈ Ds ↔ flipL (some i) v ∈ X := by
      simp only [Ds, mem_union, slab, mem_filter]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact h
        · exact absurd h hnY
      · intro h; exact Or.inl ⟨h, by simp [(mem_filter.mp hv).2]⟩
    show (if flipL (some i) v ∉ Ds then 1 else 0) + (if flipL (some i) v ∈ X then 1 else 0) = 1
    simp only [hmem]
    by_cases hx : flipL (some i) v ∈ X <;> simp only [flipL_some] at hx ⊢ <;> simp [hx]
  rw [hXs]
  omega

end ErasedChart

end X1362
