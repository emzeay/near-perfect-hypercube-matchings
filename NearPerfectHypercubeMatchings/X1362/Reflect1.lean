import X1362.ErasedChart

/-!
# The reflected incidence count

`X1362-proof.md` l. 1768–1890 (M1.2). Work at an oriented normalized cut
`(X, Y, A, B)`: `X, A` on the source side `ev`, `Y, B` on the other, covered
labels of `A` in `X`, covered labels of `Y` in `B`, every active physical
neighbour of a good source in `B` (`G = A_H ∪ {a covered : μ(a) active ∈ B}`),
and no physical edge from `A` to an active target hole outside `B`.

Count incidences `(source, transverse direction i)` from `A` and from
`X_H` into `B × [d]`:

1. from a bad source, directly onto a covered target in `Y`;
2. from a good source `a` with covered nonorphan target `y = a^i`, by
   reflection: flipping the direction `s` of the old edge at `y` gives the
   incidence `(μ(y), i)` with target `a^s`;
3. from `X_H`, directly onto a target in `Y`.

Distinct classes are told apart by the source `flipL i b` of the image
`(b, i)`, and each image recovers its incidence, so the images are distinct.
They also avoid the stars `W` of the holes in `A \ X`. Every other incidence
is a loss: an erased target, a diffuse escape (`e_F`), a hole target in `Y`
(`e_⊥(A_cov, Y_H)`), an orphan target, or a missing image. This gives
**`reflect_count`**: `d|A| + d|X_H| + |W| ≤ d|B| + L_src + e_F + e_⊥ + L_orph + L_img`.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

/-- Good sources. -/
def Good (B : Finset (Lab d)) (a : Lab d) : Prop := ¬ C.Cov a ∨ (C.Act (C.mate a) ∧ C.mate a ∈ B)

/-- The hypotheses on an oriented normalized cut. -/
structure NormCut (ev : Lab d → Prop) (X Y A B : Finset (Lab d)) : Prop where
  hev : ∀ u v, (labG d).Adj u v → (ev u ↔ ¬ ev v)
  hX : ∀ x ∈ X, C.Act x ∧ ev x
  hY : ∀ y ∈ Y, C.Act y ∧ ¬ ev y
  hA : ∀ a ∈ A, C.Act a ∧ ev a
  hB : ∀ b ∈ B, C.Act b ∧ ¬ ev b
  normA : ∀ a ∈ A, C.Cov a → a ∈ X
  normY : ∀ y ∈ Y, C.Cov y → y ∈ B
  close : ∀ a ∈ A, C.Good B a → ∀ y, (labG d).Adj a y → C.Act y → y ∈ B
  conv : ∀ y, C.Hole y → ¬ ev y → y ∉ B → ∀ a ∈ A, ¬ (labG d).Adj a y

/-- The transverse target of an incidence. -/
def tgt (p : Lab d × Fin d) : Lab d := flipL (some p.2) p.1

lemma tgt_adj (p : Lab d × Fin d) : (labG d).Adj p.1 (tgt p) := ⟨some p.2, rfl⟩

variable {C} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

open Classical in
/-- Successful class-1 incidences. -/
noncomputable def S1 (C : ErasedChart d) (Y A B : Finset (Lab d)) : Finset (Lab d × Fin d) :=
  (A ×ˢ univ).filter fun p => C.Cov p.1 ∧ ¬ C.Good B p.1 ∧ C.Act (tgt p) ∧ tgt p ∈ Y ∧ C.Cov (tgt p)

open Classical in
/-- Successful class-2 incidences. -/
noncomputable def S2 (C : ErasedChart d) (A B : Finset (Lab d)) : Finset (Lab d × Fin d) :=
  (A ×ˢ univ).filter fun p => C.Good B p.1 ∧ C.Act (tgt p) ∧ C.Cov (tgt p) ∧ C.Act (C.mate (tgt p)) ∧
    C.Act (flipL (C.mdir (tgt p)) p.1)

open Classical in
/-- Successful class-3 incidences. -/
noncomputable def S3 (C : ErasedChart d) (X Y : Finset (Lab d)) : Finset (Lab d × Fin d) :=
  ((X.filter fun x => ¬ C.Cov x) ×ˢ univ).filter fun p => C.Act (tgt p) ∧ tgt p ∈ Y

open Classical in
/-- The unused stars of holes of `A` outside `X`. -/
noncomputable def Wst (C : ErasedChart d) (X A : Finset (Lab d)) : Finset (Lab d × Fin d) :=
  (((A.filter fun a => ¬ C.Cov a) \ X) ×ˢ univ).filter fun p => C.Act (tgt p)

/-- The image of an incidence of class 2. -/
noncomputable def img2 (C : ErasedChart d) (p : Lab d × Fin d) : Lab d × Fin d :=
  (flipL (C.mdir (tgt p)) p.1, p.2)

/-- The image of a direct incidence. -/
def img1 (p : Lab d × Fin d) : Lab d × Fin d := (tgt p, p.2)

/-- The source of an image. -/
def back (q : Lab d × Fin d) : Lab d := flipL (some q.2) q.1

lemma back_img1 (p : Lab d × Fin d) : back (img1 p) = p.1 := by
  simp [back, img1, tgt, flip_flip]

lemma back_img2 {p : Lab d × Fin d} (h : C.Cov (tgt p)) : back (img2 C p) = C.mate (tgt p) := by
  simp only [back, img2]
  rw [flipL_comm, C.mate_eq_flip h]; rfl

lemma img1_inj {p q : Lab d × Fin d} (h : img1 p = img1 q) : p = q := by
  have h1 := congrArg back h
  rw [back_img1, back_img1] at h1
  have h2 : (img1 p).2 = (img1 q).2 := by rw [h]
  exact Prod.ext h1 h2

lemma img2_inj {p q : Lab d × Fin d} (hp : C.Cov (tgt p)) (hq : C.Cov (tgt q)) (h : img2 C p = img2 C q) :
    p = q := by
  have h1 := congrArg back h
  rw [back_img2 hp, back_img2 hq] at h1
  have h2 : tgt p = tgt q := by
    rw [← C.mate_mate hp, ← C.mate_mate hq, h1]
  have h3 : p.2 = q.2 := by
    have : (img2 C p).2 = (img2 C q).2 := by rw [h]
    exact this
  refine Prod.ext ?_ h3
  have := congrArg (flipL (some p.2)) h2
  simp only [tgt] at this
  rw [flipL_flipL, h3, flipL_flipL] at this
  exact this

open Classical in
/-- **The images are distinct elements of `B × [d]`.** -/
theorem images_le (hN : C.NormCut ev X Y A B) :
    (S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card + (Wst C X A).card ≤ d * B.card := by
  set T := B ×ˢ (univ : Finset (Fin d))
  set P1 := fun q : Lab d × Fin d => back q ∈ A ∧ C.Cov (back q) ∧ ¬ C.Good B (back q)
  set R1 := T.filter P1
  set R2 := T.filter fun q => C.Cov (back q) ∧ ¬ P1 q
  set R3 := T.filter fun q => ¬ C.Cov (back q) ∧ back q ∈ X
  set R4 := T.filter fun q => ¬ C.Cov (back q) ∧ back q ∉ X
  -- class 1
  have h1 : (S1 C Y A B).card ≤ R1.card := by
    refine card_le_card_of_injOn img1 ?_ (fun p _ q _ h => img1_inj h)
    intro p hp
    simp only [S1, mem_coe, mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨hA, hc, hg, ha, hy, hyc⟩ := hp
    simp only [R1, P1, mem_coe, mem_filter, T, mem_product, mem_univ, and_true, back_img1]
    exact ⟨hN.normY _ hy hyc, hA, hc, hg⟩
  -- class 2
  have h2 : (S2 C A B).card ≤ R2.card := by
    refine card_le_card_of_injOn (img2 C) ?_ ?_
    · intro p hp
      simp only [S2, mem_coe, mem_filter, mem_product, mem_univ, and_true] at hp
      obtain ⟨hA, hg, ha, hc, hm, hs⟩ := hp
      have hyB : tgt p ∈ B := hN.close _ hA hg _ (tgt_adj p) ha
      have hsB : flipL (C.mdir (tgt p)) p.1 ∈ B := hN.close _ hA hg _ ⟨_, rfl⟩ hs
      simp only [R2, P1, mem_coe, mem_filter, T, mem_product, mem_univ, and_true, back_img2 hc]
      refine ⟨hsB, C.cov_mate hc, ?_⟩
      rintro ⟨-, -, hbad⟩
      apply hbad; right; rw [C.mate_mate hc]; exact ⟨ha, hyB⟩
    · intro p hp q hq h
      simp only [S2, mem_coe, mem_filter] at hp hq
      exact img2_inj hp.2.2.2.1 hq.2.2.2.1 h
  -- class 3
  have h3 : (S3 C X Y).card ≤ R3.card := by
    refine card_le_card_of_injOn img1 ?_ (fun p _ q _ h => img1_inj h)
    intro p hp
    simp only [S3, mem_coe, mem_filter, mem_product, mem_univ, and_true] at hp
    obtain ⟨⟨hX, hh⟩, ha, hy⟩ := hp
    simp only [R3, mem_coe, mem_filter, T, mem_product, mem_univ, and_true, back_img1]
    refine ⟨hN.normY _ hy ?_, hh, hX⟩
    -- the target of a hole is covered
    by_contra hc
    exact C.holes_indep ⟨(hN.hX _ hX).1, hh⟩ ⟨ha, hc⟩ (tgt_adj p)
  -- the unused stars
  have h4 : (Wst C X A).card ≤ R4.card := by
    refine card_le_card_of_injOn img1 ?_ (fun p _ q _ h => img1_inj h)
    intro p hp
    simp only [Wst, mem_coe, mem_filter, mem_product, mem_univ, and_true, mem_sdiff] at hp
    obtain ⟨⟨⟨hA, hh⟩, hX⟩, ha⟩ := hp
    simp only [R4, mem_coe, mem_filter, T, mem_product, mem_univ, and_true, back_img1]
    exact ⟨hN.close _ hA (Or.inl hh) _ (tgt_adj p) ha, hh, hX⟩
  -- the four regions are disjoint in `B × [d]`
  have hU : R1.card + R2.card + R3.card + R4.card ≤ T.card := by
    have d12 : Disjoint R1 R2 := disjoint_filter.mpr fun q _ h1 h2 => h2.2 h1
    have d123 : Disjoint (R1 ∪ R2) R3 := by
      rw [disjoint_union_left]
      exact ⟨disjoint_filter.mpr fun q _ h1 h2 => h2.1 h1.2.1, disjoint_filter.mpr fun q _ h1 h2 => h2.1 h1.1⟩
    have d1234 : Disjoint (R1 ∪ R2 ∪ R3) R4 := by
      rw [disjoint_union_left, disjoint_union_left]
      exact ⟨⟨disjoint_filter.mpr fun q _ h1 h2 => h2.1 h1.2.1, disjoint_filter.mpr fun q _ h1 h2 => h2.1 h1.1⟩,
        disjoint_filter.mpr fun q _ h1 h2 => h2.2 h1.2⟩
    have := card_le_card (show R1 ∪ R2 ∪ R3 ∪ R4 ⊆ T by
      intro q hq; simp only [mem_union, R1, R2, R3, R4, mem_filter] at hq; tauto)
    rw [card_union_of_disjoint d1234, card_union_of_disjoint d123, card_union_of_disjoint d12] at this
    exact this
  have hT : T.card = d * B.card := by
    rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  omega

end ErasedChart

end X1362
