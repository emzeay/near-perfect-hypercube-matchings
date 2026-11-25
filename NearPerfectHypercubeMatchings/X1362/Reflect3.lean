import X1362.Reflect2

/-!
# Erasure charges

`X1362-proof.md` l. 1812–1846. With `r = |Ω|`:

* globally, `L_src ≤ 2dr`, `L_orph ≤ dr` and `L_img ≤ dr`, each by an
  injection into `Ω × [d]` (an erased label on a fixed side is determined by
  its tag), so `L_* ≤ 4dr` (**`lstar_le_global`**);
* locally, if every active label has at most `θd` neighbouring tags among
  the erased tags and the tags of active orphans, then
  `L_* ≤ θd(|A| + |X_H| + |B|)` (**`lstar_le_local`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

/-- The two labels with a common tag lie on opposite sides. -/
lemma side_inj (hev : ∀ u v, (labG d).Adj u v → (ev u ↔ ¬ ev v)) {u v : Lab d}
    (h : ev u ↔ ev v) (ht : u.2 = v.2) : u = v := by
  by_contra hne
  have : v = flipL none u := by
    obtain ⟨b, t⟩ := u; obtain ⟨b', t'⟩ := v
    simp only at ht; subst ht
    simp only [flipL_none, Prod.mk.injEq, and_true]
    cases b <;> cases b' <;> simp_all
  have := hev u v ⟨none, this⟩
  tauto

lemma ev_adj (hN : C.NormCut ev X Y A B) {u v : Lab d} (h : (labG d).Adj u v) : ev u ↔ ¬ ev v :=
  hN.hev u v h

open Classical in
/-- **The global erasure charge.** -/
theorem lstar_le_global (hN : C.NormCut ev X Y A B) :
    Lsrc C X A + Lorph C A B + Limg C A B ≤ 4 * d * C.Om.card := by
  set T := C.Om ×ˢ (univ : Finset (Fin d))
  have hT : T.card = C.Om.card * d := by rw [card_product, card_univ, Fintype.card_fin]
  -- erased targets from an `ev`-set
  have hsrc : ∀ S : Finset (Lab d), (∀ a ∈ S, ev a) →
      ((S ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card ≤ T.card := by
    intro S hS
    refine card_le_card_of_injOn (fun p => ((tgt p).2, p.2)) ?_ ?_
    · intro p hp
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true, Act, not_not] at hp
      simp only [mem_coe, T, mem_product, mem_univ, and_true]; exact hp.2
    · intro p hp q hq h
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true] at hp hq
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      refine Prod.ext ?_ h2
      apply side_inj hN.hev (by simp [hS _ hp.1, hS _ hq.1])
      have := congrArg (flip p.2) h1
      simp only [tgt, flipL_some] at this
      rw [flip_flip, h2, flip_flip] at this; exact this
  have h1 := hsrc A (fun a ha => (hN.hA a ha).2)
  have h2 := hsrc (X.filter fun x => ¬ C.Cov x) (fun x hx => (hN.hX x (mem_filter.mp hx).1).2)
  -- orphan targets: the erased mate is on the `ev` side
  have h3 : Lorph C A B ≤ T.card := by
    refine card_le_card_of_injOn (fun p => ((C.mate (tgt p)).2, p.2)) ?_ ?_
    · intro p hp
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true, Act, not_not] at hp
      simp only [mem_coe, T, mem_product, mem_univ, and_true]; exact hp.2.2.2.2
    · intro p hp q hq h
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true] at hp hq
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hep : ev (C.mate (tgt p)) := by
        have a := (hN.hev _ _ (tgt_adj p)).mp (hN.hA _ hp.1).2
        have b := hN.hev _ _ (C.hMle (C.mate_adj hp.2.2.2.1))
        exact not_not.mp (fun h => a (b.mpr h))
      have heq : ev (C.mate (tgt q)) := by
        have a := (hN.hev _ _ (tgt_adj q)).mp (hN.hA _ hq.1).2
        have b := hN.hev _ _ (C.hMle (C.mate_adj hq.2.2.2.1))
        exact not_not.mp (fun h => a (b.mpr h))
      have hm := side_inj hN.hev (iff_of_true hep heq) h1
      have ht : tgt p = tgt q := by
        rw [← C.mate_mate hp.2.2.2.1, ← C.mate_mate hq.2.2.2.1, hm]
      refine Prod.ext ?_ h2
      have := congrArg (flipL (some p.2)) ht
      simp only [tgt] at this
      rw [flipL_flipL, h2, flipL_flipL] at this; exact this
  -- missing images: `a^s` is an erased label on the other side
  have h4 : Limg C A B ≤ T.card := by
    refine card_le_card_of_injOn (fun p => ((flipL (C.mdir (tgt p)) p.1).2, p.2)) ?_ ?_
    · intro p hp
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true, Act, not_not] at hp
      simp only [mem_coe, T, mem_product, mem_univ, and_true]; exact hp.2.2.2.2.2
    · intro p hp q hq h
      simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true] at hp hq
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hp' := (hN.hev _ _ (⟨C.mdir (tgt p), rfl⟩ : (labG d).Adj p.1 (flipL (C.mdir (tgt p)) p.1))).mp
        (hN.hA _ hp.1).2
      have hq' := (hN.hev _ _ (⟨C.mdir (tgt q), rfl⟩ : (labG d).Adj q.1 (flipL (C.mdir (tgt q)) q.1))).mp
        (hN.hA _ hq.1).2
      have hm := side_inj hN.hev (iff_of_false hp' hq') h1
      -- recover the incidence through the image
      have hb1 : back (img2 C p) = C.mate (tgt p) := back_img2 hp.2.2.2.1
      have hb2 : back (img2 C q) = C.mate (tgt q) := back_img2 hq.2.2.2.1
      have himg : img2 C p = img2 C q := by
        simp only [img2, Prod.mk.injEq]; exact ⟨hm, h2⟩
      exact img2_inj hp.2.2.2.1 hq.2.2.2.1 himg
  unfold Lsrc
  have : 4 * d * C.Om.card = T.card + T.card + T.card + T.card := by rw [hT]; ring
  omega

open Classical in
/-- Tags of active orphans. -/
noncomputable def PO (C : ErasedChart d) : Finset (Cube d) :=
  (univ.filter fun v : Lab d => C.Act v ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).image Prod.snd

lemma card_filter_prod (S : Finset (Lab d)) (P : Lab d × Fin d → Prop) [DecidablePred P] :
    ((S ×ˢ (univ : Finset (Fin d))).filter P).card = ∑ a ∈ S, (univ.filter fun i => P (a, i)).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl; intro a _; rw [card_eq_sum_ones, sum_filter]

open Classical in
/-- **The local erasure charge.** -/
theorem lstar_le_local (hN : C.NormCut ev X Y A B) {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d) :
    ((Lsrc C X A + Lorph C A B + Limg C A B : ℕ) : ℝ) ≤
      θ * d * (A.card + (X.filter fun x => ¬ C.Cov x).card + B.card) := by
  -- sources in `A`: erased targets and orphan targets
  have hA : (((A ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card + Lorph C A B : ℝ) ≤
      θ * d * A.card := by
    unfold Lorph
    rw [card_filter_prod, card_filter_prod]
    push_cast
    rw [← sum_add_distrib, mul_comm (θ * d), ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro a ha
    refine le_trans ?_ (hθ a (hN.hA a ha).1)
    rw [← Nat.cast_add]
    norm_cast
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro i hi
      simp only [mem_union, mem_filter, mem_univ, true_and, tgt, flipL_some, Act, not_not] at hi ⊢
      rcases hi with h | ⟨-, h1, h2, h3⟩
      · exact Or.inl h
      · right
        simp only [PO, mem_image, mem_filter, mem_univ, true_and]
        exact ⟨(a.1, flip i a.2), ⟨h1, h2, fun h => h h3⟩, rfl⟩
    · rw [Finset.disjoint_left]; intro i h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact h1 h2.2.1
  -- sources in `X_H`
  have hX : ((((X.filter fun x => ¬ C.Cov x) ×ˢ (univ : Finset (Fin d))).filter
      fun p => ¬ C.Act (tgt p)).card : ℝ) ≤ θ * d * (X.filter fun x => ¬ C.Cov x).card := by
    rw [card_filter_prod]; push_cast
    rw [mul_comm (θ * d), ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro x hx
    refine le_trans ?_ (hθ x (hN.hX x (mem_filter.mp hx).1).1)
    norm_cast
    apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and, tgt, flipL_some, Act, not_not] at hi ⊢
    exact mem_union_left _ hi
  -- missing images, charged at the targets in `B`
  have hI : (Limg C A B : ℝ) ≤ θ * d * B.card := by
    have hinj : Limg C A B ≤ ((B ×ˢ (univ : Finset (Fin d))).filter fun q =>
        C.Cov q.1 ∧ C.Act (C.mate q.1) ∧ flip q.2 (C.mate q.1).2 ∈ C.Om).card := by
      refine card_le_card_of_injOn img1 ?_ (fun p _ q _ h => img1_inj h)
      intro p hp
      simp only [Limg, coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true] at hp
      obtain ⟨hpA, hg, ha, hc, hm, hs⟩ := hp
      simp only [mem_coe, mem_filter, mem_product, mem_univ, and_true, img1]
      refine ⟨hN.close _ hpA hg _ (tgt_adj p) ha, hc, hm, ?_⟩
      have e : flipL (some p.2) (C.mate (tgt p)) = flipL (C.mdir (tgt p)) p.1 := by
        rw [C.mate_eq_flip hc, flipL_comm]; simp only [tgt, flipL_some]; congr 1; rw [flip_flip]
      have := congrArg Prod.snd e
      simp only [flipL_some] at this
      rw [this]; simpa [Act] using hs
    refine (Nat.cast_le.mpr hinj).trans ?_
    rw [card_filter_prod]; push_cast
    rw [mul_comm (θ * d), ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro y _
    by_cases hy : C.Cov y ∧ C.Act (C.mate y)
    · refine le_trans ?_ (hθ _ hy.2)
      norm_cast
      apply card_le_card
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      exact mem_union_left _ hi.2.2
    · have : (univ.filter fun i : Fin d => C.Cov y ∧ C.Act (C.mate y) ∧ flip i (C.mate y).2 ∈ C.Om) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i _ h; exact hy ⟨h.1, h.2.1⟩
      rw [this, card_empty, Nat.cast_zero]; positivity
  unfold Lsrc
  push_cast
  nlinarith

end ErasedChart

end X1362
