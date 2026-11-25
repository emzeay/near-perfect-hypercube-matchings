import X1362.T14Slab0

/-!
# Blockers in the mixed case (Theorem 14, step 6)

`X1362-proof.md` l. 2300–2322. With slab `false` as slab zero, put
`U = E₀ \ A`, `Q = B ∩ O₁`, `P = A ∩ E₁`, `T = O₀ \ B`. Every hole on an
even tag (in `E₀ ∪ O₁`) supplies a blocker in `U ∪ Q` at its own tag; every
hole of `P` (resp. `T`) whose cap receiver has an active old mate supplies a
blocker in `Q` (resp. `U`) at the tag of that mate, which carries no hole.
The blockers are distinct (**`blockers_le`**), and caps of the other
holes are orphans, of which there are at most `2r` (**`card_orphans_le`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

/-- The cap receiver: the column neighbour. -/
def cap (v : Lab d) : Lab d := flipL none v

lemma cap_adj (v : Lab d) : (labG d).Adj v (cap v) := ⟨none, rfl⟩

lemma cap_act {v : Lab d} (h : C.Act v) : C.Act (cap v) := h

lemma cap_cov {v : Lab d} (h : C.Hole v) : C.Cov (cap v) := by
  by_contra hc
  exact C.holes_indep h ⟨cap_act h.1, hc⟩ (cap_adj v)

lemma cap_mdir {v : Lab d} (h : C.Hole v) : ∃ i, C.mdir (cap v) = some i := by
  rcases hm : C.mdir (cap v) with _ | i
  · exfalso
    have := C.mate_eq_flip (cap_cov h)
    rw [hm] at this
    have hv : C.mate (cap v) = v := by rw [this]; simp [cap]
    have hadj := (C.mate_adj (cap_cov h)).symm
    rw [hv] at hadj
    exact h.2 ⟨cap v, hadj⟩
  · exact ⟨i, rfl⟩

/-- The reflected blocker of a hole: flip the direction of its cap's old edge. -/
noncomputable def rblk (C : ErasedChart d) (v : Lab d) : Lab d := flipL (C.mdir (cap v)) v

lemma rblk_tag {v : Lab d} (h : C.Hole v) : (C.rblk v).2 = (C.mate (cap v)).2 := by
  obtain ⟨i, hi⟩ := cap_mdir h
  rw [rblk, C.mate_eq_flip (cap_cov h), hi]; simp [cap]

lemma rblk_slab {v : Lab d} (h : C.Hole v) : (C.rblk v).1 = v.1 := by
  obtain ⟨i, hi⟩ := cap_mdir h
  rw [rblk, hi]; rfl

lemma rblk_adj (v : Lab d) : (labG d).Adj v (C.rblk v) := ⟨_, rfl⟩

lemma mate_slab {v : Lab d} (h : C.Hole v) : (C.mate (cap v)).1 = (cap v).1 := by
  obtain ⟨i, hi⟩ := cap_mdir h
  rw [C.mate_eq_flip (cap_cov h), hi]; rfl

/-- The tag of a reflected blocker carries no hole. -/
lemma rblk_nohole {v w : Lab d} (h : C.Hole v) (hm : C.Act (C.mate (cap v))) (hw : C.Hole w)
    (ht : w.2 = (C.rblk v).2) : False := by
  -- the two labels at that tag are `mate (cap v)` and `rblk v`
  have hrb : C.rblk v = flipL none (C.mate (cap v)) := by
    apply Prod.ext
    · rw [rblk_slab h]; simp only [flipL_none]; rw [mate_slab h]; simp [cap]
    · rw [rblk_tag h]; rfl
  have h1 : C.Cov (C.mate (cap v)) := C.cov_mate (cap_cov h)
  have h2 : C.Cov (C.rblk v) := by
    by_contra hc
    exact C.holes_indep h ⟨by rw [hrb]; exact hm, hc⟩ (rblk_adj v)
  -- `w` is one of these two labels
  have this : w = C.mate (cap v) ∨ w = C.rblk v := by
    have ht' : w.2 = (C.mate (cap v)).2 := by rw [ht, rblk_tag h]
    by_cases hb : w.1 = (C.mate (cap v)).1
    · exact Or.inl (Prod.ext hb ht')
    · right; rw [hrb]
      refine Prod.ext ?_ ht'
      simp only [flipL_none]
      cases h1 : w.1 <;> cases h2 : (C.mate (cap v)).1 <;> simp_all
  rcases this with rfl | rfl
  · exact hw.2 h1
  · exact hw.2 h2

lemma holes_same_tag {v w : Lab d} (hv : C.Hole v) (hw : C.Hole w) (ht : v.2 = w.2) : v = w := by
  by_contra hne
  have : w = flipL none v := by
    obtain ⟨b, t⟩ := v; obtain ⟨b', t'⟩ := w
    simp only at ht; subst ht
    simp only [flipL_none, Prod.mk.injEq, and_true]
    cases b <;> cases b' <;> simp_all
  exact C.holes_indep hv hw ⟨none, this⟩

lemma cap_inj {v w : Lab d} (h : cap v = cap w) : v = w := by
  have := congrArg cap h; simpa [cap, flipL_flipL] using this

lemma lpar_cap (v : Lab d) : lpar (cap v) = lpar v + 1 := lpar_flipL _ _

lemma lpar_one_of {v : Lab d} (h : lpar v = 0) : lpar (cap v) = 1 := by rw [lpar_cap, h]; rfl

lemma lpar_zero_of {v : Lab d} (h : lpar v = 1) : lpar (cap v) = 0 := by rw [lpar_cap, h]; rfl

open Classical in
/-- **The blockers.** -/
theorem blockers_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    (univ.filter fun v : Lab d => C.Hole v ∧
        ((lpar v = 0 ∧ v.1 = false) ∨ (lpar v = 1 ∧ v.1 = true))).card +
      (A.filter fun x => x.1 = true ∧ ¬ C.Cov x ∧ C.Act (C.mate (cap x))).card +
      (univ.filter fun y : Lab d => C.Act y ∧ lpar y = 1 ∧ y.1 = false ∧ y ∉ B ∧ ¬ C.Cov y ∧
        C.Act (C.mate (cap y))).card ≤
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card +
        (B.filter fun v => v.1 = true).card := by
  set H0 := univ.filter fun v : Lab d => C.Hole v ∧ ((lpar v = 0 ∧ v.1 = false) ∨ (lpar v = 1 ∧ v.1 = true))
  set HP := A.filter fun x => x.1 = true ∧ ¬ C.Cov x ∧ C.Act (C.mate (cap x))
  set HT := univ.filter fun y : Lab d => C.Act y ∧ lpar y = 1 ∧ y.1 = false ∧ y ∉ B ∧ ¬ C.Cov y ∧
    C.Act (C.mate (cap y))
  set U := (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A
  set Q := B.filter fun v => v.1 = true
  have hPh : ∀ v ∈ HP, C.Hole v := fun v hv =>
    ⟨(hN.hA v (mem_filter.mp hv).1).1, (mem_filter.mp hv).2.2.1⟩
  have hTh : ∀ v ∈ HT, C.Hole v := fun v hv => by
    obtain ⟨-, h1, -, -, -, h2, -⟩ := mem_filter.mp hv; exact ⟨h1, h2⟩
  set φ : Lab d → Lab d := fun v => if v ∈ H0 then
    (if v.1 = false then (if v ∈ A then cap v else v) else (if v ∈ B then v else cap v)) else C.rblk v
  have hφ0 : ∀ v ∈ H0, (φ v).2 = v.2 := by
    intro v hv; simp only [φ, if_pos hv]; split_ifs <;> rfl
  have hφ1 : ∀ v, v ∉ H0 → φ v = C.rblk v := by intro v hv; simp only [φ, if_neg hv]
  -- the blockers lie in `U ∪ Q`
  have hmaps : ∀ v ∈ H0 ∪ HP ∪ HT, φ v ∈ U ∪ Q := by
    intro v hv
    rcases mem_union.mp hv with hv | hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨hh, (⟨h0, hs⟩ | ⟨h1, hs⟩)⟩ := (mem_filter.mp hv).2
      · simp only [φ, if_pos hv, hs, if_true]
        by_cases hA : v ∈ A
        · rw [if_pos hA]; apply mem_union_right; apply mem_filter.mpr
          refine ⟨hN.close _ hA (Or.inl hh.2) _ (cap_adj v) (cap_act hh.1), ?_⟩
          simp [cap, hs]
        · rw [if_neg hA]; apply mem_union_left
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hh.1, h0, hs⟩, hA⟩
      · have hs' : v.1 ≠ false := by rw [hs]; simp
        simp only [φ, if_pos hv, if_neg hs']
        by_cases hB : v ∈ B
        · rw [if_pos hB]; exact mem_union_right _ (mem_filter.mpr ⟨hB, hs⟩)
        · rw [if_neg hB]; apply mem_union_left
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, cap_act hh.1, lpar_zero_of h1, by simp [cap, hs]⟩, ?_⟩
          intro hc
          exact hN.conv v hh (by rw [h1]; decide) hB _ hc (cap_adj v).symm
    · have hnot : v ∉ H0 := by
        intro h; obtain ⟨-, (⟨h0, hs⟩ | ⟨h1, -⟩)⟩ := (mem_filter.mp h).2
        · exact absurd (mem_filter.mp hv).2.1 (by rw [hs]; simp)
        · exact absurd h1 (by rw [(hN.hA v (mem_filter.mp hv).1).2]; decide)
      rw [hφ1 v hnot]
      obtain ⟨hA, hs, -, hm⟩ := mem_filter.mp hv
      have hact : C.Act (C.rblk v) := by
        show (C.rblk v).2 ∉ C.Om; rw [rblk_tag (hPh v hv)]; exact hm
      apply mem_union_right; apply mem_filter.mpr
      exact ⟨hN.close _ hA (Or.inl (hPh v hv).2) _ (rblk_adj v) hact, by rw [rblk_slab (hPh v hv), hs]⟩
    · obtain ⟨-, ha, h1, hs, hB, hc, hm⟩ := mem_filter.mp hv
      have hnot : v ∉ H0 := by
        intro h; obtain ⟨-, (⟨h0, -⟩ | ⟨-, hs'⟩)⟩ := (mem_filter.mp h).2
        · exact absurd h1 (by rw [h0]; decide)
        · exact absurd hs' (by rw [hs]; simp)
      rw [hφ1 v hnot]
      have hact : C.Act (C.rblk v) := by
        show (C.rblk v).2 ∉ C.Om; rw [rblk_tag (hTh v hv)]; exact hm
      apply mem_union_left
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hact, ?_, by rw [rblk_slab (hTh v hv), hs]⟩, ?_⟩
      · rw [lpar_adj (rblk_adj v), h1]; rfl
      · intro hA
        exact hN.conv v ⟨ha, hc⟩ (by rw [h1]; decide) hB _ hA (rblk_adj v).symm
  -- injectivity
  have hinj : Set.InjOn φ ↑(H0 ∪ HP ∪ HT) := by
    have hH0h : ∀ v ∈ H0, C.Hole v := fun v hv => (mem_filter.mp hv).2.1
    have hrest : ∀ v ∈ H0 ∪ HP ∪ HT, v ∉ H0 → (C.Hole v ∧ C.Act (C.mate (cap v))) := by
      intro v hv hn
      rcases mem_union.mp hv with hv | hv
      rcases mem_union.mp hv with hv | hv
      · exact absurd hv hn
      · exact ⟨hPh v hv, (mem_filter.mp hv).2.2.2⟩
      · exact ⟨hTh v hv, (mem_filter.mp hv).2.2.2.2.2.2⟩
    intro v hv w hw h
    simp only [coe_union, Set.mem_union, mem_coe] at hv hw
    have hv' : v ∈ H0 ∪ HP ∪ HT := by simp only [mem_union]; tauto
    have hw' : w ∈ H0 ∪ HP ∪ HT := by simp only [mem_union]; tauto
    by_cases h0v : v ∈ H0 <;> by_cases h0w : w ∈ H0
    · have := hφ0 v h0v; have := hφ0 w h0w
      exact C.holes_same_tag (hH0h v h0v) (hH0h w h0w) (by rw [← hφ0 v h0v, h, hφ0 w h0w])
    · obtain ⟨hwh, hwm⟩ := hrest w hw' h0w
      exfalso
      exact C.rblk_nohole hwh hwm (hH0h v h0v) (by rw [← hφ0 v h0v, h, hφ1 w h0w])
    · obtain ⟨hvh, hvm⟩ := hrest v hv' h0v
      exfalso
      exact C.rblk_nohole hvh hvm (hH0h w h0w) (by rw [← hφ0 w h0w, ← h, hφ1 v h0v])
    · obtain ⟨hvh, hvm⟩ := hrest v hv' h0v
      obtain ⟨hwh, hwm⟩ := hrest w hw' h0w
      rw [hφ1 v h0v, hφ1 w h0w] at h
      have hs : v.1 = w.1 := by rw [← rblk_slab hvh, h, rblk_slab hwh]
      have ht : (C.mate (cap v)).2 = (C.mate (cap w)).2 := by rw [← rblk_tag hvh, h, rblk_tag hwh]
      have hm : C.mate (cap v) = C.mate (cap w) := by
        refine Prod.ext ?_ ht
        rw [mate_slab hvh, mate_slab hwh]; simp [cap, hs]
      have := congrArg C.mate hm
      rw [C.mate_mate (cap_cov hvh), C.mate_mate (cap_cov hwh)] at this
      exact cap_inj this
  -- disjointness of the three hole families
  have d1 : Disjoint H0 HP := by
    rw [Finset.disjoint_left]; intro v h1 h2
    obtain ⟨-, (⟨-, hs⟩ | ⟨h1', -⟩)⟩ := (mem_filter.mp h1).2
    · exact absurd (mem_filter.mp h2).2.1 (by rw [hs]; simp)
    · exact absurd h1' (by rw [(hN.hA v (mem_filter.mp h2).1).2]; decide)
  have d2 : Disjoint (H0 ∪ HP) HT := by
    rw [disjoint_union_left]; constructor
    · rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨-, -, hl, hs, -⟩ := mem_filter.mp h2
      obtain ⟨-, (⟨h0, -⟩ | ⟨-, hs'⟩)⟩ := (mem_filter.mp h1).2
      · exact absurd hl (by rw [h0]; decide)
      · exact absurd hs' (by rw [hs]; simp)
    · rw [Finset.disjoint_left]; intro v h1 h2
      obtain ⟨-, -, -, hs, -⟩ := mem_filter.mp h2
      exact absurd (mem_filter.mp h1).2.1 (by rw [hs]; simp)
  have hc := card_le_card_of_injOn φ hmaps hinj
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at hc
  exact hc.trans (card_union_le U Q)

open Classical in
/-- **At most `2r` orphans.** -/
theorem card_orphans_le :
    (univ.filter fun v : Lab d => C.Act v ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).card ≤ 2 * C.Om.card := by
  have : (univ.filter fun v : Lab d => C.Act v ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).card ≤
      ((univ : Finset Bool) ×ˢ C.Om).card := by
    refine card_le_card_of_injOn C.mate ?_ ?_
    · intro v hv
      rw [coe_filter, Set.mem_setOf_eq] at hv
      rw [mem_coe, mem_product]
      exact ⟨mem_univ _, not_not.mp hv.2.2.2⟩
    · intro v hv w hw h
      rw [coe_filter, Set.mem_setOf_eq] at hv hw
      rw [← C.mate_mate hv.2.2.1, h, C.mate_mate hw.2.2.1]
  rw [card_product, card_univ, Fintype.card_bool] at this; exact this

end ErasedChart

end X1362
