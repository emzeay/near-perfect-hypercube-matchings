import X1362.SuppressKeep

/-!
# One connection pack in the box

`guarded-pure-deletions.md` l. 151–175. At a Gray interface `x y` whose
blocks lie in different components of the block quotient, choose the four
columns of `connect_columns` and the four aligned outer rungs `J`. These
avoid the current faults of both rows, the guard ends `Gend` and their
mates, and the ends of a protected spanning forest. Suppressing `J` keeps
every old component connected and joins the two components. Each of the
two rows gains a balanced four-label group, and pairs at guard ends are
unchanged.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

section General

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
lemma card_support_le (G : SimpleGraph V) :
    (univ.filter fun p => ∃ q, G.Adj p q).card ≤ 2 * G.edgeSet.ncard := by
  classical
  have h1 : (univ.filter fun p => ∃ q, G.Adj p q).card ≤
      ∑ p ∈ univ.filter (fun p => ∃ q, G.Adj p q), G.degree p := by
    rw [card_eq_sum_ones]; apply sum_le_sum; intro p hp
    exact (G.degree_pos_iff_exists_adj p).mpr (mem_filter.mp hp).2
  have h2 : ∑ p ∈ univ.filter (fun p => ∃ q, G.Adj p q), G.degree p ≤ ∑ p, G.degree p :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_degrees_eq_twice_card_edges] at h2
  have : G.edgeFinset.card = G.edgeSet.ncard := by rw [← Set.ncard_coe_finset, coe_edgeFinset]
  omega

open Classical in
lemma card_mates_le {P : SimpleGraph V} (hP : IsMatchingGraph P) (S : Finset V) :
    (univ.filter fun p => ∃ g ∈ S, P.Adj g p).card ≤ S.card := by
  classical
  have hsub : (univ.filter fun p => ∃ g ∈ S, P.Adj g p) ⊆ S.biUnion fun g => univ.filter (P.Adj g) := by
    intro p hp
    obtain ⟨g, hg, h⟩ := (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ g ∈ S, (univ.filter (P.Adj g)).card ≤ ∑ _g ∈ S, 1 := by
        apply sum_le_sum; intro g _
        apply card_le_one.mpr
        intro a ha b hb
        exact hP _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
    _ = S.card := by simp

end General

lemma biUnion_liveSet {ι : Type*} [Fintype ι] [DecidableEq ι] (blk : ι → Finset (Cube d))
    (hcov : ∀ x, ∃ i, x ∈ blk i) (D : Cube d → Finset (Cube m)) :
    (univ : Finset ι).biUnion (fun i => liveSet D (blk i)) = liveSet D univ := by
  ext p
  rw [mem_biUnion, mem_liveSet]
  constructor
  · rintro ⟨i, -, h⟩; rw [mem_liveSet] at h; exact ⟨mem_univ _, h.2⟩
  · rintro ⟨-, h⟩; obtain ⟨i, hi⟩ := hcov p.1; exact ⟨i, mem_univ _, mem_liveSet.mpr ⟨hi, h⟩⟩

/-- Add a group of columns to the rows `x` and `y`. -/
def addGroup (D : Cube d → Finset (Cube m)) (x y : Cube d) (grp : Finset (Cube m)) (z : Cube d) :
    Finset (Cube m) := by
  classical exact if z = x ∨ z = y then D z ∪ grp else D z

lemma addGroup_of {D : Cube d → Finset (Cube m)} {x y z : Cube d} {grp : Finset (Cube m)}
    (h : z = x ∨ z = y) : addGroup D x y grp z = D z ∪ grp := by
  classical unfold addGroup; rw [if_pos h]

lemma addGroup_of_not {D : Cube d → Finset (Cube m)} {x y z : Cube d} {grp : Finset (Cube m)}
    (h : ¬ (z = x ∨ z = y)) : addGroup D x y grp z = D z := by
  classical unfold addGroup; rw [if_neg h]

open Classical in
/-- **One connection pack** (l. 151–175). -/
theorem connect_pack {ι : Type*} [Fintype ι] [DecidableEq ι] (hm : 16 ≤ m)
    (blk : ι → Finset (Cube d)) (hdisj : ∀ i j, i ≠ j → Disjoint (blk i) (blk j))
    (blkOf : Cube d → ι) (hblkOf : ∀ x, x ∈ blk (blkOf x))
    (D : Cube d → Finset (Cube m)) (P : SimpleGraph (Cube d × Cube m))
    (hP : IsPairingOn (liveSet D univ) P) {x y : Cube d} (hxy : (grayG d).Adj x y)
    (hab : ¬ (crossGraph P (fun i => liveSet D (blk i)) univ).Reachable
      ⟨blkOf x, mem_univ _⟩ ⟨blkOf y, mem_univ _⟩)
    (Gend : Finset (Cube d × Cube m))
    (hroom : 2 * ((D x).card + (D y).card + 2 * Gend.card + 4 * Fintype.card ι) + 8 < 2 ^ (m - 3)) :
    ∃ grp : Finset (Cube m), ∃ J : SimpleGraph (Cube d × Cube m),
      grp.card = 4 ∧ (grp.filter fun w => IsEven w).card = 2 ∧
      (∀ i e, (grp.filter fun w => inPhase i e w).card = 2) ∧
      Disjoint grp (D x) ∧ Disjoint grp (D y) ∧
      (∀ w ∈ grp, (x, w) ∉ Gend ∧ (y, w) ∉ Gend) ∧
      SuppData (boxHost d m) (liveSet D univ) P J ∧
      unmatchedBy J (liveSet D univ) = liveSet (addGroup D x y grp) univ ∧
      (∀ c c', (crossGraph P (fun i => liveSet D (blk i)) univ).Reachable c c' →
        (crossGraph (suppressed (liveSet D univ) P J)
          (fun i => liveSet (addGroup D x y grp) (blk i)) univ).Reachable c c') ∧
      (crossGraph (suppressed (liveSet D univ) P J)
          (fun i => liveSet (addGroup D x y grp) (blk i)) univ).Reachable
        ⟨blkOf x, mem_univ _⟩ ⟨blkOf y, mem_univ _⟩ ∧
      (∀ g ∈ Gend, g ∈ liveSet D univ → ∀ v,
        (suppressed (liveSet D univ) P J).Adj g v ↔ P.Adj g v) := by
  classical
  have hne : x ≠ y := hxy.ne
  set cell : ι → Finset (Cube d × Cube m) := fun i => liveSet D (blk i) with hcell
  set W := liveSet D univ with hWdef
  have hW : (univ : Finset ι).biUnion cell = W := biUnion_liveSet blk (fun z => ⟨_, hblkOf z⟩) D
  have hPm := hP.isMatchingGraph
  -- the protected forest
  obtain ⟨Rep, hRepP, hRep, hRepc⟩ := protected_forest P cell univ
  set RE := univ.filter fun p => ∃ q, Rep.Adj p q
  set Mt := univ.filter fun p => ∃ g ∈ Gend, P.Adj g p
  set Del : Finset (Cube m) := D x ∪ D y ∪ (Gend ∪ Mt ∪ RE).image Prod.snd
  have hRE : RE.card ≤ 4 * Fintype.card ι := by
    have : RE.card ≤ 2 * Rep.edgeSet.ncard := by convert card_support_le Rep
    rw [card_univ] at hRepc; omega
  have hMt : Mt.card ≤ Gend.card := by convert card_mates_le hPm Gend
  have hDel : Del.card ≤ (D x).card + (D y).card + 2 * Gend.card + 4 * Fintype.card ι := by
    have h1 : Del.card ≤ _ := card_union_le (D x ∪ D y) ((Gend ∪ Mt ∪ RE).image Prod.snd)
    have h2 := card_union_le (D x) (D y)
    have h3 := card_image_le (s := Gend ∪ Mt ∪ RE) (f := Prod.snd)
    have h4 := card_union_le (Gend ∪ Mt) RE
    have h5 := card_union_le Gend Mt
    omega
  set Px := P.comap (rowEmb x)
  set Py := P.comap (rowEmb y)
  have hPx : IsMatchingGraph Px := fun a b c h1 h2 => (rowEmb x).injective (hPm _ _ _ h1 h2)
  have hPy : IsMatchingGraph Py := fun a b c h1 h2 => (rowEmb y).injective (hPm _ _ _ h1 h2)
  obtain ⟨j, w₁, w₂, hj₁, hj₂, he₁, he₂, hDelG, hpair⟩ :=
    connect_columns hm hPx hPy Del (by omega)
  set grp := rootGroup w₁ (flip j w₁) w₂ (flip j w₂) with hgrp
  have hph : outEven j w₁ ↔ ¬ outEven j w₂ := by
    rw [outEven_of_false hj₁, outEven_of_false hj₂]; tauto
  have hd : w₁ ≠ w₂ := by rintro rfl; exact he₂ he₁
  obtain ⟨hg4, hgev, hgph⟩ := balanced_group hj₁ hj₂ hph hd
  have hw₁ : w₁ ∈ grp := by simp [hgrp, rootGroup]
  -- the four outer rungs
  let J : SimpleGraph (Cube d × Cube m) :=
    { Adj := fun p q => p.2 = q.2 ∧ p.2 ∈ grp ∧ ((p.1 = x ∧ q.1 = y) ∨ (p.1 = y ∧ q.1 = x))
      symm := ⟨fun p q ⟨h1, h2, h3⟩ => ⟨h1.symm, h1 ▸ h2,
        h3.symm.imp (fun h => ⟨h.2, h.1⟩) (fun h => ⟨h.2, h.1⟩)⟩⟩
      loopless := ⟨fun p ⟨_, _, h⟩ => by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (h1.symm.trans h2)
        · exact hne (h2.symm.trans h1)⟩ }
  have hJm : ∀ p, (∃ z, J.Adj p z) ↔ (p.1 = x ∨ p.1 = y) ∧ p.2 ∈ grp := by
    intro p
    constructor
    · rintro ⟨z, -, h2, h3⟩; exact ⟨h3.imp And.left And.left, h2⟩
    · rintro ⟨hx | hy, hg⟩
      · exact ⟨(y, p.2), rfl, hg, Or.inl ⟨hx, rfl⟩⟩
      · exact ⟨(x, p.2), rfl, hg, Or.inr ⟨hy, rfl⟩⟩
  -- columns of the group avoid `Del`
  have hgD : ∀ w ∈ grp, w ∉ D x ∧ w ∉ D y ∧ (x, w) ∉ Gend ∪ Mt ∪ RE ∧ (y, w) ∉ Gend ∪ Mt ∪ RE := by
    intro w hw
    have h := hDelG w hw
    simp only [Del, mem_union, not_or] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, h2, fun h => h3 (mem_image.mpr ⟨_, h, rfl⟩), fun h => h3 (mem_image.mpr ⟨_, h, rfl⟩)⟩
  -- the blocks of `x` and `y`
  set a : (univ : Finset ι) := ⟨blkOf x, mem_univ _⟩
  set b : (univ : Finset ι) := ⟨blkOf y, mem_univ _⟩
  have hab' : a ≠ b := by intro h; apply hab; rw [h]
  have hmemcell : ∀ p ∈ W, p ∈ cell (blkOf p.1) := by
    intro p hp
    rw [mem_liveSet] at hp
    exact mem_liveSet.mpr ⟨hblkOf p.1, hp.2⟩
  have hcross : ∀ p q, P.Adj p q → p.1 = x → q.1 = y → False := by
    intro p q h hp hq
    have hpc := hmemcell p (hP.supp _ _ h)
    have hqc := hmemcell q (hP.mem_right h)
    rw [hp] at hpc; rw [hq] at hqc
    exact hab (Adj.reachable ⟨hab', p, hpc, q, hqc, h⟩)
  have hrowx : ∀ p q, P.Adj p q → p.1 = x → q.1 = x → p.2 ∈ grp → q.2 ∈ grp → False := by
    intro p q h hp hq hpg hqg
    have : Px.Adj p.2 q.2 := by
      obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
      simp only at hp hq; rw [hp, hq] at h; exact h
    exact (hpair _ hpg _ hqg).1 this
  have hrowy : ∀ p q, P.Adj p q → p.1 = y → q.1 = y → p.2 ∈ grp → q.2 ∈ grp → False := by
    intro p q h hp hq hpg hqg
    have : Py.Adj p.2 q.2 := by
      obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
      simp only at hp hq; rw [hp, hq] at h; exact h
    exact (hpair _ hpg _ hqg).2 this
  have hno : ∀ p q, P.Adj p q → (∃ z, J.Adj p z) → (∃ z, J.Adj q z) → False := by
    intro p q h hpJ hqJ
    obtain ⟨hp1 | hp1, hp2⟩ := (hJm p).mp hpJ <;> obtain ⟨hq1 | hq1, hq2⟩ := (hJm q).mp hqJ
    · exact hrowx p q h hp1 hq1 hp2 hq2
    · exact hcross p q h hp1 hq1
    · exact hcross q p h.symm hq1 hp1
    · exact hrowy p q h hp1 hq1 hp2 hq2
  have hS : SuppData (boxHost d m) W P J := by
    refine ⟨hP, ?_, ?_, ?_, ?_, ends_of_no_pair hP hno⟩
    · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨h1, -, h3⟩
      simp only at h1 h3; subst h1
      rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact boxProd_adj.mpr (Or.inl ⟨grayG_le d hxy, rfl⟩)
      · exact boxProd_adj.mpr (Or.inl ⟨grayG_le d hxy.symm, rfl⟩)
    · rintro p q q' ⟨h1, -, h3⟩ ⟨h1', -, h3'⟩
      apply Prod.ext
      · rcases h3 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h3' with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
        · exact hy.trans hy'.symm
        · exact absurd (hx.symm.trans hx') hne
        · exact absurd (hx'.symm.trans hx) hne
        · exact hy.trans hy'.symm
      · exact h1.symm.trans h1'
    · rintro p q ⟨-, h2, h3⟩
      obtain ⟨hDx, hDy, -, -⟩ := hgD _ h2
      rw [hWdef, mem_liveSet]
      refine ⟨mem_univ _, ?_⟩
      rcases h3 with ⟨hx, -⟩ | ⟨hy, -⟩
      · rw [hx]; exact hDx
      · rw [hy]; exact hDy
    · rw [disjoint_iff_inf_le]
      rintro p q ⟨hpq, -, -, h3⟩
      rcases h3 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hcross p q hpq hx hy
      · exact hcross q p hpq.symm hy hx
  -- the new live set
  have hunm : unmatchedBy J W = liveSet (addGroup D x y grp) univ := by
    ext p
    have hWp : p ∈ W ↔ p.2 ∉ D p.1 := by rw [hWdef, mem_liveSet]; simp
    rw [mem_unmatchedBy, hJm, hWp, mem_liveSet]
    by_cases h : p.1 = x ∨ p.1 = y
    · rw [addGroup_of h, mem_union]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨mem_univ _, fun h3 => h3.elim h1 (fun h4 => h2 ⟨h, h4⟩)⟩
      · rintro ⟨-, h1⟩; exact ⟨fun h3 => h1 (Or.inl h3), fun h3 => h1 (Or.inr h3.2)⟩
    · rw [addGroup_of_not h]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨mem_univ _, h1⟩
      · rintro ⟨-, h1⟩; exact ⟨h1, fun h3 => h h3.1⟩
  have hshr : ∀ i, shrunk cell J W i = liveSet (addGroup D x y grp) (blk i) := by
    intro i
    unfold shrunk
    rw [hunm]
    ext p
    rw [mem_inter, mem_liveSet, mem_liveSet, mem_liveSet]
    by_cases h : p.1 = x ∨ p.1 = y
    · rw [addGroup_of h, mem_union]
      constructor
      · rintro ⟨⟨h1, -⟩, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun h3 => h2 (Or.inl h3)⟩, mem_univ _, h2⟩
    · rw [addGroup_of_not h]
      constructor
      · rintro ⟨⟨h1, -⟩, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, mem_univ _, h2⟩
  -- the connection step
  have hdisjc : ∀ i i', i ≠ i' → Disjoint (cell i) (cell i') := by
    intro i i' hii
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [hcell, mem_liveSet] at h1 h2
    exact Finset.disjoint_left.mp (hdisj i i' hii) h1.1 h2.1
  have hS' : SuppData (boxHost d m) ((univ : Finset ι).biUnion cell) P J := by rw [hW]; exact hS
  have hu : (x, w₁) ∈ cell a.1 := by
    show (x, w₁) ∈ liveSet D (blk (blkOf x))
    exact mem_liveSet.mpr ⟨hblkOf x, (hgD _ hw₁).1⟩
  have hv : (y, w₁) ∈ cell b.1 := by
    show (y, w₁) ∈ liveSet D (blk (blkOf y))
    exact mem_liveSet.mpr ⟨hblkOf y, (hgD _ hw₁).2.1⟩
  have huv : J.Adj (x, w₁) (y, w₁) := ⟨rfl, hw₁, Or.inl ⟨rfl, rfl⟩⟩
  have hmates : ∀ p, (∃ z, J.Adj p z) → ∀ q, P.Adj p q → ¬ ∃ z, J.Adj q z :=
    fun p hp q hq hq' => hno p q hq hp hq'
  have hRepJ : ∀ p q, Rep.Adj p q → ¬ ∃ z, J.Adj p z := by
    intro p q h hpJ
    obtain ⟨hp1, hp2⟩ := (hJm p).mp hpJ
    have hpRE : p ∈ RE := mem_filter.mpr ⟨mem_univ _, q, h⟩
    obtain ⟨-, -, hx, hy⟩ := hgD _ hp2
    rcases hp1 with h1 | h1
    · apply hx; rw [← h1]; exact mem_union_right _ hpRE
    · apply hy; rw [← h1]; exact mem_union_right _ hpRE
  obtain ⟨hkeep, hjoin⟩ := connect_step hS' hdisjc hab huv hu hv
    (hmates _ ⟨_, huv⟩) (hmates _ ⟨_, huv.symm⟩) Rep hRepP hRepJ hRep
  have hcellEq : shrunk cell J ((univ : Finset ι).biUnion cell) =
      fun i => liveSet (addGroup D x y grp) (blk i) := by
    funext i; rw [hW]; exact hshr i
  rw [hcellEq, hW] at hkeep hjoin
  refine ⟨grp, J, hg4, hgev, hgph, ?_, ?_, ?_, hS, hunm, hkeep, hjoin, ?_⟩
  · rw [Finset.disjoint_left]; intro w hw; exact (hgD w hw).1
  · rw [Finset.disjoint_left]; intro w hw; exact (hgD w hw).2.1
  · intro w hw
    obtain ⟨-, -, hx, hy⟩ := hgD w hw
    exact ⟨fun h => hx (mem_union_left _ (mem_union_left _ h)),
      fun h => hy (mem_union_left _ (mem_union_left _ h))⟩
  · intro g hg hgW v
    have hgJ : ¬ ∃ z, J.Adj g z := by
      intro hgJ
      obtain ⟨hp1, hp2⟩ := (hJm g).mp hgJ
      obtain ⟨-, -, hx, hy⟩ := hgD _ hp2
      rcases hp1 with h1 | h1
      · apply hx; rw [← h1]; exact mem_union_left _ (mem_union_left _ hg)
      · apply hy; rw [← h1]; exact mem_union_left _ (mem_union_left _ hg)
    have hmt : ∀ u', P.Adj g u' → ¬ ∃ z, J.Adj u' z := by
      intro u' hgu hu'J
      obtain ⟨hp1, hp2⟩ := (hJm u').mp hu'J
      have hMt' : u' ∈ Mt := mem_filter.mpr ⟨mem_univ _, g, hg, hgu⟩
      obtain ⟨-, -, hx, hy⟩ := hgD _ hp2
      rcases hp1 with h1 | h1
      · apply hx; rw [← h1]; exact mem_union_left _ (mem_union_right _ hMt')
      · apply hy; rw [← h1]; exact mem_union_left _ (mem_union_right _ hMt')
    exact suppressed_adj_iff hS (mem_unmatchedBy.mpr ⟨hgW, hgJ⟩) hmt

end X1362
