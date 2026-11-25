import X1362.SurvB4

/-!
# Survivor assembly, stage R3: rearming changes few neighbours

`X1362-proof.md` l. 2740–2760 and 3129–3134. A neighbour `u = flip i v` of a
label `v` is affected by the rearming only if `u` or its `J` mate lies in the
reserve. There are at most `n - |Ob|` non-background directions. A
background direction `i` needs a flagged witness address in the tag set of
`v`, different from the address of `v` (which is not flagged), and such an
address differs from that of `v` in at most two background coordinates, one
of them `i`. So the affected neighbours number at most
`n - |Ob| + 2·#(flagged tag addresses)` (**`card_affected_le`**).
-/

namespace X1362

open Finset

variable {n : ℕ}

open Classical in
/-- The background coordinates where two addresses differ. -/
noncomputable def bdiff {D : ℕ} (a z : Cube D) : Finset (Fin D) := univ.filter fun i => a i ≠ z i

lemma splitO_flip_in {Ob : Finset (Fin n)} (u : Cube n) {k : Fin n} (hk : k ∉ Ob) :
    (splitO Ob (flip k u)).1 = (splitO Ob u).1 := by
  funext i
  rw [splitO_fst, splitO_fst, flip_apply_ne]
  intro h; exact hk (h ▸ outO_mem Ob i)

open Classical in
lemma bdiff_flip_out {Ob : Finset (Fin n)} (u : Cube n) (i : Fin Ob.card) :
    (splitO Ob (flip (outO Ob i) u)).1 = flip i (splitO Ob u).1 := by
  rw [splitO_flip_out]

open Classical in
/-- Background difference of a label at distance at most two. -/
lemma card_bdiff_le {Ob : Finset (Fin n)} (v : Cube n) (k1 k2 : Fin n) :
    (bdiff (splitO Ob v).1 (splitO Ob (flip k2 (flip k1 v))).1).card ≤ 2 := by
  have hsub : bdiff (splitO Ob v).1 (splitO Ob (flip k2 (flip k1 v))).1 ⊆
      (univ.filter fun i : Fin Ob.card => outO Ob i = k1 ∨ outO Ob i = k2) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    rw [splitO_fst, splitO_fst] at h
    refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra hne; push Not at hne
    apply h; rw [flip_apply_ne hne.2, flip_apply_ne hne.1]
  refine (card_le_card hsub).trans ?_
  have : (univ.filter fun i : Fin Ob.card => outO Ob i = k1 ∨ outO Ob i = k2) ⊆
      (univ.filter fun i : Fin Ob.card => outO Ob i = k1) ∪ (univ.filter fun i : Fin Ob.card => outO Ob i = k2) := by
    intro i hi; rcases (Finset.mem_filter.mp hi).2 with h | h
    · exact mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
  refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
  have e : ∀ k : Fin n, (univ.filter fun i : Fin Ob.card => outO Ob i = k).card ≤ 1 := by
    intro k
    apply card_le_one.mpr
    intro a ha b hb
    exact outO_injective Ob (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)
  have := e k1; have := e k2; omega

open Classical in
lemma bdiff_self {D : ℕ} (a : Cube D) : bdiff a a = ∅ := by
  unfold bdiff; ext i; simp

open Classical in
/-- Every tag address is within background distance two. -/
lemma tag_bdiff_le (Ob : Finset (Fin n)) {J : SimpleGraph (Cube n)} (hJc : J ≤ cubeGraph n) (v : Cube n)
    {z : Cube Ob.card} (hz : z ∈ tagA Ob J v) : (bdiff (splitO Ob v).1 z).card ≤ 2 := by
  unfold tagA at hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  rcases mem_union.mp hu with hu | hu
  · rcases mem_insert.mp hu with rfl | hu
    · rw [bdiff_self]; simp
    · obtain ⟨k, rfl⟩ := cubeGraph_adj_iff_flip.mp (Finset.mem_filter.mp hu).2
      have := card_bdiff_le (Ob := Ob) v k k
      rw [flip_flip] at this
      -- `flip k v` itself: distance one
      have hsub : bdiff (splitO Ob v).1 (splitO Ob (flip k v)).1 ⊆
          univ.filter fun i : Fin Ob.card => outO Ob i = k := by
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        rw [splitO_fst, splitO_fst] at h
        refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hne; exact h (by rw [flip_apply_ne hne])
      refine (card_le_card hsub).trans ?_
      have : (univ.filter fun i : Fin Ob.card => outO Ob i = k).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        exact outO_injective Ob (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)
      omega
  · obtain ⟨w, hw, hwu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨k2, rfl⟩ := cubeGraph_adj_iff_flip.mp (hJc hwu)
    rcases hw with rfl | hw
    · -- the mate of `v`: distance one, write it as distance two
      have := card_bdiff_le (Ob := Ob) w k2 k2
      have hsub : bdiff (splitO Ob w).1 (splitO Ob (flip k2 w)).1 ⊆
          univ.filter fun i : Fin Ob.card => outO Ob i = k2 := by
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        rw [splitO_fst, splitO_fst] at h
        refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra hne; exact h (by rw [flip_apply_ne hne])
      refine (card_le_card hsub).trans ?_
      have : (univ.filter fun i : Fin Ob.card => outO Ob i = k2).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        exact outO_injective Ob (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm)
      omega
    · obtain ⟨k1, rfl⟩ := cubeGraph_adj_iff_flip.mp hw
      exact card_bdiff_le v k1 k2

open Classical in
/-- **Few neighbours are affected by the rearming.** -/
theorem card_affected_le (Ob : Finset (Fin n)) {J : SimpleGraph (Cube n)}
    (hJc : J ≤ cubeGraph n) (F : Finset (Cube Ob.card)) (v : Cube n) (hv : (splitO Ob v).1 ∉ F) :
    (univ.filter fun i : Fin n => (splitO Ob (flip i v)).1 ∈ F ∨
        ∃ w, J.Adj (flip i v) w ∧ (splitO Ob w).1 ∈ F).card ≤
      (n - Ob.card) + 2 * ((tagA Ob J v).filter fun z => z ∈ F).card := by
  set Bad := univ.filter fun i : Fin n => (splitO Ob (flip i v)).1 ∈ F ∨
    ∃ w, J.Adj (flip i v) w ∧ (splitO Ob w).1 ∈ F
  set Wit := (tagA Ob J v).filter fun z => z ∈ F
  set Bp := univ.filter fun i' : Fin Ob.card => outO Ob i' ∈ Bad
  have hsplit : Bad ⊆ (univ.filter fun i : Fin n => i ∉ Ob) ∪ Bp.image (outO Ob) := by
    intro i hi
    by_cases h : i ∈ Ob
    · obtain ⟨i', rfl⟩ := outO_surj Ob h
      exact mem_union_right _ (mem_image.mpr ⟨i', Finset.mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩)
    · exact mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
  have hnb : (univ.filter fun i : Fin n => i ∉ Ob).card = n - Ob.card := by
    rw [filter_not, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    congr 1
    congr 1; ext i; simp
  -- every background bad direction lies in the difference of a witness
  have hBp : Bp ⊆ Wit.biUnion fun z => bdiff (splitO Ob v).1 z := by
    intro i' hi'
    have hb := (Finset.mem_filter.mp (Finset.mem_filter.mp hi').2).2
    rcases hb with ha | ⟨w, hw, hwF⟩
    · refine mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨?_, ha⟩, ?_⟩
      · unfold tagA
        exact mem_image.mpr ⟨flip (outO Ob i') v, mem_union_left _ (mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨mem_univ _, cubeGraph_adj_iff_flip.mpr ⟨_, rfl⟩⟩)), rfl⟩
      · refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [splitO_fst, splitO_fst, flip_apply_self]; simp
    · refine mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨?_, hwF⟩, ?_⟩
      · unfold tagA
        exact mem_image.mpr ⟨w, mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, flip (outO Ob i') v,
          Or.inr (cubeGraph_adj_iff_flip.mpr ⟨_, rfl⟩), hw⟩), rfl⟩
      · refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
        obtain ⟨k, rfl⟩ := cubeGraph_adj_iff_flip.mp (hJc hw)
        rw [splitO_fst, splitO_fst]
        by_cases hk : k = outO Ob i'
        · subst hk
          rw [flip_flip] at hwF; exact absurd hwF hv
        · rw [flip_apply_ne (Ne.symm hk), flip_apply_self]; simp
  have hcardBp : Bp.card ≤ 2 * Wit.card := by
    refine (card_le_card hBp).trans (card_biUnion_le.trans ?_)
    calc ∑ z ∈ Wit, (bdiff (splitO Ob v).1 z).card ≤ ∑ _z ∈ Wit, 2 :=
          sum_le_sum fun z hz => tag_bdiff_le Ob hJc v (Finset.mem_filter.mp hz).1
      _ = 2 * Wit.card := by rw [sum_const, smul_eq_mul, mul_comm]
  calc Bad.card ≤ (univ.filter fun i : Fin n => i ∉ Ob).card + (Bp.image (outO Ob)).card :=
        (card_le_card hsplit).trans (card_union_le _ _)
    _ ≤ (n - Ob.card) + 2 * Wit.card := by
        rw [hnb]; exact Nat.add_le_add_left (card_image_le.trans hcardBp) _

end X1362
