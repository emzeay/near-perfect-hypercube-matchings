import X1362.SurvE2

/-!
# The sizes of the tag sets

The tag set `tagA Ob J v` has at most `2(n+1)` addresses (`card_tagA_le`), and
an address belongs to the tag sets of at most `2^{n-|Ob|} (n+1)^2` labels
(`card_tagA_mult_le`): it is the address of a label within distance two.
-/

namespace X1362

open Finset

variable {n : ℕ}

open Classical in
/-- Labels within distance two. -/
lemma mem_ball2 (v u : Cube n) (h : u = v ∨ (cubeGraph n).Adj v u ∨ ∃ w, (cubeGraph n).Adj v w ∧ (cubeGraph n).Adj w u) :
    v ∈ (univ : Finset (Option (Fin n) × Option (Fin n))).image (fun ik => match ik with
      | (none, none) => u
      | (some i, none) => flip i u
      | (none, some k) => flip k u
      | (some i, some k) => flip i (flip k u)) := by
  rcases h with rfl | h | ⟨w, hw, hwu⟩
  · exact mem_image.mpr ⟨(none, none), mem_univ _, rfl⟩
  · obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h
    exact mem_image.mpr ⟨(some i, none), mem_univ _, by simp [flip_flip]⟩
  · obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp hw
    obtain ⟨k, rfl⟩ := cubeGraph_adj_iff_flip.mp hwu
    exact mem_image.mpr ⟨(some i, some k), mem_univ _, by simp [flip_flip]⟩

open Classical in
/-- **The size of a tag set.** -/
lemma card_tagA_le (Ob : Finset (Fin n)) {J : SimpleGraph (Cube n)} (hJ : IsMatchingGraph J) (v : Cube n) :
    (tagA Ob J v).card ≤ 2 * (n + 1) := by
  unfold tagA
  refine card_image_le.trans ((card_union_le _ _).trans ?_)
  have hN : (insert v (univ.filter fun u => (cubeGraph n).Adj v u)).card ≤ n + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    have : (univ.filter fun u => (cubeGraph n).Adj v u) ⊆ (univ : Finset (Fin n)).image fun i => flip i v := by
      intro u hu
      obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp (Finset.mem_filter.mp hu).2
      exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
    exact (card_le_card this).trans (card_image_le.trans (by simp))
  have hM : (univ.filter fun u => ∃ w, (w = v ∨ (cubeGraph n).Adj v w) ∧ J.Adj w u).card ≤ n + 1 := by
    haveI : Nonempty (Cube n) := ⟨fun _ => false⟩
    choose! mt hmt using fun w (h : ∃ u, J.Adj w u) => h
    refine le_trans (card_le_card (t := (insert v (univ.filter fun u => (cubeGraph n).Adj v u)).image mt) ?_)
      (card_image_le.trans hN)
    intro u hu
    obtain ⟨w, hw, hwu⟩ := (Finset.mem_filter.mp hu).2
    refine mem_image.mpr ⟨w, ?_, hJ _ _ _ (hmt w ⟨u, hwu⟩) hwu⟩
    rcases hw with rfl | hw
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem_univ _, hw⟩)
  omega

open Classical in
/-- **The multiplicity of an address in the tag sets.** -/
lemma card_tagA_mult_le (Ob : Finset (Fin n)) {J : SimpleGraph (Cube n)} (hJc : J ≤ cubeGraph n)
    (z : Cube Ob.card) :
    (univ.filter fun v => z ∈ tagA Ob J v).card ≤ 2 ^ (n - Ob.card) * ((n + 1) * (n + 1)) := by
  set Az := univ.filter fun u : Cube n => (splitO Ob u).1 = z
  set ball : Cube n → Finset (Cube n) := fun u =>
    (univ : Finset (Option (Fin n) × Option (Fin n))).image (fun ik => match ik with
      | (none, none) => u
      | (some i, none) => flip i u
      | (none, some k) => flip k u
      | (some i, some k) => flip i (flip k u))
  have hsub : (univ.filter fun v => z ∈ tagA Ob J v) ⊆ Az.biUnion ball := by
    intro v hv
    have hz := (Finset.mem_filter.mp hv).2
    unfold tagA at hz
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
    refine mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨mem_univ _, rfl⟩, ?_⟩
    apply mem_ball2
    rcases mem_union.mp hu with hu | hu
    · rcases mem_insert.mp hu with rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (Finset.mem_filter.mp hu).2)
    · obtain ⟨w, hw, hwu⟩ := (Finset.mem_filter.mp hu).2
      rcases hw with rfl | hw
      · exact Or.inr (Or.inl (hJc hwu))
      · exact Or.inr (Or.inr ⟨w, hw, hJc hwu⟩)
  have hAz : Az.card = 2 ^ (n - Ob.card) := by
    rw [show 2 ^ (n - Ob.card) = (univ : Finset (Cube (n - Ob.card))).card by
      rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]]
    apply card_bij (fun u _ => (splitO Ob u).2)
    · intro u _; exact mem_univ _
    · intro a ha b hb h
      apply (splitO Ob).injective
      exact Prod.ext (((Finset.mem_filter.mp ha).2).trans ((Finset.mem_filter.mp hb).2).symm) h
    · intro w _
      exact ⟨(splitO Ob).symm (z, w), Finset.mem_filter.mpr ⟨mem_univ _, by simp⟩, by simp⟩
  have hball : ∀ u, (ball u).card ≤ (n + 1) * (n + 1) := fun u =>
    card_image_le.trans (by simp [Fintype.card_option])
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ u ∈ Az, (ball u).card := card_biUnion_le
    _ ≤ ∑ _u ∈ Az, (n + 1) * (n + 1) := sum_le_sum fun u _ => hball u
    _ = _ := by rw [sum_const, hAz, smul_eq_mul]

end X1362
