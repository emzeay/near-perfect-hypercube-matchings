import X1362.SurvC1
import X1362.Coords

/-!
# Survivor assembly, stage R4: the receiver candidates

`X1362-proof.md` l. 2834–2852. For an old hole `h` with a pool `P h` of covered
neighbours, the candidates are the pool labels unmatched by `J` and outside
the reserve (`candS`). They satisfy the hypotheses of the rearming
(**`cand_props`**): adjacency and exposure; at least `L0 - (n - |Ob|) - sF`
candidates if the pool has `L0` unmatched labels; every candidate is a
candidate of at most `(n - |Ob|) + 2 kt` retargeted holes (by
`card_affected_le` and the tag test); and with the neighbourhood test sets,
each candidate set meets at most `(n+1)^2` test sets.
-/

namespace X1362

open Finset

variable {n : ℕ}

open Classical in
/-- The receiver candidates of a hole. -/
noncomputable def candS (Ob : Finset (Fin n)) (J : SimpleGraph (Cube n)) (F : Finset (Cube Ob.card))
    (P : Cube n → Finset (Cube n)) (h : Cube n) : Finset (Cube n) :=
  (P h).filter fun c => (¬ ∃ u, J.Adj c u) ∧ (splitO Ob c).1 ∉ F

open Classical in
/-- The neighbourhood test set of a label. -/
noncomputable def nbrS (y : Cube n) : Finset (Cube n) := univ.filter fun c => (cubeGraph n).Adj y c

lemma card_nbrS (y : Cube n) : (nbrS y).card ≤ n := by
  classical
  unfold nbrS
  have : (univ.filter fun c => (cubeGraph n).Adj y c) ⊆ (univ : Finset (Fin n)).image fun i => flip i y := by
    intro c hc
    obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp (Finset.mem_filter.mp hc).2
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  exact (card_le_card this).trans (card_image_le.trans (by simp))

open Classical in
/-- Reserve neighbours of a label. -/
lemma card_nbr_res_le (Ob : Finset (Fin n)) (F : Finset (Cube Ob.card)) {sF : ℕ}
    (hsF : ∀ x, (flagD F x).card ≤ sF) (h : Cube n) :
    ((nbrS h).filter fun c => (splitO Ob c).1 ∈ F).card ≤ (n - Ob.card) + sF := by
  have hsub : ((nbrS h).filter fun c => (splitO Ob c).1 ∈ F) ⊆
      ((univ.filter fun i : Fin n => i ∉ Ob).image fun i => flip i h) ∪
        ((flagD F (splitO Ob h).1).image fun i' => flip (outO Ob i') h) := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp (Finset.mem_filter.mp hc1).2
    by_cases hi : i ∈ Ob
    · obtain ⟨i', rfl⟩ := outO_surj Ob hi
      refine mem_union_right _ (mem_image.mpr ⟨i', ?_, rfl⟩)
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← bdiff_flip_out]; exact hc2
    · exact mem_union_left _ (mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩)
  have hnb : (univ.filter fun i : Fin n => i ∉ Ob).card = n - Ob.card := by
    rw [filter_not, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    congr 1; congr 1; ext i; simp
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (n - Ob.card) + sF := by
        apply Nat.add_le_add
        · exact card_image_le.trans hnb.le
        · exact card_image_le.trans (hsF _)

open Classical in
/-- **The receiver candidates.** -/
theorem cand_props (Ob : Finset (Fin n)) {J : SimpleGraph (Cube n)} (hJ : IsMatchingGraph J)
    (hJc : J ≤ cubeGraph n) (holes : Finset (Cube n)) (F : Finset (Cube Ob.card)) {sF kt : ℕ}
    (hsF : ∀ x, (flagD F x).card ≤ sF) (htag : ∀ v, ((tagA Ob J v).filter fun z => z ∈ F).card < kt)
    (P : Cube n → Finset (Cube n)) (hP : ∀ h ∈ holes, ∀ c ∈ P h, (cubeGraph n).Adj h c ∧ c ∉ holes)
    {L0 : ℕ} (hL0 : ∀ h ∈ holes, L0 ≤ ((P h).filter fun c => ¬ ∃ u, J.Adj c u).card) :
    let Rs := univ.filter fun u : Cube n => (splitO Ob u).1 ∈ F
    (∀ h ∈ holes, ∀ c ∈ candS Ob J F P h,
      (cubeGraph n).Adj h c ∧ c ∉ holes ∧ (∀ u, ¬ J.Adj c u) ∧ c ∉ Rs) ∧
    (∀ h ∈ holes, L0 - ((n - Ob.card) + sF) ≤ (candS Ob J F P h).card) ∧
    (∀ c, ((SFR.retarg J holes Rs).filter fun h => c ∈ candS Ob J F P h).card ≤ (n - Ob.card) + 2 * kt) ∧
    (∀ h ∈ holes, (univ.filter fun y => ∃ c ∈ candS Ob J F P h, c ∈ nbrS y).card ≤ (n + 1) * (n + 1)) := by
  intro Rs
  refine ⟨fun h hh c hc => ?_, fun h hh => ?_, fun c => ?_, fun h hh => ?_⟩
  · obtain ⟨hcP, hcu, hcF⟩ := Finset.mem_filter.mp hc
    exact ⟨(hP h hh c hcP).1, (hP h hh c hcP).2, fun u hu => hcu ⟨u, hu⟩,
      fun h' => hcF (Finset.mem_filter.mp h').2⟩
  · -- the unmatched pool labels outside the reserve
    have hsub : ((P h).filter fun c => ¬ ∃ u, J.Adj c u) ⊆
        candS Ob J F P h ∪ ((nbrS h).filter fun c => (splitO Ob c).1 ∈ F) := by
      intro c hc
      obtain ⟨hcP, hcu⟩ := Finset.mem_filter.mp hc
      by_cases hF : (splitO Ob c).1 ∈ F
      · exact mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_univ _, (hP h hh c hcP).1⟩, hF⟩)
      · exact mem_union_left _ (Finset.mem_filter.mpr ⟨hcP, hcu, hF⟩)
    have h1 := (hL0 h hh).trans ((card_le_card hsub).trans (card_union_le _ _))
    have h2 := card_nbr_res_le Ob F hsF h
    omega
  · -- multiplicity: a candidate is adjacent to its retargeted holes
    by_cases hcF : (splitO Ob c).1 ∈ F
    · -- no candidate lies in the reserve
      have : (SFR.retarg J holes Rs).filter (fun h => c ∈ candS Ob J F P h) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro h _ hc
        exact (Finset.mem_filter.mp hc).2.2 hcF
      rw [this]; simp
    have key := card_affected_le Ob hJc F c hcF
    have hmap : ((SFR.retarg J holes Rs).filter fun h => c ∈ candS Ob J F P h).card ≤
        (univ.filter fun i : Fin n => (splitO Ob (flip i c)).1 ∈ F ∨
          ∃ w, J.Adj (flip i c) w ∧ (splitO Ob w).1 ∈ F).card := by
      refine le_trans (card_le_card (t := (univ.filter fun i : Fin n => (splitO Ob (flip i c)).1 ∈ F ∨
          ∃ w, J.Adj (flip i c) w ∧ (splitO Ob w).1 ∈ F).image fun i => flip i c) ?_) card_image_le
      intro h hh
      obtain ⟨hhr, hc⟩ := Finset.mem_filter.mp hh
      obtain ⟨hhol, hR⟩ := SFR.mem_retarg.mp hhr
      have hadj := (hP h hhol c (Finset.mem_filter.mp hc).1).1
      obtain ⟨i, hi⟩ := cubeGraph_adj_iff_flip.mp hadj.symm
      refine mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, hi.symm⟩
      rcases hR with hR | ⟨u, hu, huv⟩
      · left; rw [← hi]; exact (Finset.mem_filter.mp hR).2
      · right; exact ⟨u, by rw [← hi]; exact huv, (Finset.mem_filter.mp hu).2⟩
    have := htag c
    omega
  · -- test sets meeting a candidate set: labels within distance two of `h`
    have hsub : (univ.filter fun y => ∃ c ∈ candS Ob J F P h, c ∈ nbrS y) ⊆
        (univ : Finset (Fin n × Option (Fin n))).image fun ik => match ik.2 with
          | none => flip ik.1 h
          | some k => flip k (flip ik.1 h) := by
      intro y hy
      obtain ⟨c, hc, hcy⟩ := (Finset.mem_filter.mp hy).2
      have hhc := (hP h hh c (Finset.mem_filter.mp hc).1).1
      obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp hhc
      obtain ⟨k, hk⟩ := cubeGraph_adj_iff_flip.mp (Finset.mem_filter.mp hcy).2.symm
      exact mem_image.mpr ⟨(i, some k), mem_univ _, by simp [hk]⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    simp [Fintype.card_option]

end X1362
