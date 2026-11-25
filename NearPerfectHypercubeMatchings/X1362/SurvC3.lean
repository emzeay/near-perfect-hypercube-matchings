import X1362.SurvC2

/-!
# Survivor assembly, stage F2: few exposure changes near a label

`X1362-proof.md` l. 3129–3134 ("At each source and target the exposure
changes due to rearming, switches, and deleting reserve targets affect at
most `O((ξ+μ)d)` transverse neighbours"). A neighbour of a nonreserve label
`x` changes its matchedness only if it is touched by the rearming (at most
`(n - |Ob|) + 2 kt`, `card_affected_le`), is a new receiver (fewer than
`Γrec` by the receiver load test), or is a switched arm (at most `Γarm`)
(**`card_changed_le`**).
-/

namespace X1362

open Finset

variable {n : ℕ}

open Classical in
/-- **Few changes near a label.** -/
theorem card_changed_le (Ob : Finset (Fin n)) {J J'' : SimpleGraph (Cube n)} (hJc : J ≤ cubeGraph n)
    (F : Finset (Cube Ob.card)) {kt : ℕ}
    (htag : ∀ v, ((tagA Ob J v).filter fun z => z ∈ F).card < kt)
    (Rt : Finset (Cube n)) (r : Cube n → Cube n) (Ar : Finset (Cube n))
    (hchg : ∀ v, ((∃ y, J''.Adj v y) ↔ (∃ y, J.Adj v y)) ∨
      v ∈ chg J (univ.filter fun u : Cube n => (splitO Ob u).1 ∈ F) ∨ (∃ h ∈ Rt, r h = v) ∨ v ∈ Ar)
    {Γrec Γarm : ℕ} (x : Cube n) (hx : (splitO Ob x).1 ∉ F)
    (hrec : (Rt.filter fun h => r h ∈ nbrS x).card ≤ Γrec)
    (harm : (univ.filter fun i : Fin n => flip i x ∈ Ar).card ≤ Γarm) :
    (univ.filter fun i : Fin n => ¬ ((∃ y, J''.Adj (flip i x) y) ↔ (∃ y, J.Adj (flip i x) y))).card ≤
      (n - Ob.card) + 2 * kt + Γrec + Γarm := by
  set Rs := univ.filter fun u : Cube n => (splitO Ob u).1 ∈ F
  set B1 := univ.filter fun i : Fin n => (splitO Ob (flip i x)).1 ∈ F ∨
    ∃ w, J.Adj (flip i x) w ∧ (splitO Ob w).1 ∈ F
  set B2 := univ.filter fun i : Fin n => ∃ h ∈ Rt, r h = flip i x
  set B3 := univ.filter fun i : Fin n => flip i x ∈ Ar
  have hsub : (univ.filter fun i : Fin n => ¬ ((∃ y, J''.Adj (flip i x) y) ↔ (∃ y, J.Adj (flip i x) y))) ⊆
      B1 ∪ B2 ∪ B3 := by
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    rcases hchg (flip i x) with h | h | h | h
    · exact absurd h hn
    · apply mem_union_left; apply mem_union_left
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_chg.mp h with ⟨hR, -⟩ | ⟨u, hu, huv⟩
      · exact Or.inl (Finset.mem_filter.mp hR).2
      · exact Or.inr ⟨u, huv, (Finset.mem_filter.mp hu).2⟩
    · exact mem_union_left _ (mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
  have h1 : B1.card ≤ (n - Ob.card) + 2 * ((tagA Ob J x).filter fun z => z ∈ F).card :=
    card_affected_le Ob hJc F x hx
  have h1' := htag x
  have h3 : B3.card ≤ Γarm := harm
  have h2 : B2.card ≤ Γrec := by
    refine le_trans ?_ hrec
    -- `i ↦ flip i x` is injective, and each such neighbour is a receiver `r h` with `h ∈ Rt`
    have : B2.card ≤ ((Rt.filter fun h => r h ∈ nbrS x).image r).card := by
      apply card_le_card_of_injOn (fun i => flip i x)
      · intro i hi
        obtain ⟨h, hh, he⟩ := (Finset.mem_filter.mp hi).2
        refine mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hh, ?_⟩, he⟩
        rw [he]; exact Finset.mem_filter.mpr ⟨mem_univ _, cubeGraph_adj_iff_flip.mpr ⟨i, rfl⟩⟩
      · intro a _ b _ h; exact flip_inj_index h
    exact this.trans card_image_le
  calc _ ≤ (B1 ∪ B2 ∪ B3).card := card_le_card hsub
    _ ≤ B1.card + B2.card + B3.card := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ _ := by omega

end X1362
