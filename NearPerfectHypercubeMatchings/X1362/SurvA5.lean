import X1362.SurvA4

/-!
# Survivor assembly, part 5: counting the reserve hits

`X1362-proof.md` l. 3110–3114. The labels whose matchedness the rearming can
change are the matched reserve labels and the mates of reserve labels
(`chg`), at most twice the number of matched reserve labels
(**`card_chg_le`**); the retargeted holes are at most that many as well
(**`card_retarg_le`**).
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The changed labels of the rearming.** -/
theorem card_chg_le {J : SimpleGraph V} (hJ : IsMatchingGraph J) (Rs : Finset V) :
    (chg J Rs).card ≤ 2 * (Rs.filter fun v => ∃ u, J.Adj v u).card := by
  set Rm := Rs.filter fun v => ∃ u, J.Adj v u
  choose! mt hmt using fun v (h : ∃ u, J.Adj v u) => h
  have hsub : chg J Rs ⊆ Rm ∪ Rm.image mt := by
    intro v hv
    rcases mem_chg.mp hv with ⟨hR, hm⟩ | ⟨u, hu, huv⟩
    · exact mem_union_left _ (Finset.mem_filter.mpr ⟨hR, hm⟩)
    · apply mem_union_right
      have hm : ∃ w, J.Adj u w := ⟨v, huv.symm⟩
      refine mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hm⟩, ?_⟩
      exact hJ _ _ _ (hmt u hm) huv.symm
  calc (chg J Rs).card ≤ (Rm ∪ Rm.image mt).card := card_le_card hsub
    _ ≤ Rm.card + (Rm.image mt).card := card_union_le _ _
    _ ≤ Rm.card + Rm.card := Nat.add_le_add_left card_image_le _
    _ = 2 * Rm.card := by ring

open Classical in
/-- **The retargeted holes.** -/
theorem card_retarg_le {J : SimpleGraph V} (hJ : IsMatchingGraph J) (holes Rs : Finset V)
    (hsat : ∀ h ∈ holes, ∃ u, J.Adj h u) :
    (SFR.retarg J holes Rs).card ≤ 2 * (Rs.filter fun v => ∃ u, J.Adj v u).card := by
  refine le_trans (card_le_card ?_) (card_chg_le hJ Rs)
  intro h hh
  obtain ⟨hhol, hR | ⟨u, hu, huv⟩⟩ := SFR.mem_retarg.mp hh
  · exact mem_chg.mpr (Or.inl ⟨hR, hsat h hhol⟩)
  · exact mem_chg.mpr (Or.inr ⟨u, hu, huv⟩)

end X1362
