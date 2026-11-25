import X1362.ForestExpand
import X1362.Suppression

/-!
# Suppression on a path forest

If `Fp` is a path forest with ends `W` and end pairing `P`, and `J` is a host
matching on `W` satisfying the suppression hypotheses (`SuppData`), then
`Fp ⊔ J` is a path forest with ends `unmatchedBy J W` and end pairing
`suppressed W P J`. Every change of the clock opening (`clock-opening.md`)
is of this form.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
lemma neighborSet_sup' (G H : SimpleGraph V) (v : V) :
    (G ⊔ H).neighborSet v = G.neighborSet v ∪ H.neighborSet v := by
  ext w; simp [SimpleGraph.mem_neighborSet]

lemma PathData.reach_lift {Fp P J : SimpleGraph V} {W : Finset V} (hD : PathData Fp P W) {u v : V}
    (h : (P ⊔ J).Reachable u v) : (Fp ⊔ J).Reachable u v := by
  obtain ⟨q⟩ := h
  induction q with
  | nil => rfl
  | cons h _ ih =>
    refine Reachable.trans ?_ ih
    rcases h with h | h
    · exact (hD.reach _ _ h).mono le_sup_left
    · exact Adj.reachable (Or.inr h)

/-- **Suppression on a path forest.** -/
theorem PathData.suppress {host Fp P J : SimpleGraph V} {W : Finset V}
    (hD : PathData Fp P W) (hS : SuppData host W P J) :
    PathData (Fp ⊔ J) (suppressed W P J) (unmatchedBy J W) := by
  classical
  have hJW := hS.jW
  refine ⟨?_, ?_, hS.suppressed_isPairing, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨hvW, hvJ⟩ := mem_unmatchedBy.mp hv
    have hJe : J.neighborSet v = ∅ := by
      ext y; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun h => hvJ ⟨y, h⟩
    rw [neighborSet_sup', hJe, Set.union_empty, hD.deg_end v hvW]
  · intro v hv
    by_cases hvW : v ∈ W
    · have hvJ : ∃ y, J.Adj v y := by
        by_contra h; exact hv (mem_unmatchedBy.mpr ⟨hvW, h⟩)
      obtain ⟨y, hy⟩ := hvJ
      have hJe : J.neighborSet v = {y} := by
        ext z; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        exact ⟨fun h => hS.jmatch _ _ _ h hy, fun h => h ▸ hy⟩
      have hyW : y ∈ W := hJW _ _ hy.symm
      have hdisj : y ∉ Fp.neighborSet v := by
        intro hF
        have hP := hD.short v hvW y hyW hF
        exact (disjoint_iff_inf_le.mp hS.disj) (show (P ⊓ J).Adj v y from ⟨hP, hy⟩)
      rw [neighborSet_sup', hJe, Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hdisj),
        hD.deg_end v hvW, Set.ncard_singleton]
    · have hJe : J.neighborSet v = ∅ := by
        ext y; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        exact fun h => hvW (hJW _ _ h)
      rw [neighborSet_sup', hJe, Set.union_empty, hD.deg_int v hvW]
  · intro u v h
    exact hD.reach_lift h.2.2.2
  · intro u hu v hv hadj
    obtain ⟨huW, huJ⟩ := mem_unmatchedBy.mp hu
    obtain ⟨hvW, -⟩ := mem_unmatchedBy.mp hv
    rcases hadj with h | h
    · have hP := hD.short u huW v hvW h
      exact ⟨hu, hv, hP.ne, Adj.reachable (Or.inl hP)⟩
    · exact absurd ⟨v, h⟩ huJ
  · intro v
    obtain ⟨u, hu, hvu⟩ := hD.to_end v
    obtain ⟨u', hu', huu'⟩ := hS.ends u hu
    exact ⟨u', hu', (hvu.mono le_sup_left).trans (hD.reach_lift huu')⟩

end X1362
