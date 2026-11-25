import X1362.PF1
import X1362.ClockBridge

/-!
# Transport of the open path forest

(d) `PathData` is preserved under an equivalence of vertex types
(`PathData.comap`, `X1362/ClockBridge.lean`); applied to the open path forest.
-/

namespace X1362

open SimpleGraph Finset

variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]

/-- The open path forest transported along `e : α ≃ V`. -/
theorem pathData_exposedBy_comap (e : α ≃ V) {M J : SimpleGraph V}
    (hM : IsMatchingGraph M) (hJ : IsMatchingGraph J)
    (hd : Disjoint M J) (hac : (M ⊔ J).IsAcyclic)
    (hcov : ∀ v, (∃ y, M.Adj v y) ∨ (∃ y, J.Adj v y)) :
    PathData ((M ⊔ J).comap e) ((endPairing (M ⊔ J) (exposedBy M J)).comap e)
      ((exposedBy M J).map e.symm.toEmbedding) :=
  (pathData_exposedBy hM hJ hd hac hcov).comap e

end X1362
