import X1362.FinishReal6

/-!
# Win's bounded-degree spanning tree theorem (published)

S. Win, *On a connection between the existence of k-trees and the toughness
of a graph*, Graphs and Combinatorics 5 (1989) 201–205
(`directed-finish.md` l. 168–185, `X1362-proof.md` l. 3903–3906). In the
toughness form: a connected graph with `ω(G - S) ≤ (k-2)|S|` for every
vertex set `S` whose removal leaves at least two components has a spanning
tree of maximum degree at most `k`, for `k ≥ 3`. It is entered as a named
hypothesis, not an axiom.
-/

namespace X1362

open SimpleGraph

/-- **Win's theorem** (published, toughness form). -/
def WinTree : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ), 3 ≤ k →
    G.Connected →
    (∀ S : Finset V, 2 ≤ Nat.card (G.induce {v | v ∉ S}).ConnectedComponent →
      Nat.card (G.induce {v | v ∉ S}).ConnectedComponent ≤ (k - 2) * S.card) →
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ v, (T.neighborSet v).ncard ≤ k

end X1362
