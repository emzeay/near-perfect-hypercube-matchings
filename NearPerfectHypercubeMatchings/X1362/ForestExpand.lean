import X1362.ProbLLL
import X1362.Contraction

/-!
# Expanding a path forest

A connected spanning subgraph in which every vertex has two neighbours is a
Hamilton cycle (`exists_ham_of_twoReg`). A path forest `Fp` (degree one at
its ends `Ends`, two elsewhere) with end-pairing `P` and a companion `F` of
`P` on the ends gives such a subgraph `Fp ⊔ F` (`forest_ham`). This is the
final expansion step of the high-hole branch (`directed-finish.md`
l. 200–206).
-/

namespace X1362

open SimpleGraph

variable {V : Type*}

/-- **A connected two-regular spanning subgraph is a Hamilton cycle.** -/
theorem exists_ham_of_twoReg [Finite V] [DecidableEq V] {G C : SimpleGraph V} (hle : C ≤ G)
    (hconn : C.Connected) (h2 : ∀ v, (C.neighborSet v).ncard = 2) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ ∀ b c, s(b, c) ∈ p.edges ↔ C.Adj b c := by
  classical
  obtain ⟨a⟩ := hconn.nonempty
  have hn : (C.neighborSet a).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; rw [h2 a]; norm_num
  have hcyc : C.IsCycles := fun v _ => h2 v
  obtain ⟨p, hpc, hpv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := C.connectedComponentMk a) rfl hn
  have hsupp : ∀ v, v ∈ p.support := by
    intro v
    rw [← Walk.mem_verts_toSubgraph, hpv, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact hconn.preconnected v a
  have hadj : ∀ b c, p.toSubgraph.Adj b c ↔ C.Adj b c := by
    intro b c
    have hsub : p.toSubgraph.neighborSet b ⊆ C.neighborSet b := p.toSubgraph.neighborSet_subset b
    have heq : p.toSubgraph.neighborSet b = C.neighborSet b := by
      apply Set.eq_of_subset_of_ncard_le hsub
      rw [h2 b, hpc.ncard_neighborSet_toSubgraph_eq_two (hsupp b)]
    exact Set.ext_iff.mp heq c
  have hedges : ∀ b c, s(b, c) ∈ p.edges ↔ C.Adj b c := by
    intro b c; rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet, hadj]
  let q : G.Walk a a := p.mapLe hle
  have hqe : q.edges = p.edges := by simp [q, Walk.mapLe, Walk.edges_map]
  refine ⟨a, q, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    exact ⟨hpc.mapLe hle, fun v => by simpa [q, Walk.mapLe] using hsupp v⟩
  · intro b c; rw [hqe]; exact hedges b c

/-- Path-forest data: a forest of paths `Fp` with ends `Ends`, and `P` pairing
the two ends of each path. -/
structure PathData [Fintype V] (Fp P : SimpleGraph V) (Ends : Finset V) : Prop where
  deg_end : ∀ v ∈ Ends, (Fp.neighborSet v).ncard = 1
  deg_int : ∀ v, v ∉ Ends → (Fp.neighborSet v).ncard = 2
  pairing : IsPairingOn Ends P
  reach : ∀ u v, P.Adj u v → Fp.Reachable u v
  short : ∀ u ∈ Ends, ∀ v ∈ Ends, Fp.Adj u v → P.Adj u v
  to_end : ∀ v, ∃ u ∈ Ends, Fp.Reachable v u

/-- **Expanding a path forest with a companion.** -/
theorem forest_ham [Fintype V] [DecidableEq V] [Nonempty V] {G Fp P F : SimpleGraph V} {Ends : Finset V}
    (hD : PathData Fp P Ends) (hFp : Fp ≤ G) (hF : IsCompanionOn G Ends P F) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ ∀ b c, Fp.Adj b c → s(b, c) ∈ p.edges := by
  classical
  set C := Fp ⊔ F
  have hle : C ≤ G := sup_le hFp hF.le
  -- degrees
  have hFend : ∀ v, (∃ w, F.Adj v w) → v ∈ Ends := fun v ⟨w, h⟩ => hF.pairing.supp _ _ h
  have h2 : ∀ v, (C.neighborSet v).ncard = 2 := by
    intro v
    have hns : C.neighborSet v = Fp.neighborSet v ∪ F.neighborSet v := by
      ext w; simp [C, SimpleGraph.mem_neighborSet]
    by_cases hv : v ∈ Ends
    · obtain ⟨w, hw, hwu⟩ := hF.pairing.unique v hv
      have hFv : F.neighborSet v = {w} := by
        ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        exact ⟨fun h => hwu x h, fun h => h ▸ hw⟩
      have hdisj : w ∉ Fp.neighborSet v := by
        intro hFpw
        have hwE := hF.pairing.mem_right hw
        have hP := hD.short v hv w hwE hFpw
        exact not_adj_both_of_disjoint hF.disj hP hw
      rw [hns, hFv, Set.ncard_union_eq (Set.disjoint_singleton_right.mpr hdisj), hD.deg_end v hv,
        Set.ncard_singleton]
    · have hFv : F.neighborSet v = ∅ := by
        ext x; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        exact fun h => hv (hFend v ⟨x, h⟩)
      rw [hns, hFv, Set.union_empty, hD.deg_int v hv]
  -- connectivity
  have hPF : ∀ u v, (P ⊔ F).Reachable u v → C.Reachable u v := by
    intro u v ⟨q⟩
    induction q with
    | nil => rfl
    | cons h _ ih =>
      refine Reachable.trans ?_ ih
      rcases h with h | h
      · exact (hD.reach _ _ h).mono le_sup_left
      · exact Adj.reachable (Or.inr h)
  have hconn : C.Connected := by
    rw [connected_iff]
    refine ⟨fun v w => ?_, inferInstance⟩
    obtain ⟨u, hu, hvu⟩ := hD.to_end v
    obtain ⟨u', hu', hwu'⟩ := hD.to_end w
    exact (hvu.mono le_sup_left).trans ((hPF u u' (hF.conn u hu u' hu')).trans
      (hwu'.mono le_sup_left).symm)
  obtain ⟨a, p, hp, hpe⟩ := exists_ham_of_twoReg hle hconn h2
  exact ⟨a, p, hp, fun b c h => (hpe b c).mpr (Or.inl h)⟩

end X1362
