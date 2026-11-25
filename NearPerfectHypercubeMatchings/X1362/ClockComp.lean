import X1362.ClockPhase

/-!
# At most two free ends in a component

In `P ∪ S` (a pairing `P` and a disjoint matching `S` on `W`) every vertex
has degree one or two. A connected component with `n` vertices has at least
`n - 1` edges, so it contains at most two vertices of degree one, that is,
at most two vertices unmatched by `S`.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma degree_sup_unmatched {W : Finset V} {P S : SimpleGraph V} (hP : IsPairingOn W P)
    [DecidableRel (P ⊔ S).Adj] {v : V} (hv : v ∈ W) (hS : ¬ ∃ y, S.Adj v y) :
    (P ⊔ S).degree v = 1 := by
  obtain ⟨m, hm⟩ := hP.exists hv
  rw [← card_neighborFinset_eq_degree, card_eq_one]
  refine ⟨m, ?_⟩
  ext w
  simp only [mem_neighborFinset, sup_adj, mem_singleton]
  constructor
  · rintro (h1 | h1)
    · exact hP.eq h1 hm
    · exact absurd ⟨w, h1⟩ hS
  · rintro rfl; exact Or.inl hm

open Classical in
/-- **At most two `S`-unmatched vertices in a component.** -/
theorem card_unmatched_comp_le {W : Finset V} {P S : SimpleGraph V} (hP : IsPairingOn W P)
    (hS : IsMatchingGraph S) (hSW : ∀ x y, S.Adj x y → x ∈ W) (hd : Disjoint P S) {v : V}
    (hv : v ∈ W) :
    (univ.filter fun u => (P ⊔ S).Reachable v u ∧ ¬ ∃ y, S.Adj u y).card ≤ 2 := by
  set G := P ⊔ S
  set c := G.connectedComponentMk v
  set s : Set V := c.supp
  have hmem : ∀ u, u ∈ s ↔ G.Reachable v u := by
    intro u
    simp only [s]
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  set H := G.induce s
  have hconn : H.Connected := c.connected_toSimpleGraph
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  have hsum := sum_degrees_eq_twice_card_edges H
  set Z := univ.filter fun u => G.Reachable v u
  have hZW : ∀ u ∈ Z, u ∈ W := fun u hu => reach_mem_of_pairing hP hSW hv (mem_filter.mp hu).2
  have hdeg : ∀ x : s, H.degree x = G.degree x := by
    intro x
    apply degree_induce_of_neighborSet_subset
    intro y hy
    rw [hmem] at *
    exact ((hmem x).mp x.2).trans (Adj.reachable hy)
  have hZs : ∀ u, u ∈ Z ↔ u ∈ s := fun u => by simp [Z, hmem]
  have hsumZ : ∑ x : s, G.degree x = ∑ u ∈ Z, G.degree u := by
    rw [sum_subtype Z hZs (fun u => G.degree u)]
  have hcardZ : Nat.card s = Z.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe Z]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun u => (hZs u).symm)
  have hE : Nat.card H.edgeSet = H.edgeFinset.card := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  set Zm := Z.filter fun u => ∃ y, S.Adj u y
  set Zu := Z.filter fun u => ¬ ∃ y, S.Adj u y
  have hsplit : Zm.card + Zu.card = Z.card := card_filter_add_card_filter_not _
  have hdsum : ∑ u ∈ Z, G.degree u = 2 * Zm.card + Zu.card := by
    rw [← sum_filter_add_sum_filter_not Z (fun u => ∃ y, S.Adj u y)]
    rw [sum_congr rfl (fun u hu => degree_sup_matched hP hS hd (hZW u (mem_filter.mp hu).1)
      (mem_filter.mp hu).2), sum_congr rfl (fun u hu => degree_sup_unmatched hP
      (hZW u (mem_filter.mp hu).1) (mem_filter.mp hu).2)]
    simp [Zm, Zu, mul_comm]
  have h1 : ∑ x : s, H.degree x = ∑ x : s, G.degree x := sum_congr rfl fun x _ => hdeg x
  have hgoal : (univ.filter fun u => G.Reachable v u ∧ ¬ ∃ y, S.Adj u y) = Zu := by
    ext u; simp [Zu, Z]
  rw [hgoal]
  omega

end X1362
