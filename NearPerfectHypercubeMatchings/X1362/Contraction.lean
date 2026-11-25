import Mathlib

/-!
# Graph-generic contraction of a spanning alternating cycle

This file proves the graph-generic part of the duplicate-and-contract step
of `main-proof.md`, lines 16–26 ("Contract each pair of copies to one
original hole …").

Setting: a finite host vertex type `W`, a projection `π : W → V` to the
original vertex type, a pairing `P` on `W` (a perfect matching of the
complete graph on `W`) and a companion `F` (a perfect matching of the host,
disjoint from `P`, with `P ⊔ F` connected, i.e. one spanning cycle).
Two distinct host vertices with the same projection are *twins*; twins must
be `P`-pairs, and no companion edge may join two vertices that both have a
twin (this is where independence of the holes is used).

The contraction `contractGraph π (P ⊔ F)` identifies twins.  We show it is
a spanning 2-regular connected subgraph of `G`, extract a Mathlib
Hamiltonian cycle, and show the cycle's edge set is exactly the contraction,
so it contains every projected non-twin `P` pair.
-/

namespace X1362

open SimpleGraph

variable {V W : Type*}

/-- A *pairing* on a vertex set is a perfect matching of its complete graph
(`signed-cell-preliminaries.md`, "Guarded gluing of punctured cells").
Every simple graph on `W` is a subgraph of the complete graph, so a pairing
is a simple graph in which every vertex has exactly one neighbour. -/
def IsPairing (P : SimpleGraph W) : Prop := ∀ x, ∃! y, P.Adj x y

/-- A *companion* to a pairing `P` in a host graph: a perfect matching `F` of
the host, disjoint from `P`, such that `P ∪ F` is one spanning cycle.  Since
`P` and `F` are disjoint perfect matchings, `P ⊔ F` is 2-regular, so "one
spanning cycle" is expressed as connectedness of `P ⊔ F`
(see `IsCompanion.isCycles` and `IsCompanion.exists_hamiltonian`). -/
structure IsCompanion (host P F : SimpleGraph W) : Prop where
  le_host : F ≤ host
  perfect : IsPairing F
  disjoint : Disjoint P F
  connected : (P ⊔ F).Connected

/-- A host is *pairing-Hamiltonian* if every pairing on it has a companion. -/
def PairingHamiltonian (host : SimpleGraph W) : Prop :=
  ∀ P : SimpleGraph W, IsPairing P → ∃ F, IsCompanion host P F

lemma IsPairing.unique {P : SimpleGraph W} (hP : IsPairing P) {x y z : W}
    (hy : P.Adj x y) (hz : P.Adj x z) : y = z :=
  (hP x).unique hy hz

lemma not_adj_both_of_disjoint {P F : SimpleGraph W} (h : Disjoint P F) {x y : W}
    (hP : P.Adj x y) (hF : F.Adj x y) : False := by
  have := (disjoint_iff_inf_le.mp h) (show (P ⊓ F).Adj x y from ⟨hP, hF⟩)
  exact this

/-- The graph on `V` obtained from `K` by identifying vertices with equal
projection and discarding the resulting loops. -/
def contractGraph (π : W → V) (K : SimpleGraph W) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ∃ x y, π x = a ∧ π y = b ∧ K.Adj x y
  symm := ⟨fun _ _ ⟨hab, x, y, hx, hy, hxy⟩ => ⟨hab.symm, y, x, hy, hx, hxy.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma contractGraph_reachable (π : W → V) (K : SimpleGraph W) {x y : W}
    (h : K.Reachable x y) : (contractGraph π K).Reachable (π x) (π y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | @cons x z y hxz _ ih =>
    refine Reachable.trans ?_ ih
    by_cases hxz' : π x = π z
    · rw [hxz']
    · exact Adj.reachable ⟨hxz', x, z, rfl, rfl, hxz⟩

lemma contractGraph_connected (π : W → V) (hπ : Function.Surjective π) (K : SimpleGraph W)
    (hK : K.Connected) : (contractGraph π K).Connected := by
  have : Nonempty W := hK.nonempty
  have : Nonempty V := ⟨π (Classical.arbitrary W)⟩
  refine Connected.mk ?_
  intro a b
  obtain ⟨x, rfl⟩ := hπ a
  obtain ⟨y, rfl⟩ := hπ b
  exact contractGraph_reachable π K (hK.preconnected x y)

section Generic

variable (G : SimpleGraph V) (π : W → V) (P F : SimpleGraph W)

/-- Hypotheses of the graph-generic contraction lemma. -/
structure ContractionHyp : Prop where
  surj : Function.Surjective π
  pairing : IsPairing P
  companion_perfect : IsPairing F
  disjoint : Disjoint P F
  connected : (P ⊔ F).Connected
  /-- distinct vertices with the same projection (twins) are `P`-pairs -/
  twin_paired : ∀ x y, x ≠ y → π x = π y → P.Adj x y
  /-- companion edges are physical: they project to edges of `G` -/
  companion_phys : ∀ x y, F.Adj x y → G.Adj (π x) (π y)
  /-- non-twin pairs project to edges of `G` -/
  pair_phys : ∀ x y, P.Adj x y → π x ≠ π y → G.Adj (π x) (π y)
  /-- no companion edge joins two vertices that both have a twin -/
  separated : ∀ x y, F.Adj x y → (∃ x', x' ≠ x ∧ π x' = π x) →
    (∃ y', y' ≠ y ∧ π y' = π y) → False

variable {G π P F}

/-- Every vertex of the contraction has exactly two neighbours. -/
lemma ContractionHyp.neighbors (h : ContractionHyp G π P F) (a : V) :
    ∃ b₁ b₂, b₁ ≠ b₂ ∧ ∀ b, (contractGraph π (P ⊔ F)).Adj a b ↔ b = b₁ ∨ b = b₂ := by
  obtain ⟨x, rfl⟩ := h.surj a
  have hPu := h.pairing
  have hFu := h.companion_perfect
  obtain ⟨fx, hfx, -⟩ := hFu x
  by_cases hd : ∃ t, t ≠ x ∧ π t = π x
  · -- doubled fibre `{x, t}`
    obtain ⟨t, htx, hπt⟩ := hd
    have hxt : P.Adj x t := h.twin_paired x t htx.symm hπt.symm
    obtain ⟨ft, hft, -⟩ := hFu t
    -- the fibre is exactly `{x, t}`
    have fib : ∀ z, π z = π x → z = x ∨ z = t := by
      intro z hz
      by_cases hzx : z = x
      · exact Or.inl hzx
      · exact Or.inr (hPu.unique (h.twin_paired x z (Ne.symm hzx) hz.symm) hxt)
    refine ⟨π fx, π ft, ?_, ?_⟩
    · intro heq
      have hne : fx ≠ ft := by
        rintro rfl
        exact htx (hFu.unique hft.symm hfx.symm)
      exact h.separated x fx hfx ⟨t, htx, hπt⟩ ⟨ft, hne.symm, heq.symm⟩
    · intro b
      constructor
      · rintro ⟨hab, x', y, hx', rfl, hadj⟩
        rcases fib x' hx' with hx'x | hx't
        · subst hx'x
          rcases hadj with hP | hF
          · exact absurd (by rw [hPu.unique hP hxt, hπt]) hab
          · exact Or.inl (by rw [hFu.unique hF hfx])
        · subst hx't
          rcases hadj with hP | hF
          · exact absurd (by rw [hPu.unique hP hxt.symm]) hab
          · exact Or.inr (by rw [hFu.unique hF hft])
      · rintro (rfl | rfl)
        · exact ⟨(h.companion_phys _ _ hfx).ne, x, fx, rfl, rfl, Or.inr hfx⟩
        · refine ⟨?_, t, ft, hπt, rfl, Or.inr hft⟩
          rw [← hπt]; exact (h.companion_phys _ _ hft).ne
  · -- singleton fibre `{x}`
    push Not at hd
    have fib : ∀ z, π z = π x → z = x := fun z hz => by
      by_contra hzx; exact hd z hzx hz
    obtain ⟨px, hpx, -⟩ := hPu x
    refine ⟨π px, π fx, ?_, ?_⟩
    · intro heq
      have hne : px ≠ fx := by
        rintro rfl; exact not_adj_both_of_disjoint h.disjoint hpx hfx
      have := h.twin_paired px fx hne heq
      have : fx = x := hPu.unique this hpx.symm
      subst this
      exact hfx.ne rfl
    · intro b
      constructor
      · rintro ⟨hab, x', y, hx', rfl, hadj⟩
        obtain rfl := fib x' hx'
        rcases hadj with hP | hF
        · exact Or.inl (by rw [hPu.unique hP hpx])
        · exact Or.inr (by rw [hFu.unique hF hfx])
      · rintro (rfl | rfl)
        · refine ⟨fun he => hpx.ne (fib px he.symm).symm, x, px, rfl, rfl, Or.inl hpx⟩
        · exact ⟨(h.companion_phys _ _ hfx).ne, x, fx, rfl, rfl, Or.inr hfx⟩

lemma ContractionHyp.ncard_neighborSet (h : ContractionHyp G π P F) (a : V) :
    ((contractGraph π (P ⊔ F)).neighborSet a).ncard = 2 := by
  obtain ⟨b₁, b₂, hne, hb⟩ := h.neighbors a
  have : (contractGraph π (P ⊔ F)).neighborSet a = {b₁, b₂} := by
    ext b; simp [SimpleGraph.mem_neighborSet, hb]
  rw [this, Set.ncard_pair hne]

lemma ContractionHyp.isCycles (h : ContractionHyp G π P F) :
    (contractGraph π (P ⊔ F)).IsCycles :=
  fun a _ => h.ncard_neighborSet a

lemma ContractionHyp.le (h : ContractionHyp G π P F) : contractGraph π (P ⊔ F) ≤ G := by
  rintro a b ⟨hab, x, y, rfl, rfl, hP | hF⟩
  · exact h.pair_phys x y hP hab
  · exact h.companion_phys x y hF

/-- **Graph-generic contraction lemma.**  Under `ContractionHyp`, there is a
Hamiltonian cycle of `G` whose edges are exactly the edges of the contraction
of `P ⊔ F`; in particular it contains the projection of every non-twin pair
of `P`. -/
theorem ContractionHyp.exists_hamiltonianCycle [Finite V] [DecidableEq V] (h : ContractionHyp G π P F) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧
      (∀ b c, s(b, c) ∈ p.edges ↔ (contractGraph π (P ⊔ F)).Adj b c) ∧
      (∀ x y, P.Adj x y → π x ≠ π y → s(π x, π y) ∈ p.edges) := by
  classical
  set C := contractGraph π (P ⊔ F) with hC
  have hconn : C.Connected := contractGraph_connected π h.surj _ h.connected
  obtain ⟨a⟩ := hconn.nonempty
  have hn : (C.neighborSet a).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [h.ncard_neighborSet a]; norm_num
  obtain ⟨p, hpc, hpv⟩ := h.isCycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := C.connectedComponentMk a) rfl hn
  have hsupp : ∀ v, v ∈ p.support := by
    intro v
    rw [← Walk.mem_verts_toSubgraph, hpv, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    exact hconn.preconnected v a
  -- the cycle uses every edge of `C`
  have hadj : ∀ b c, p.toSubgraph.Adj b c ↔ C.Adj b c := by
    intro b c
    have hsub : p.toSubgraph.neighborSet b ⊆ C.neighborSet b :=
      p.toSubgraph.neighborSet_subset b
    have heq : p.toSubgraph.neighborSet b = C.neighborSet b := by
      apply Set.eq_of_subset_of_ncard_le hsub
      rw [h.ncard_neighborSet b, hpc.ncard_neighborSet_toSubgraph_eq_two (hsupp b)]
    exact Set.ext_iff.mp heq c
  have hedges : ∀ b c, s(b, c) ∈ p.edges ↔ C.Adj b c := by
    intro b c
    rw [← Walk.mem_edges_toSubgraph, Subgraph.mem_edgeSet, hadj]
  let q : G.Walk a a := p.mapLe h.le
  have hqe : q.edges = p.edges := by
    simp [q, Walk.mapLe, Walk.edges_map]
  refine ⟨a, q, ?_, ?_, ?_⟩
  · rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨hpc.mapLe h.le, fun v => ?_⟩
    simpa [q, Walk.mapLe] using hsupp v
  · intro b c; rw [hqe]; exact hedges b c
  · intro x y hxy hne
    rw [hqe, hedges]
    exact ⟨hne, x, y, rfl, rfl, Or.inl hxy⟩

end Generic

/-- Sanity check of the modelling of companions: for a companion, `P ⊔ F` is
2-regular (every vertex has exactly two neighbours). -/
lemma IsCompanion.isCycles {host P F : SimpleGraph W} (hP : IsPairing P)
    (hF : IsCompanion host P F) : (P ⊔ F).IsCycles := by
  intro x _
  obtain ⟨px, hpx, -⟩ := hP x
  obtain ⟨fx, hfx, -⟩ := hF.perfect x
  have hne : px ≠ fx := by
    rintro rfl; exact not_adj_both_of_disjoint hF.disjoint hpx hfx
  have : (P ⊔ F).neighborSet x = {px, fx} := by
    ext y
    simp only [mem_neighborSet, sup_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (hy | hy)
      · exact Or.inl (hP.unique hy hpx)
      · exact Or.inr (hF.perfect.unique hy hfx)
    · rintro (rfl | rfl)
      · exact Or.inl hpx
      · exact Or.inr hfx
  rw [this, Set.ncard_pair hne]

/-- Sanity check: a companion really yields one spanning cycle of `P ⊔ F`,
as a Mathlib Hamiltonian cycle, alternating between `P` and `F`
(in the sense of `SimpleGraph.IsAlternating`). -/
lemma IsCompanion.exists_hamiltonian [Finite W] [DecidableEq W] {host P F : SimpleGraph W} (hP : IsPairing P)
    (hF : IsCompanion host P F) :
    (∃ (x : W) (p : (P ⊔ F).Walk x x), p.IsHamiltonianCycle) ∧
      (P ⊔ F).IsAlternating P := by
  classical
  constructor
  · have hcyc := hF.isCycles hP
    obtain ⟨x⟩ := hF.connected.nonempty
    obtain ⟨px, hpx, -⟩ := hP x
    obtain ⟨p, hpc, hpv⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := (P ⊔ F).connectedComponentMk x) rfl ⟨px, Or.inl hpx⟩
    refine ⟨x, p, ?_⟩
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨hpc, fun v => ?_⟩
    rw [← Walk.mem_verts_toSubgraph, hpv, ConnectedComponent.mem_supp_iff,
      ConnectedComponent.eq]
    exact hF.connected.preconnected v x
  · intro v w w' hww' hw hw'
    constructor
    · intro hPw hPw'
      exact hww' (hP.unique hPw hPw')
    · intro hnP
      rcases hw' with hw' | hw'
      · exact absurd hw' hnP
      rcases hw with hw | hw
      · exact hw
      · exact absurd (hF.perfect.unique hw hw') hww'

end X1362
