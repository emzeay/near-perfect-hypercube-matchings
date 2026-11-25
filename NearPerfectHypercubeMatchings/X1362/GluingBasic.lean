import X1362.Contraction

/-!
# Pairings and companions on a vertex set; the path pairing of a local completion

`signed-cell-preliminaries.md` l. 138–167 ("Guarded gluing of punctured cells",
"Transferring a local completion").

The vertex type is fixed and vertex sets are `Finset`s, so that cells can be
removed one at a time without changing types.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*}

/-- A pairing on the vertex set `W`: a perfect matching of the complete graph
on `W`, viewed as a simple graph on `V` with all edges inside `W`. -/
structure IsPairingOn (W : Finset V) (P : SimpleGraph V) : Prop where
  supp : ∀ x y, P.Adj x y → x ∈ W
  unique : ∀ x ∈ W, ∃! y, P.Adj x y

/-- A companion to `P` on `W` in `host`: a perfect matching `F` of `W` using
host edges, disjoint from `P`, such that `P ∪ F` is one spanning cycle of `W`
(encoded as connectivity of `W` in `P ⊔ F`; both are 2-regular on `W`). -/
structure IsCompanionOn (host : SimpleGraph V) (W : Finset V) (P F : SimpleGraph V) : Prop where
  le : F ≤ host
  pairing : IsPairingOn W F
  disj : Disjoint P F
  conn : ∀ u ∈ W, ∀ v ∈ W, (P ⊔ F).Reachable u v

section Basic

variable {W : Finset V} {P : SimpleGraph V}

lemma IsPairingOn.mem_right (hP : IsPairingOn W P) {x y : V} (h : P.Adj x y) : y ∈ W :=
  hP.supp y x h.symm

lemma IsPairingOn.eq (hP : IsPairingOn W P) {x y z : V} (hy : P.Adj x y) (hz : P.Adj x z) :
    y = z :=
  (hP.unique x (hP.supp x y hy)).unique hy hz

lemma IsPairingOn.exists (hP : IsPairingOn W P) {x : V} (hx : x ∈ W) : ∃ y, P.Adj x y :=
  (hP.unique x hx).exists

lemma IsPairingOn.not_adj (hP : IsPairingOn W P) {x y : V} (hx : x ∉ W) : ¬ P.Adj x y :=
  fun h => hx (hP.supp x y h)

/-- On `W = univ` the notions agree with `IsPairing` / `IsCompanion`. -/
lemma isPairingOn_univ_iff [Fintype V] {P : SimpleGraph V} :
    IsPairingOn (univ : Finset V) P ↔ IsPairing P :=
  ⟨fun h x => h.unique x (mem_univ x), fun h => ⟨fun _ _ _ => mem_univ _, fun x _ => h x⟩⟩

lemma isCompanionOn_univ_iff [Fintype V] {host P F : SimpleGraph V} [Nonempty V] :
    IsCompanionOn host (univ : Finset V) P F ↔ IsCompanion host P F := by
  constructor
  · intro h
    exact ⟨h.le, isPairingOn_univ_iff.mp h.pairing, h.disj,
      Connected.mk fun u v => h.conn u (mem_univ _) v (mem_univ _)⟩
  · intro h
    exact ⟨h.le_host, isPairingOn_univ_iff.mpr h.perfect, h.disjoint,
      fun u _ v _ => h.connected.preconnected u v⟩

end Basic

/-! ## Leaves of a component of a graph of maximum degree two -/

section Leaves

variable [Fintype V] [DecidableEq V]

/-- In a connected component all of whose vertices have degree `1` or `2`, the
number of degree-one vertices is `0` or `2`. -/
lemma component_leaves (K : SimpleGraph V) [DecidableRel K.Adj] (c : K.ConnectedComponent)
    (hdeg : ∀ v ∈ c.supp, K.degree v = 1 ∨ K.degree v = 2) :
    (c.supp.toFinset.filter fun v => K.degree v = 1).card = 0 ∨
      (c.supp.toFinset.filter fun v => K.degree v = 1).card = 2 := by
  let G' : SimpleGraph c.supp := K.induce c.supp
  have hsub : ∀ v : c.supp, K.neighborSet v ⊆ c.supp := by
    intro v w hw
    rw [mem_neighborSet] at hw
    have hv := v.2
    rw [ConnectedComponent.mem_supp_iff] at hv ⊢
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm.trans hv
  have hsum : ∑ v : c.supp, G'.degree v = 2 * G'.edgeFinset.card :=
    G'.sum_degrees_eq_twice_card_edges
  have hdegs : ∀ v : c.supp, G'.degree v = K.degree v.1 := fun v => by
    exact degree_induce_of_neighborSet_subset (hsub v)
  have hsum' : ∑ v : c.supp, K.degree v.1 = 2 * G'.edgeFinset.card := by
    rw [← hsum]; exact Finset.sum_congr rfl (fun v _ => (hdegs v).symm)
  have hcard : Fintype.card c.supp ≤ G'.edgeFinset.card + 1 := by
    have hc : G'.Connected := c.connected_toSimpleGraph
    have := hc.card_vert_le_card_edgeSet_add_one
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at this
  set X := c.supp.toFinset
  have hsumX : ∑ v ∈ X, K.degree v = ∑ v : c.supp, K.degree v.1 := by
    exact Finset.sum_subtype X (p := fun v => v ∈ c.supp) (fun v => by simp [X]) _
  have hcardX : X.card = Fintype.card c.supp := by
    simp [X, Set.toFinset_card]
  have hkey : ∑ v ∈ X, K.degree v + (X.filter fun v => K.degree v = 1).card = 2 * X.card := by
    rw [card_eq_sum_ones, sum_filter, ← sum_add_distrib, card_eq_sum_ones, mul_sum]
    apply sum_congr rfl
    intro v hv
    have := hdeg v (by simpa [X] using hv)
    rcases this with h | h <;> simp [h]
  omega

end Leaves

/-! ## The path pairing of a local completion -/

section PathPairing

variable [Fintype V] [DecidableEq V]

/-- Setting of "Transferring a local completion" (l. 156–167) on one side `C`
with ports `B`: `PC` pairs the non-ports, `J` pairs the ports temporarily, and
`FC` is a companion of `PC ⊔ J` on `C`. -/
structure LocalCompletion (C B : Finset V) (PC J FC : SimpleGraph V) : Prop where
  sub : B ⊆ C
  ne : B.Nonempty
  pc : IsPairingOn (C \ B) PC
  j : IsPairingOn B J
  fc : IsPairingOn C FC
  disj : Disjoint PC FC
  conn : ∀ u ∈ C, ∀ v ∈ C, (PC ⊔ J ⊔ FC).Reachable u v

namespace LocalCompletion

variable {C B : Finset V} {PC J FC : SimpleGraph V} (h : LocalCompletion C B PC J FC)
include h

omit [Fintype V] in
lemma k_mem {u v : V} (huv : (PC ⊔ FC).Adj u v) : u ∈ C := by
  rcases huv with h1 | h1
  · exact (mem_sdiff.mp (h.pc.supp _ _ h1)).1
  · exact h.fc.supp _ _ h1

omit [Fintype V] in
lemma k_reach_mem {u v : V} (hu : u ∈ C) (huv : (PC ⊔ FC).Reachable u v) : v ∈ C := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (h.k_mem hadj.symm)

omit [Fintype V] in
/-- Every vertex of `C` is joined in `PC ⊔ FC` to a port (paths end at ports). -/
lemma reach_port {v : V} (hv : v ∈ C) : ∃ p ∈ B, (PC ⊔ FC).Reachable v p := by
  obtain ⟨p0, hp0⟩ := h.ne
  obtain ⟨w⟩ := h.conn v hv p0 (h.sub hp0)
  suffices ∀ (u w : V) (q : (PC ⊔ J ⊔ FC).Walk u w), w ∈ B → ∃ p ∈ B, (PC ⊔ FC).Reachable u p from
    this v p0 w hp0
  intro u w q hw
  induction q with
  | nil => exact ⟨_, hw, Reachable.refl _⟩
  | @cons a b c hadj q ih =>
    obtain ⟨p, hp, hr⟩ := ih hw
    rcases hadj with (h1 | h1) | h1
    · exact ⟨p, hp, (Adj.reachable (Or.inl h1)).trans hr⟩
    · exact ⟨a, h.j.supp _ _ h1, Reachable.refl _⟩
    · exact ⟨p, hp, (Adj.reachable (Or.inr h1)).trans hr⟩

/-- Neighbourhoods in `K = PC ⊔ FC`: one neighbour at a port, two at a non-port. -/
lemma degree_port [DecidableRel (PC ⊔ FC).Adj] {p : V} (hp : p ∈ B) : (PC ⊔ FC).degree p = 1 := by
  obtain ⟨f, hf⟩ := h.fc.exists (h.sub hp)
  rw [← card_neighborFinset_eq_degree, card_eq_one]
  refine ⟨f, ?_⟩
  ext w
  simp only [mem_neighborFinset, sup_adj, mem_singleton]
  constructor
  · rintro (h1 | h1)
    · exact absurd (h.pc.supp _ _ h1) (by simp [hp])
    · exact h.fc.eq h1 hf
  · rintro rfl; exact Or.inr hf

lemma degree_nonport [DecidableRel (PC ⊔ FC).Adj] {v : V} (hv : v ∈ C) (hvB : v ∉ B) :
    (PC ⊔ FC).degree v = 2 := by
  obtain ⟨f, hf⟩ := h.fc.exists hv
  obtain ⟨m, hm⟩ := h.pc.exists (mem_sdiff.mpr ⟨hv, hvB⟩)
  have hne : m ≠ f := by
    rintro rfl
    exact (disjoint_iff_inf_le.mp h.disj) (show (PC ⊓ FC).Adj v m from ⟨hm, hf⟩)
  rw [← card_neighborFinset_eq_degree, card_eq_two]
  refine ⟨m, f, hne, ?_⟩
  ext w
  simp only [mem_neighborFinset, sup_adj, mem_insert, mem_singleton]
  constructor
  · rintro (h1 | h1)
    · exact Or.inl (h.pc.eq h1 hm)
    · exact Or.inr (h.fc.eq h1 hf)
  · rintro (rfl | rfl)
    · exact Or.inl hm
    · exact Or.inr hf

/-- Each port is joined in `PC ⊔ FC` to exactly one other port. -/
lemma port_partner {p : V} (hp : p ∈ B) :
    ∃! p', p' ∈ B ∧ p' ≠ p ∧ (PC ⊔ FC).Reachable p p' := by
  classical
  set K := PC ⊔ FC
  set c := K.connectedComponentMk p
  have hsuppC : ∀ v ∈ c.supp, v ∈ C := by
    intro v hv
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hv
    exact h.k_reach_mem (h.sub hp) hv.symm
  have hdeg : ∀ v ∈ c.supp, K.degree v = 1 ∨ K.degree v = 2 := by
    intro v hv
    by_cases hvB : v ∈ B
    · exact Or.inl (h.degree_port hvB)
    · exact Or.inr (h.degree_nonport (hsuppC v hv) hvB)
  have hleaf : ∀ v, v ∈ c.supp.toFinset.filter (fun v => K.degree v = 1) ↔
      v ∈ B ∧ K.Reachable p v := by
    intro v
    simp only [mem_filter, Set.mem_toFinset, ConnectedComponent.mem_supp_iff, c,
      ConnectedComponent.eq]
    constructor
    · rintro ⟨hr, hd⟩
      refine ⟨?_, hr.symm⟩
      by_contra hvB
      have := h.degree_nonport (h.k_reach_mem (h.sub hp) hr.symm) hvB
      exact absurd (hd.symm.trans this) (by norm_num)
    · rintro ⟨hvB, hr⟩; exact ⟨hr.symm, h.degree_port hvB⟩
  have hpmem : p ∈ c.supp.toFinset.filter (fun v => K.degree v = 1) :=
    (hleaf p).mpr ⟨hp, Reachable.refl _⟩
  rcases component_leaves K c hdeg with h0 | h2
  · rw [card_eq_zero] at h0; rw [h0] at hpmem; simp at hpmem
  · obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp h2
    have hmem : ∀ v, (v ∈ B ∧ K.Reachable p v) ↔ v = a ∨ v = b := by
      intro v; rw [← hleaf, hS]; simp
    have hpab := (hmem p).mp ⟨hp, Reachable.refl _⟩
    rcases hpab with rfl | rfl
    · refine ⟨b, ⟨((hmem b).mpr (Or.inr rfl)).1, hab.symm, ((hmem b).mpr (Or.inr rfl)).2⟩, ?_⟩
      rintro y ⟨hy, hyp, hr⟩
      rcases (hmem y).mp ⟨hy, hr⟩ with rfl | rfl
      · exact absurd rfl hyp
      · rfl
    · refine ⟨a, ⟨((hmem a).mpr (Or.inl rfl)).1, hab, ((hmem a).mpr (Or.inl rfl)).2⟩, ?_⟩
      rintro y ⟨hy, hyp, hr⟩
      rcases (hmem y).mp ⟨hy, hr⟩ with rfl | rfl
      · rfl
      · exact absurd rfl hyp

/-- With at least four ports, no path joins the two ends of a temporary pair
(l. 202–205). -/
lemma not_reach_of_J (hB4 : 4 ≤ B.card) {p p' : V} (hJ : J.Adj p p') :
    ¬ (PC ⊔ FC).Reachable p p' := by
  classical
  intro hr
  have hp : p ∈ B := h.j.supp _ _ hJ
  have hp' : p' ∈ B := h.j.mem_right hJ
  -- the ports reachable from `p` are `p` and `p'` only
  have honly : ∀ q ∈ B, (PC ⊔ FC).Reachable p q → q = p ∨ q = p' := by
    intro q hq hrq
    by_contra hne
    push Not at hne
    obtain ⟨r, -, hru⟩ := h.port_partner hp
    have h1 := hru p' ⟨hp', hJ.ne.symm, hr⟩
    have h2 := hru q ⟨hq, hne.1, hrq⟩
    exact hne.2 (h2.trans h1.symm)
  -- the class of `p` is closed under `PC ⊔ J ⊔ FC`
  have hclosed : ∀ u v, (PC ⊔ FC).Reachable p u → (PC ⊔ J ⊔ FC).Adj u v →
      (PC ⊔ FC).Reachable p v := by
    intro u v hu huv
    rcases huv with (h1 | h1) | h1
    · exact hu.trans (Adj.reachable (Or.inl h1))
    · have huB : u ∈ B := h.j.supp _ _ h1
      rcases honly u huB hu with rfl | rfl
      · rw [h.j.eq h1 hJ]; exact hr
      · rw [h.j.eq h1 hJ.symm]
    · exact hu.trans (Adj.reachable (Or.inr h1))
  have hall : ∀ q ∈ B, (PC ⊔ FC).Reachable p q := by
    intro q hq
    obtain ⟨w⟩ := h.conn p (h.sub hp) q (h.sub hq)
    suffices ∀ (u w : V) (s : (PC ⊔ J ⊔ FC).Walk u w), (PC ⊔ FC).Reachable p u →
        (PC ⊔ FC).Reachable p w from this p q w (Reachable.refl _)
    intro u w s
    induction s with
    | nil => exact id
    | cons hadj _ ih => exact fun hu => ih (hclosed _ _ hu hadj)
  have hsub : B ⊆ {p, p'} := by
    intro q hq
    rcases honly q hq (hall q hq) with rfl | rfl <;> simp
  have := card_le_card hsub
  have : ({p, p'} : Finset V).card ≤ 2 := card_le_two
  omega

end LocalCompletion

end PathPairing

/-! ## Transferring a local completion (l. 156–167) -/

section Transfer

variable [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Reachability transfers along a map of edges to reachability. -/
lemma reachable_of_adj_reachable {G₁ G₂ : SimpleGraph V}
    (h : ∀ x y, G₁.Adj x y → G₂.Reachable x y) {u v : V} (huv : G₁.Reachable u v) :
    G₂.Reachable u v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- The ports of `C`: vertices of `C` paired outside `C`. -/
noncomputable def ports (P : SimpleGraph V) (C : Finset V) : Finset V := by
  classical exact C.filter fun p => ∃ u, P.Adj p u ∧ u ∉ C

/-- The pairs of `P` inside `C`. -/
def restrictPairs (P : SimpleGraph V) (C : Finset V) : SimpleGraph V where
  Adj x y := P.Adj x y ∧ x ∈ C ∧ y ∈ C
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The path pairing of the ports. -/
def pathPairing (B : Finset V) (K : SimpleGraph V) : SimpleGraph V where
  Adj p p' := p ∈ B ∧ p' ∈ B ∧ p ≠ p' ∧ K.Reachable p p'
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- The pairing induced on the other side: the pairs wholly outside `C`, and
the ends of each extended path. -/
def inducedPairing (P : SimpleGraph V) (C : Finset V) (π : SimpleGraph V) (hP : ∀ x y z, P.Adj x y → P.Adj x z → y = z) : SimpleGraph V where
  Adj u w := (P.Adj u w ∧ u ∉ C ∧ w ∉ C) ∨ (∃ p p', π.Adj p p' ∧ P.Adj p u ∧ P.Adj p' w)
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.2, h.2.1⟩)
    (fun ⟨p, p', h1, h2, h3⟩ => Or.inr ⟨p', p, h1.symm, h3, h2⟩)⟩
  loopless := ⟨fun u h => h.elim (fun h => h.1.ne rfl)
    (fun ⟨p, p', h1, h2, h3⟩ => h1.ne (hP u p p' h2.symm h3.symm))⟩

variable {W C : Finset V} {P PC J FC : SimpleGraph V}

lemma mem_ports {p : V} : p ∈ ports P C ↔ p ∈ C ∧ ∃ u, P.Adj p u ∧ u ∉ C := by
  classical simp [ports]

/-- The hypotheses of a transfer step: `C ⊆ W`, the restricted pairing and a
local completion of `restrictPairs P C ⊔ J`. -/
structure TransferData (W C : Finset V) (P J FC : SimpleGraph V) : Prop where
  sub : C ⊆ W
  pairing : IsPairingOn W P
  loc : LocalCompletion C (ports P C) (restrictPairs P C) J FC

namespace TransferData

variable (h : TransferData W C P J FC)
include h

lemma pc_pairing : IsPairingOn (C \ ports P C) (restrictPairs P C) := h.loc.pc

lemma mate_notMem {p u : V} (hp : p ∈ ports P C) (hu : P.Adj p u) : u ∉ C := by
  obtain ⟨-, u', hu', hu'C⟩ := mem_ports.mp hp
  rw [h.pairing.eq hu hu']; exact hu'C


/-- The induced pairing is a pairing on `W \ C`. -/
lemma induced_isPairing :
    IsPairingOn (W \ C) (inducedPairing P C (pathPairing (ports P C) (restrictPairs P C ⊔ FC))
      (fun _ _ _ => h.pairing.eq)) := by
  set π := pathPairing (ports P C) (restrictPairs P C ⊔ FC)
  constructor
  · rintro u w (⟨huw, huC, -⟩ | ⟨p, p', hπ, hpu, -⟩)
    · exact mem_sdiff.mpr ⟨h.pairing.supp _ _ huw, huC⟩
    · exact mem_sdiff.mpr ⟨h.pairing.mem_right hpu, h.mate_notMem hπ.1 hpu⟩
  · intro u hu
    obtain ⟨huW, huC⟩ := mem_sdiff.mp hu
    obtain ⟨m, hm⟩ := h.pairing.exists huW
    by_cases hmC : m ∈ C
    · have hmB : m ∈ ports P C := mem_ports.mpr ⟨hmC, u, hm.symm, huC⟩
      obtain ⟨m', ⟨hm'B, hm'ne, hm'r⟩, hm'u⟩ := h.loc.port_partner hmB
      obtain ⟨w, hw⟩ := h.pairing.exists (h.sub (h.loc.sub hm'B))
      refine ⟨w, Or.inr ⟨m, m', ⟨hmB, hm'B, hm'ne.symm, hm'r⟩, hm.symm, hw⟩, ?_⟩
      rintro w' (⟨huw', -, hw'C⟩ | ⟨p, p', hπ, hpu, hp'w'⟩)
      · exact absurd (h.pairing.eq hm huw' ▸ hmC) hw'C
      · have hpm : p = m := h.pairing.eq hpu.symm hm
        subst hpm
        have hp' : p' = m' := hm'u p' ⟨hπ.2.1, hπ.2.2.1.symm, hπ.2.2.2⟩
        subst hp'
        exact h.pairing.eq hp'w' hw
    · refine ⟨m, Or.inl ⟨hm, huC, hmC⟩, ?_⟩
      rintro w' (⟨huw', -, -⟩ | ⟨p, p', hπ, hpu, -⟩)
      · exact h.pairing.eq huw' hm
      · exact absurd (h.pairing.eq hpu.symm hm ▸ h.loc.sub hπ.1) hmC

/-- **Transfer.** A companion of the induced pairing on `W \ C` expands, with
the local companion `FC`, to a companion of `P` on `W`. -/
theorem expand {host F' : SimpleGraph V} (hFC : FC ≤ host)
    (hF' : IsCompanionOn host (W \ C)
      (inducedPairing P C (pathPairing (ports P C) (restrictPairs P C ⊔ FC))
        (fun _ _ _ => h.pairing.eq)) F') :
    IsCompanionOn host W P (FC ⊔ F') := by
  set π := pathPairing (ports P C) (restrictPairs P C ⊔ FC)
  set P' := inducedPairing P C π (fun _ _ _ => h.pairing.eq)
  have hL := h.loc
  refine ⟨sup_le hFC hF'.le, ?_, ?_, ?_⟩
  · constructor
    · rintro x y (hxy | hxy)
      · exact h.sub (hL.fc.supp _ _ hxy)
      · exact (mem_sdiff.mp (hF'.pairing.supp _ _ hxy)).1
    · intro x hx
      by_cases hxC : x ∈ C
      · obtain ⟨y, hy, hyu⟩ := hL.fc.unique x hxC
        refine ⟨y, Or.inl hy, ?_⟩
        rintro z (hz | hz)
        · exact hyu z hz
        · exact absurd hxC (mem_sdiff.mp (hF'.pairing.supp _ _ hz)).2
      · obtain ⟨y, hy, hyu⟩ := hF'.pairing.unique x (mem_sdiff.mpr ⟨hx, hxC⟩)
        refine ⟨y, Or.inr hy, ?_⟩
        rintro z (hz | hz)
        · exact absurd (hL.fc.supp _ _ hz) hxC
        · exact hyu z hz
  · rw [disjoint_iff_inf_le]
    rintro x y ⟨hP, hFC' | hF''⟩
    · have hx := hL.fc.supp _ _ hFC'
      have hy := hL.fc.mem_right hFC'
      exact (disjoint_iff_inf_le.mp hL.disj) (show (restrictPairs P C ⊓ FC).Adj x y from
        ⟨⟨hP, hx, hy⟩, hFC'⟩)
    · have hx := mem_sdiff.mp (hF'.pairing.supp _ _ hF'')
      have hy := mem_sdiff.mp (hF'.pairing.mem_right hF'')
      exact (disjoint_iff_inf_le.mp hF'.disj) (show (P' ⊓ F').Adj x y from
        ⟨Or.inl ⟨hP, hx.2, hy.2⟩, hF''⟩)
  · -- connectivity
    have hK : ∀ x y, (restrictPairs P C ⊔ FC).Adj x y → (P ⊔ (FC ⊔ F')).Reachable x y := by
      rintro x y (hxy | hxy)
      · exact Adj.reachable (Or.inl hxy.1)
      · exact Adj.reachable (Or.inr (Or.inl hxy))
    have hP'F : ∀ x y, (P' ⊔ F').Adj x y → (P ⊔ (FC ⊔ F')).Reachable x y := by
      rintro x y ((⟨hxy, -, -⟩ | ⟨p, p', hπ, hpx, hp'y⟩) | hxy)
      · exact Adj.reachable (Or.inl hxy)
      · exact (Adj.reachable (Or.inl hpx.symm : (P ⊔ (FC ⊔ F')).Adj x p)).trans
          ((reachable_of_adj_reachable hK hπ.2.2.2).trans (Adj.reachable (Or.inl hp'y)))
      · exact Adj.reachable (Or.inr (Or.inr hxy))
    -- every vertex of `W` reaches `W \ C`
    have hto : ∀ x ∈ W, ∃ y ∈ W \ C, (P ⊔ (FC ⊔ F')).Reachable x y := by
      intro x hx
      by_cases hxC : x ∈ C
      · obtain ⟨p, hp, hr⟩ := hL.reach_port hxC
        obtain ⟨-, u, hu, huC⟩ := mem_ports.mp hp
        refine ⟨u, mem_sdiff.mpr ⟨h.pairing.mem_right hu, huC⟩, ?_⟩
        exact (reachable_of_adj_reachable hK hr).trans (Adj.reachable (Or.inl hu))
      · exact ⟨x, mem_sdiff.mpr ⟨hx, hxC⟩, Reachable.refl _⟩
    intro u hu v hv
    obtain ⟨u', hu', hru⟩ := hto u hu
    obtain ⟨v', hv', hrv⟩ := hto v hv
    exact hru.trans ((reachable_of_adj_reachable hP'F (hF'.conn u' hu' v' hv')).trans hrv.symm)

end TransferData

end Transfer

end X1362
