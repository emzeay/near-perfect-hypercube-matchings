import X1362.GluingPairs

/-!
# Suppression of a host matching

`signed-row-routing.md` l. 9–19.  Let `J` be a host matching disjoint from the
pairing `P` such that every component of `P ∪ J` is a path ending at vertices
unmatched by `J` (this holds when `P ∪ J` has no cycle, and in particular
when no pair of `P` has both ends matched by `J`).  Suppressing the ends of
`J` leaves the pairing of path ends; every companion of it expands, by adding
the edges of `J`, to a companion of `P`.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Vertices of `W` not matched by `J`. -/
noncomputable def unmatchedBy (J : SimpleGraph V) (W : Finset V) : Finset V := by
  classical exact W.filter fun u => ¬ ∃ y, J.Adj u y

lemma mem_unmatchedBy {J : SimpleGraph V} {W : Finset V} {u : V} :
    u ∈ unmatchedBy J W ↔ u ∈ W ∧ ¬ ∃ y, J.Adj u y := by
  classical simp [unmatchedBy]

/-- Hypotheses of suppression. -/
structure SuppData (host : SimpleGraph V) (W : Finset V) (P J : SimpleGraph V) : Prop where
  pairing : IsPairingOn W P
  jle : J ≤ host
  jmatch : IsMatchingGraph J
  jW : ∀ x y, J.Adj x y → x ∈ W
  disj : Disjoint P J
  ends : ∀ v ∈ W, ∃ u ∈ unmatchedBy J W, (P ⊔ J).Reachable v u

/-- The suppressed pairing: path ends joined by a path of `P ∪ J`. -/
def suppressed (W : Finset V) (P J : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ∈ unmatchedBy J W ∧ y ∈ unmatchedBy J W ∧ x ≠ y ∧ (P ⊔ J).Reachable x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- If no pair of `P` has both ends matched by `J`, every vertex reaches an
unmatched vertex (the components are `u' — u — v — v'` or single pairs). -/
lemma ends_of_no_pair {W : Finset V} {P J : SimpleGraph V} (hP : IsPairingOn W P)
    (hno : ∀ x y, P.Adj x y → (∃ z, J.Adj x z) → (∃ z, J.Adj y z) → False) :
    ∀ v ∈ W, ∃ u ∈ unmatchedBy J W, (P ⊔ J).Reachable v u := by
  intro v hv
  by_cases hJ : ∃ z, J.Adj v z
  · obtain ⟨m, hm⟩ := hP.exists hv
    refine ⟨m, mem_unmatchedBy.mpr ⟨hP.mem_right hm, fun h => hno v m hm hJ h⟩, ?_⟩
    exact Adj.reachable (Or.inl hm)
  · exact ⟨v, mem_unmatchedBy.mpr ⟨hv, hJ⟩, Reachable.refl _⟩

namespace SuppData

variable {host : SimpleGraph V} {W : Finset V} {P J : SimpleGraph V} (h : SuppData host W P J)
include h

lemma reach_mem {u v : V} (hu : u ∈ W) (huv : (P ⊔ J).Reachable u v) : v ∈ W := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact hu
  | cons hadj _ ih =>
    rcases hadj with h1 | h1
    · exact ih (h.pairing.mem_right h1)
    · exact ih (h.jW _ _ h1.symm)

lemma degree_matched [DecidableRel (P ⊔ J).Adj] {v : V} (hv : v ∈ W) (hJ : ∃ y, J.Adj v y) :
    (P ⊔ J).degree v = 2 := by
  obtain ⟨m, hm⟩ := h.pairing.exists hv
  obtain ⟨j, hj⟩ := hJ
  rw [← card_neighborFinset_eq_degree]
  have hne : m ≠ j := by
    rintro rfl
    exact (disjoint_iff_inf_le.mp h.disj) (show (P ⊓ J).Adj v m from ⟨hm, hj⟩)
  rw [card_eq_two]
  refine ⟨m, j, hne, ?_⟩
  ext w
  simp only [mem_neighborFinset, sup_adj, mem_insert, mem_singleton]
  constructor
  · rintro (h1 | h1)
    · exact Or.inl (h.pairing.eq h1 hm)
    · exact Or.inr (h.jmatch _ _ _ h1 hj)
  · rintro (rfl | rfl)
    · exact Or.inl hm
    · exact Or.inr hj

lemma degree_unmatched [DecidableRel (P ⊔ J).Adj] {v : V} (hv : v ∈ W) (hJ : ¬ ∃ y, J.Adj v y) :
    (P ⊔ J).degree v = 1 := by
  obtain ⟨m, hm⟩ := h.pairing.exists hv
  rw [← card_neighborFinset_eq_degree, card_eq_one]
  refine ⟨m, ?_⟩
  ext w
  simp only [mem_neighborFinset, sup_adj, mem_singleton]
  constructor
  · rintro (h1 | h1)
    · exact h.pairing.eq h1 hm
    · exact absurd ⟨w, h1⟩ hJ
  · rintro rfl; exact Or.inl hm

/-- Each unmatched vertex is joined in `P ∪ J` to exactly one other unmatched
vertex. -/
lemma partner {u : V} (hu : u ∈ unmatchedBy J W) :
    ∃! u', u' ∈ unmatchedBy J W ∧ u' ≠ u ∧ (P ⊔ J).Reachable u u' := by
  classical
  obtain ⟨huW, huJ⟩ := mem_unmatchedBy.mp hu
  set K := P ⊔ J
  set c := K.connectedComponentMk u
  have hsuppW : ∀ v ∈ c.supp, v ∈ W := by
    intro v hv
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hv
    exact h.reach_mem huW hv.symm
  have hdeg : ∀ v ∈ c.supp, K.degree v = 1 ∨ K.degree v = 2 := by
    intro v hv
    by_cases hJ : ∃ y, J.Adj v y
    · exact Or.inr (h.degree_matched (hsuppW v hv) hJ)
    · exact Or.inl (h.degree_unmatched (hsuppW v hv) hJ)
  have hleaf : ∀ v, v ∈ c.supp.toFinset.filter (fun v => K.degree v = 1) ↔
      v ∈ unmatchedBy J W ∧ K.Reachable u v := by
    intro v
    simp only [mem_filter, Set.mem_toFinset, ConnectedComponent.mem_supp_iff, c,
      ConnectedComponent.eq, mem_unmatchedBy]
    constructor
    · rintro ⟨hr, hd⟩
      have hvW := h.reach_mem huW hr.symm
      refine ⟨⟨hvW, fun hJ => ?_⟩, hr.symm⟩
      have := h.degree_matched hvW hJ
      exact absurd (hd.symm.trans this) (by norm_num)
    · rintro ⟨⟨hvW, hvJ⟩, hr⟩
      exact ⟨hr.symm, h.degree_unmatched hvW hvJ⟩
  have humem : u ∈ c.supp.toFinset.filter (fun v => K.degree v = 1) :=
    (hleaf u).mpr ⟨hu, Reachable.refl _⟩
  rcases component_leaves K c hdeg with h0 | h2
  · rw [card_eq_zero] at h0; rw [h0] at humem; simp at humem
  · obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp h2
    have hmem : ∀ v, (v ∈ unmatchedBy J W ∧ K.Reachable u v) ↔ v = a ∨ v = b := by
      intro v; rw [← hleaf, hS]; simp
    rcases (hmem u).mp ⟨hu, Reachable.refl _⟩ with rfl | rfl
    · refine ⟨b, ⟨((hmem b).mpr (Or.inr rfl)).1, hab.symm, ((hmem b).mpr (Or.inr rfl)).2⟩, ?_⟩
      rintro y ⟨hy, hyu, hr⟩
      rcases (hmem y).mp ⟨hy, hr⟩ with rfl | rfl
      · exact absurd rfl hyu
      · rfl
    · refine ⟨a, ⟨((hmem a).mpr (Or.inl rfl)).1, hab, ((hmem a).mpr (Or.inl rfl)).2⟩, ?_⟩
      rintro y ⟨hy, hyu, hr⟩
      rcases (hmem y).mp ⟨hy, hr⟩ with rfl | rfl
      · rfl
      · exact absurd rfl hyu

/-- The suppressed pairing is a pairing of the unmatched vertices. -/
lemma suppressed_isPairing : IsPairingOn (unmatchedBy J W) (suppressed W P J) := by
  constructor
  · intro x y hxy; exact hxy.1
  · intro x hx
    obtain ⟨x', ⟨hx', hne, hr⟩, hu⟩ := h.partner hx
    exact ⟨x', ⟨hx, hx', hne.symm, hr⟩, fun y hy => hu y ⟨hy.2.1, hy.2.2.1.symm, hy.2.2.2⟩⟩

/-- **Expansion** (l. 15–19): a companion of the suppressed pairing, together
with the edges of `J`, is a companion of `P`. -/
theorem expand {F : SimpleGraph V} (hF : IsCompanionOn host (unmatchedBy J W) (suppressed W P J) F) :
    IsCompanionOn host W P (F ⊔ J) := by
  refine ⟨sup_le hF.le h.jle, ?_, ?_, ?_⟩
  · constructor
    · rintro x y (hxy | hxy)
      · exact (mem_unmatchedBy.mp (hF.pairing.supp _ _ hxy)).1
      · exact h.jW _ _ hxy
    · intro x hx
      by_cases hJ : ∃ y, J.Adj x y
      · obtain ⟨y, hy⟩ := hJ
        refine ⟨y, Or.inr hy, ?_⟩
        rintro z (hz | hz)
        · exact absurd ⟨y, hy⟩ (mem_unmatchedBy.mp (hF.pairing.supp _ _ hz)).2
        · exact h.jmatch _ _ _ hz hy
      · obtain ⟨y, hy, hyu⟩ := hF.pairing.unique x (mem_unmatchedBy.mpr ⟨hx, hJ⟩)
        refine ⟨y, Or.inl hy, ?_⟩
        rintro z (hz | hz)
        · exact hyu z hz
        · exact absurd ⟨z, hz⟩ hJ
  · rw [disjoint_iff_inf_le]
    rintro x y ⟨hP, hF' | hJ⟩
    · have hx := hF.pairing.supp _ _ hF'
      have hy := hF.pairing.mem_right hF'
      exact (disjoint_iff_inf_le.mp hF.disj) (show (suppressed W P J ⊓ F).Adj x y from
        ⟨⟨hx, hy, hP.ne, Adj.reachable (Or.inl hP)⟩, hF'⟩)
    · exact (disjoint_iff_inf_le.mp h.disj) (show (P ⊓ J).Adj x y from ⟨hP, hJ⟩)
  · have hPJ : ∀ x y, (P ⊔ J).Adj x y → (P ⊔ (F ⊔ J)).Reachable x y := by
      rintro x y (hxy | hxy)
      · exact Adj.reachable (Or.inl hxy)
      · exact Adj.reachable (Or.inr (Or.inr hxy))
    have hSF : ∀ x y, (suppressed W P J ⊔ F).Adj x y → (P ⊔ (F ⊔ J)).Reachable x y := by
      rintro x y (hxy | hxy)
      · exact reachable_of_adj_reachable hPJ hxy.2.2.2
      · exact Adj.reachable (Or.inr (Or.inl hxy))
    intro u hu v hv
    obtain ⟨u', hu', hru⟩ := h.ends u hu
    obtain ⟨v', hv', hrv⟩ := h.ends v hv
    exact (reachable_of_adj_reachable hPJ hru).trans
      ((reachable_of_adj_reachable hSF (hF.conn u' hu' v' hv')).trans
        (reachable_of_adj_reachable hPJ hrv).symm)

end SuppData

/-! ## New pairs created by suppression -/

omit [Fintype V] [DecidableEq V] in
lemma reach_closed {G : SimpleGraph V} {S : Set V} (hS : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S)
    {x y : V} (hx : x ∈ S) (h : G.Reachable x y) : y ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hS _ hx _ hadj)

/-- When no pair of `P` has both ends matched by `J`, every new suppressed pair
joins the `P`-mates of the two ends of an edge of `J`. -/
lemma new_pair_of_no_pair {W : Finset V} {P J : SimpleGraph V} (hP : IsPairingOn W P)
    (hJ : IsMatchingGraph J) (hJW : ∀ x y, J.Adj x y → x ∈ W)
    (hno : ∀ x y, P.Adj x y → (∃ z, J.Adj x z) → (∃ z, J.Adj y z) → False)
    {x y : V} (hxy : (suppressed W P J).Adj x y) (hnP : ¬ P.Adj x y) :
    ∃ u v, J.Adj u v ∧ P.Adj x u ∧ P.Adj y v := by
  obtain ⟨hx, hy, hne, hr⟩ := hxy
  obtain ⟨hxW, hxJ⟩ := mem_unmatchedBy.mp hx
  obtain ⟨hyW, hyJ⟩ := mem_unmatchedBy.mp hy
  obtain ⟨u, hu⟩ := hP.exists hxW
  by_cases huJ : ∃ z, J.Adj u z
  · obtain ⟨w, hw⟩ := huJ
    have hwW : w ∈ W := hJW _ _ hw.symm
    obtain ⟨w', hw'⟩ := hP.exists hwW
    have hw'J : ¬ ∃ z, J.Adj w' z := fun h => hno w w' hw' ⟨u, hw.symm⟩ h
    set S : Set V := {x, u, w, w'}
    have hS : ∀ a ∈ S, ∀ b, (P ⊔ J).Adj a b → b ∈ S := by
      intro a ha b hab
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl | rfl | rfl
      · rcases hab with h1 | h1
        · exact Or.inr (Or.inl (hP.eq h1 hu))
        · exact absurd ⟨b, h1⟩ hxJ
      · rcases hab with h1 | h1
        · exact Or.inl (hP.eq h1 hu.symm)
        · exact Or.inr (Or.inr (Or.inl (hJ _ _ _ h1 hw)))
      · rcases hab with h1 | h1
        · exact Or.inr (Or.inr (Or.inr (hP.eq h1 hw')))
        · exact Or.inr (Or.inl (hJ _ _ _ h1 hw.symm))
      · rcases hab with h1 | h1
        · exact Or.inr (Or.inr (Or.inl (hP.eq h1 hw'.symm)))
        · exact absurd ⟨b, h1⟩ hw'J
    have hyS := reach_closed hS (by simp [S]) hr
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hyS
    rcases hyS with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd hu hnP
    · exact absurd ⟨u, hw.symm⟩ hyJ
    · exact ⟨u, w, hw, hu, hw'.symm⟩
  · set S : Set V := {x, u}
    have hS : ∀ a ∈ S, ∀ b, (P ⊔ J).Adj a b → b ∈ S := by
      intro a ha b hab
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      rcases ha with rfl | rfl
      · rcases hab with h1 | h1
        · exact Or.inr (hP.eq h1 hu)
        · exact absurd ⟨b, h1⟩ hxJ
      · rcases hab with h1 | h1
        · exact Or.inl (hP.eq h1 hu.symm)
        · exact absurd ⟨b, h1⟩ huJ
    have hyS := reach_closed hS (by simp [S]) hr
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hyS
    rcases hyS with rfl | rfl
    · exact absurd rfl hne
    · exact absurd hu hnP

open Classical in
/-- **Suppression introduces at most `|J|` new pairs** (l. 129). -/
lemma card_new_pairs_le {W : Finset V} {P J : SimpleGraph V} (hP : IsPairingOn W P)
    (hJ : IsMatchingGraph J) (hJW : ∀ x y, J.Adj x y → x ∈ W)
    (hno : ∀ x y, P.Adj x y → (∃ z, J.Adj x z) → (∃ z, J.Adj y z) → False) :
    ((suppressed W P J).edgeFinset.filter fun e => e ∉ P.edgeSet).card ≤ J.edgeFinset.card := by
  classical
  choose! mate hmate using fun x (hx : x ∈ W) => hP.exists hx
  have hsub : ((suppressed W P J).edgeFinset.filter fun e => e ∉ P.edgeSet) ⊆
      J.edgeFinset.image (Sym2.map mate) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    induction e using Sym2.ind with
    | h x y =>
    rw [mem_edgeFinset, mem_edgeSet] at he1
    rw [mem_edgeSet] at he2
    obtain ⟨u, v, huv, hxu, hyv⟩ := new_pair_of_no_pair hP hJ hJW hno he1 he2
    refine mem_image.mpr ⟨s(u, v), (mem_edgeFinset).mpr huv, ?_⟩
    have hu : u ∈ W := hJW _ _ huv
    have hv : v ∈ W := hJW _ _ huv.symm
    rw [Sym2.map_mk, hP.eq (hmate u hu) hxu.symm, hP.eq (hmate v hv) hyv.symm]
  exact (card_le_card hsub).trans card_image_le

lemma reach_mem_of_pairing {W : Finset V} {P J : SimpleGraph V} (hP : IsPairingOn W P)
    (hJW : ∀ x y, J.Adj x y → x ∈ W) {v w : V} (hv : v ∈ W) (h : (P ⊔ J).Reachable v w) :
    w ∈ W := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact hv
  | cons hadj _ ih =>
    rcases hadj with h1 | h1
    · exact ih (hP.mem_right h1)
    · exact ih (hJW _ _ h1.symm)

lemma degree_sup_matched {W : Finset V} {P J : SimpleGraph V} (hP : IsPairingOn W P)
    (hJ : IsMatchingGraph J) (hd : Disjoint P J) [DecidableRel (P ⊔ J).Adj] {v : V}
    (hv : v ∈ W) (hJv : ∃ y, J.Adj v y) : (P ⊔ J).degree v = 2 := by
  obtain ⟨m, hm⟩ := hP.exists hv
  obtain ⟨j, hj⟩ := hJv
  rw [← card_neighborFinset_eq_degree]
  have hne : m ≠ j := by
    rintro rfl
    exact (disjoint_iff_inf_le.mp hd) (show (P ⊓ J).Adj v m from ⟨hm, hj⟩)
  rw [card_eq_two]
  refine ⟨m, j, hne, ?_⟩
  ext w
  simp only [mem_neighborFinset, sup_adj, mem_insert, mem_singleton]
  constructor
  · rintro (h1 | h1)
    · exact Or.inl (hP.eq h1 hm)
    · exact Or.inr (hJ _ _ _ h1 hj)
  · rintro (rfl | rfl)
    · exact Or.inl hm
    · exact Or.inr hj

/-- If `P ∪ J` has no cycle, every vertex reaches a vertex unmatched by `J`
(each component is a path; l. 12–14). -/
lemma ends_of_acyclic {W : Finset V} {P J : SimpleGraph V} (hP : IsPairingOn W P)
    (hJ : IsMatchingGraph J) (hJW : ∀ x y, J.Adj x y → x ∈ W) (hd : Disjoint P J)
    (hac : (P ⊔ J).IsAcyclic) :
    ∀ v ∈ W, ∃ u ∈ unmatchedBy J W, (P ⊔ J).Reachable v u := by
  classical
  intro v hv
  set c := (P ⊔ J).connectedComponentMk v
  have hT : ((P ⊔ J).induce (c.supp : Set V)).IsTree := hac.isTree_connectedComponent c
  have hmem : ∀ w, w ∈ c.supp ↔ (P ⊔ J).Reachable v w := by
    intro w
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  obtain ⟨m, hm⟩ := hP.exists hv
  have : Nontrivial c.supp := ⟨⟨⟨v, (hmem v).mpr (Reachable.refl _)⟩,
    ⟨m, (hmem m).mpr (Adj.reachable (Or.inl hm))⟩, fun h => hm.ne (congrArg Subtype.val h)⟩⟩
  obtain ⟨w, hw⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hsub : (P ⊔ J).neighborSet w ⊆ c.supp := by
    intro x hx
    rw [mem_neighborSet] at hx
    exact (hmem x).mpr (((hmem w).mp w.2).trans (Adj.reachable hx))
  have hdeg : (P ⊔ J).degree w = 1 := by
    rw [← hw]; exact (degree_induce_of_neighborSet_subset hsub).symm
  have hwW : (w : V) ∈ W := reach_mem_of_pairing hP hJW hv ((hmem w).mp w.2)
  refine ⟨w, mem_unmatchedBy.mpr ⟨hwW, fun hJw => ?_⟩, (hmem w).mp w.2⟩
  have := degree_sup_matched hP hJ hd hwW hJw
  omega

end X1362
