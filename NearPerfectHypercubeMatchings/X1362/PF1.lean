import X1362.ForestExpand
import X1362.GluingPairs

/-!
# The open path forest of the survivor section

`X1362-proof.md` l. 2702–2706 and l. 3083–3092: for two edge-disjoint
matchings `M`, `J` covering every vertex with `M ∪ J` a forest, `M ∪ J` is a
path forest; its ends (the *exposed labels*) are the vertices not matched by
both, and the end pairing joins the two ends of each path.

* `pathData_sup_matchings` / `pathData_exposedBy` – the path forest.
* `mem_exposedBy`, `notMem_exposedBy_iff`, `mem_exposedBy_iff_ncard` – the
  exposed labels; the internal labels are those matched by both (a).
* `card_new_ends_le` – ends whose partner is not their `M`-mate number at most
  `2 |J|` (b).
* `card_internal_le` – internal labels number at most `2 |J|` (c).
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The end pairing of a path forest `G` with ends `W`: distinct ends in one
component. -/
def endPairing (G : SimpleGraph V) (W : Finset V) : SimpleGraph V where
  Adj x y := x ∈ W ∧ y ∈ W ∧ x ≠ y ∧ G.Reachable x y
  symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- The exposed labels: vertices not matched by both `M` and `J`. -/
noncomputable def exposedBy (M J : SimpleGraph V) : Finset V := by
  classical exact univ.filter fun v => ¬((∃ y, M.Adj v y) ∧ (∃ y, J.Adj v y))

omit [DecidableEq V] in
lemma mem_exposedBy {M J : SimpleGraph V} {v : V} :
    v ∈ exposedBy M J ↔ ¬((∃ y, M.Adj v y) ∧ (∃ y, J.Adj v y)) := by
  classical simp [exposedBy]

omit [DecidableEq V] in
lemma notMem_exposedBy_iff {M J : SimpleGraph V} {v : V} :
    v ∉ exposedBy M J ↔ (∃ y, M.Adj v y) ∧ (∃ y, J.Adj v y) := by
  rw [mem_exposedBy, not_not]

omit [DecidableEq V] in
/-- `exposedBy M J` is the filter of the statement (a). -/
lemma exposedBy_eq {M J : SimpleGraph V} [DecidableRel M.Adj] [DecidableRel J.Adj] :
    exposedBy M J = univ.filter (fun v => ¬((∃ y, M.Adj v y) ∧ (∃ y, J.Adj v y))) := by
  ext v; rw [mem_exposedBy, Finset.mem_filter]; simp

omit [Fintype V] [DecidableEq V] in
lemma degree_eq_ncard (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (v : V) :
    G.degree v = (G.neighborSet v).ncard := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

section Matchings

variable {M J : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
lemma ncard_nbr_sup_of_both (hM : IsMatchingGraph M) (hJ : IsMatchingGraph J)
    (hd : Disjoint M J) {v : V} (h : (∃ y, M.Adj v y) ∧ (∃ y, J.Adj v y)) :
    ((M ⊔ J).neighborSet v).ncard = 2 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have hab : a ≠ b := by
    rintro rfl; exact (disjoint_iff_inf_le.mp hd) (show (M ⊓ J).Adj v a from ⟨ha, hb⟩)
  have : (M ⊔ J).neighborSet v = {a, b} := by
    ext w; simp only [mem_neighborSet, sup_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · exact Or.inl (hM _ _ _ h ha)
      · exact Or.inr (hJ _ _ _ h hb)
    · rintro (rfl | rfl)
      · exact Or.inl ha
      · exact Or.inr hb
  rw [this, Set.ncard_pair hab]

omit [Fintype V] [DecidableEq V] in
lemma ncard_nbr_sup_of_not_both (hM : IsMatchingGraph M) (hJ : IsMatchingGraph J)
    (hcov : ∀ v, (∃ y, M.Adj v y) ∨ (∃ y, J.Adj v y)) {v : V}
    (h : ¬((∃ y, M.Adj v y) ∧ (∃ y, J.Adj v y))) :
    ((M ⊔ J).neighborSet v).ncard = 1 := by
  rcases hcov v with ⟨a, ha⟩ | ⟨b, hb⟩
  · have hJv : ¬ ∃ y, J.Adj v y := fun h' => h ⟨⟨a, ha⟩, h'⟩
    have : (M ⊔ J).neighborSet v = {a} := by
      ext w; simp only [mem_neighborSet, sup_adj, Set.mem_singleton_iff]
      constructor
      · rintro (h1 | h1)
        · exact hM _ _ _ h1 ha
        · exact absurd ⟨w, h1⟩ hJv
      · rintro rfl; exact Or.inl ha
    rw [this, Set.ncard_singleton]
  · have hMv : ¬ ∃ y, M.Adj v y := fun h' => h ⟨h', ⟨b, hb⟩⟩
    have : (M ⊔ J).neighborSet v = {b} := by
      ext w; simp only [mem_neighborSet, sup_adj, Set.mem_singleton_iff]
      constructor
      · rintro (h1 | h1)
        · exact absurd ⟨w, h1⟩ hMv
        · exact hJ _ _ _ h1 hb
      · rintro rfl; exact Or.inr hb
    rw [this, Set.ncard_singleton]

/-- **The open path forest** (l. 3083–3092): `M ∪ J` is a path forest whose
ends are the vertices not matched by both, paired along the paths. -/
theorem pathData_sup_matchings (hM : IsMatchingGraph M) (hJ : IsMatchingGraph J)
    (hd : Disjoint M J) (hac : (M ⊔ J).IsAcyclic)
    (hcov : ∀ v, (∃ y, M.Adj v y) ∨ (∃ y, J.Adj v y))
    {W : Finset V} (hW : ∀ v, v ∈ W ↔ ¬((∃ y, M.Adj v y) ∧ (∃ y, J.Adj v y))) :
    PathData (M ⊔ J) (endPairing (M ⊔ J) W) W := by
  classical
  set K := M ⊔ J with hK
  have hn1 : ∀ v ∈ W, (K.neighborSet v).ncard = 1 := fun v hv =>
    ncard_nbr_sup_of_not_both hM hJ hcov ((hW v).mp hv)
  have hn2 : ∀ v, v ∉ W → (K.neighborSet v).ncard = 2 := fun v hv =>
    ncard_nbr_sup_of_both hM hJ hd (not_not.mp (fun h => hv ((hW v).mpr h)))
  have hdeg1 : ∀ v, K.degree v = 1 ↔ v ∈ W := by
    intro v; rw [degree_eq_ncard]
    by_cases hv : v ∈ W
    · simp [hv, hn1 v hv]
    · simp [hv, hn2 v hv]
  have hdeg : ∀ v, K.degree v = 1 ∨ K.degree v = 2 := by
    intro v; rw [degree_eq_ncard]
    by_cases hv : v ∈ W
    · exact Or.inl (hn1 v hv)
    · exact Or.inr (hn2 v hv)
  refine ⟨hn1, hn2, ?_, fun u v h => h.2.2.2, fun u hu v hv h => ⟨hu, hv, h.ne, h.reachable⟩, ?_⟩
  · refine ⟨fun x y h => h.1, fun u hu => ?_⟩
    have hleaf : ∀ v, v ∈ (K.connectedComponentMk u).supp.toFinset.filter
        (fun v => K.degree v = 1) ↔ v ∈ W ∧ K.Reachable u v := by
      intro v
      simp only [Finset.mem_filter, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
        ConnectedComponent.eq, hdeg1]
      exact ⟨fun ⟨hr, h⟩ => ⟨h, hr.symm⟩, fun ⟨h, hr⟩ => ⟨hr.symm, h⟩⟩
    rcases component_leaves K (K.connectedComponentMk u) (fun v _ => hdeg v) with h0 | h2
    · have := (hleaf u).mpr ⟨hu, Reachable.refl _⟩
      rw [card_eq_zero] at h0; rw [h0] at this; simp at this
    · obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp h2
      have hmem : ∀ v, (v ∈ W ∧ K.Reachable u v) ↔ v = a ∨ v = b := by
        intro v; rw [← hleaf, hS]; simp
      rcases (hmem u).mp ⟨hu, Reachable.refl _⟩ with hua | hub
      · obtain ⟨hbW, hbr⟩ := (hmem b).mpr (Or.inr rfl)
        refine ⟨b, ⟨hu, hbW, hua ▸ hab, hbr⟩, ?_⟩
        rintro y ⟨-, hyW, hyu, hr⟩
        rcases (hmem y).mp ⟨hyW, hr⟩ with rfl | rfl
        · exact absurd hua hyu
        · rfl
      · obtain ⟨haW, har⟩ := (hmem a).mpr (Or.inl rfl)
        refine ⟨a, ⟨hu, haW, hub ▸ hab.symm, har⟩, ?_⟩
        rintro y ⟨-, hyW, hyu, hr⟩
        rcases (hmem y).mp ⟨hyW, hr⟩ with rfl | rfl
        · rfl
        · exact absurd hub hyu
  · intro v
    set c := K.connectedComponentMk v
    have hT : (K.induce (c.supp : Set V)).IsTree := hac.isTree_connectedComponent c
    have hmem : ∀ w, w ∈ c.supp ↔ K.Reachable v w := by
      intro w
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    obtain ⟨m, hm⟩ : ∃ m, K.Adj v m := by
      rcases hcov v with ⟨a, ha⟩ | ⟨b, hb⟩
      · exact ⟨a, Or.inl ha⟩
      · exact ⟨b, Or.inr hb⟩
    have : Nontrivial c.supp := ⟨⟨⟨v, (hmem v).mpr (Reachable.refl _)⟩,
      ⟨m, (hmem m).mpr (Adj.reachable hm)⟩, fun h => hm.ne (congrArg Subtype.val h)⟩⟩
    obtain ⟨w, hw⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hsub : K.neighborSet w ⊆ c.supp := by
      intro x hx
      rw [mem_neighborSet] at hx
      exact (hmem x).mpr (((hmem w).mp w.2).trans (Adj.reachable hx))
    have hdw : K.degree w = 1 := by
      rw [← hw]; exact (degree_induce_of_neighborSet_subset hsub).symm
    exact ⟨w, (hdeg1 w).mp hdw, (hmem w).mp w.2⟩

/-- The open path forest with ends `exposedBy M J`. -/
theorem pathData_exposedBy (hM : IsMatchingGraph M) (hJ : IsMatchingGraph J)
    (hd : Disjoint M J) (hac : (M ⊔ J).IsAcyclic)
    (hcov : ∀ v, (∃ y, M.Adj v y) ∨ (∃ y, J.Adj v y)) :
    PathData (M ⊔ J) (endPairing (M ⊔ J) (exposedBy M J)) (exposedBy M J) :=
  pathData_sup_matchings hM hJ hd hac hcov (fun _ => mem_exposedBy)

/-- (a) Exposed labels are exactly the vertices of degree one in `M ∪ J`. -/
lemma mem_exposedBy_iff_ncard (hM : IsMatchingGraph M) (hJ : IsMatchingGraph J)
    (hd : Disjoint M J) (hcov : ∀ v, (∃ y, M.Adj v y) ∨ (∃ y, J.Adj v y)) (v : V) :
    v ∈ exposedBy M J ↔ ((M ⊔ J).neighborSet v).ncard = 1 := by
  constructor
  · intro hv; exact ncard_nbr_sup_of_not_both hM hJ hcov (mem_exposedBy.mp hv)
  · intro h; by_contra hv
    rw [ncard_nbr_sup_of_both hM hJ hd (notMem_exposedBy_iff.mp hv)] at h
    omega

omit [DecidableEq V] in
/-- The vertices matched by a matching number at most twice its edges. -/
lemma card_matched_le [DecidableRel J.Adj] :
    (univ.filter fun v => ∃ y, J.Adj v y).card ≤ 2 * J.edgeFinset.card := by
  rw [← J.sum_degrees_eq_twice_card_edges, card_eq_sum_ones]
  calc ∑ v ∈ univ.filter (fun v => ∃ y, J.Adj v y), 1
      ≤ ∑ v ∈ univ.filter (fun v => ∃ y, J.Adj v y), J.degree v := by
        apply sum_le_sum; intro v hv
        exact (J.degree_pos_iff_exists_adj v).mpr (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v, J.degree v := sum_le_sum_of_subset (filter_subset _ _)

open Classical in
/-- (c) The internal labels (matched by both) number at most `2 |J|`. -/
theorem card_internal_le :
    (univ.filter fun v => v ∉ exposedBy M J).card ≤ 2 * J.edgeFinset.card := by
  refine le_trans (card_le_card ?_) card_matched_le
  intro v hv
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨mem_univ _, (notMem_exposedBy_iff.mp hv.2).2⟩

open Classical in
/-- (b) **Ends with a new partner.** The ends whose partner along the forest is
not their `M`-mate number at most `2 |J|`. -/
theorem card_new_ends_le (hM : IsMatchingGraph M) (hJ : IsMatchingGraph J)
    (hd : Disjoint M J) (hac : (M ⊔ J).IsAcyclic)
    (hcov : ∀ v, (∃ y, M.Adj v y) ∨ (∃ y, J.Adj v y)) :
    ((exposedBy M J).filter fun u =>
        ∃ v, (endPairing (M ⊔ J) (exposedBy M J)).Adj u v ∧ ¬ M.Adj u v).card ≤
      2 * J.edgeFinset.card := by
  set W := exposedBy M J
  have hPD := pathData_exposedBy hM hJ hd hac hcov
  choose! mate hmate using fun u (h : ∃ y, M.Adj u y) => h
  let f : V → V := fun u => if ∃ y, J.Adj u y then u else mate u
  refine le_trans (card_le_card_of_injOn f ?_ ?_) card_matched_le
  · intro u hu
    have hu' := Finset.mem_filter.mp hu
    obtain ⟨huW, v, hPv, hnM⟩ := hu'
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_cases huJ : ∃ y, J.Adj u y
    · simp only [f, huJ, ↓reduceIte]
    · simp only [f, huJ, ↓reduceIte]
      have huM : ∃ y, M.Adj u y := (hcov u).resolve_right huJ
      have ha := hmate u huM
      by_contra hna
      have haW : mate u ∈ W := mem_exposedBy.mpr (fun h => hna h.2)
      have hPa : (endPairing (M ⊔ J) W).Adj u (mate u) :=
        ⟨huW, haW, ha.ne, Adj.reachable (Or.inl ha)⟩
      have := hPD.pairing.eq hPv hPa
      exact hnM (this ▸ ha)
  · intro u hu u' hu' h
    have huW := (Finset.mem_filter.mp hu).1
    have hu'W := (Finset.mem_filter.mp hu').1
    by_cases huJ : ∃ y, J.Adj u y <;> by_cases hu'J : ∃ y, J.Adj u' y
    · simpa [f, huJ, hu'J] using h
    · simp only [f, huJ, ↓reduceIte, hu'J, ↓reduceIte] at h
      have hm := hmate u' ((hcov u').resolve_right hu'J)
      rw [← h] at hm
      exact absurd ⟨⟨u', hm.symm⟩, huJ⟩ (mem_exposedBy.mp huW)
    · simp only [f, huJ, ↓reduceIte, hu'J, ↓reduceIte] at h
      have hm := hmate u ((hcov u).resolve_right huJ)
      rw [h] at hm
      exact absurd ⟨⟨u, hm.symm⟩, hu'J⟩ (mem_exposedBy.mp hu'W)
    · simp only [f, huJ, ↓reduceIte, hu'J, ↓reduceIte] at h
      have hm := hmate u ((hcov u).resolve_right huJ)
      have hm' := hmate u' ((hcov u').resolve_right hu'J)
      rw [h] at hm
      exact hM _ _ _ hm.symm hm'.symm

end Matchings

end X1362
