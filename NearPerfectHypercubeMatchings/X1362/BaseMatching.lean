import X1362.Published
import X1362.GluingPairs

/-!
# Lemma 5 (the second matching on the base)

`signed-row-routing.md` l. 21–46.  The abstract core: `K` is a graph on the
base `Q_d` (the crossing graph together with `F₁`) all of whose components
have even order, and `D₀` is a matching whose edges lie inside components of
`K`.  Fink's perfect-pairing theorem gives a cube perfect matching `F₀`
disjoint from `D₀` with `K ⊔ F₀` connected.
-/

namespace X1362

open SimpleGraph Finset

variable {α κ : Type*} [Fintype α] [DecidableEq α] [DecidableEq κ]

/-- Pair an even set within classes: if every class meets `U` evenly, `U` has
a pairing whose pairs stay inside classes. -/
lemma exists_pairing_within (comp : α → κ) :
    ∀ U : Finset α, (∀ k, Even (U.filter fun x => comp x = k).card) →
      ∃ Q : SimpleGraph α, IsPairingOn U Q ∧ ∀ x y, Q.Adj x y → comp x = comp y := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  intro hU
  by_cases h0 : U = ∅
  · subst h0; exact ⟨⊥, ⟨fun _ _ h => h.elim, fun _ h => by simp at h⟩, fun _ _ h => h.elim⟩
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h0
  have hcls : 1 < (U.filter fun x => comp x = comp a).card := by
    obtain ⟨r, hr⟩ := hU (comp a)
    have : 0 < (U.filter fun x => comp x = comp a).card := card_pos.mpr ⟨a, by simp [ha]⟩
    omega
  obtain ⟨b, hb, hba⟩ := exists_mem_ne hcls a
  obtain ⟨hbU, hbc⟩ := mem_filter.mp hb
  set U' := U \ {a, b}
  have hab : {a, b} ⊆ U := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hsub : U' ⊂ U := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => ?_⟩
    have : a ∈ U' := by rw [h]; exact ha
    simp [U'] at this
  obtain ⟨Q', hQ', hQ'c⟩ := ih U' hsub (by
    intro k
    have hsplit : U.filter (fun x => comp x = k) =
        U'.filter (fun x => comp x = k) ∪ ({a, b} : Finset α).filter (fun x => comp x = k) := by
      ext x; simp only [U', mem_filter, mem_union, mem_sdiff]; constructor
      · rintro ⟨hx, hk⟩; by_cases hxab : x ∈ ({a, b} : Finset α)
        · exact Or.inr ⟨hxab, hk⟩
        · exact Or.inl ⟨⟨hx, hxab⟩, hk⟩
      · rintro (⟨⟨hx, -⟩, hk⟩ | ⟨hx, hk⟩)
        · exact ⟨hx, hk⟩
        · exact ⟨hab hx, hk⟩
    have hdisj : Disjoint (U'.filter fun x => comp x = k)
        (({a, b} : Finset α).filter fun x => comp x = k) := by
      apply disjoint_filter_filter; exact sdiff_disjoint
    have h1 := hU k
    rw [hsplit, card_union_of_disjoint hdisj] at h1
    have h2 : Even (({a, b} : Finset α).filter fun x => comp x = k).card := by
      by_cases hk : comp a = k
      · have : ({a, b} : Finset α).filter (fun x => comp x = k) = {a, b} := by
          apply filter_true_of_mem; intro x hx; simp at hx
          rcases hx with rfl | rfl
          · exact hk
          · rw [hbc]; exact hk
        rw [this, card_pair hba.symm]; exact even_two
      · have : ({a, b} : Finset α).filter (fun x => comp x = k) = ∅ := by
          apply filter_false_of_mem; intro x hx; simp at hx
          rcases hx with rfl | rfl
          · exact hk
          · rw [hbc]; exact hk
        rw [this]; exact ⟨0, rfl⟩
    exact (Nat.even_add.mp h1).mpr h2)
  refine ⟨Q' ⊔ pairGraph a b, ?_, ?_⟩
  · have := hQ'.sup (isPairingOn_pair hba.symm) (by
      rw [Finset.disjoint_left]; intro x hx; simp [U'] at hx; simp; tauto)
    rwa [sdiff_union_of_subset hab] at this
  · rintro x y (h | h)
    · exact hQ'c x y h
    · rw [pairGraph_adj, Sym2.eq_iff] at h
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbc.symm
      · exact hbc

open Classical in
/-- **Lemma 5, abstract form** (`signed-row-routing.md` l. 33–46).  Let `K` be a
graph on the base `Q_d`, `d ≥ 2`, whose components all have even order, and
let `D₀` be a matching whose edges join vertices of the same component of `K`.
Then there is a cube perfect matching `F₀` disjoint from `D₀` such that
`K ⊔ F₀` is connected. -/
theorem lemma5_abstract (hFink : FinkPerfectPairing) {d : ℕ} (hd : 2 ≤ d)
    (K : SimpleGraph (Cube d))
    (heven : ∀ c : K.ConnectedComponent, Even (univ.filter fun x => K.connectedComponentMk x = c).card)
    (D₀ : SimpleGraph (Cube d)) (hD₀ : ∀ x y z, D₀.Adj x y → D₀.Adj x z → y = z)
    (hD₀K : ∀ x y, D₀.Adj x y → K.Reachable x y) :
    ∃ F₀ : SimpleGraph (Cube d), F₀ ≤ cubeGraph d ∧ IsPairing F₀ ∧ Disjoint D₀ F₀ ∧
      (K ⊔ F₀).Connected := by
  classical
  set comp := fun x => K.connectedComponentMk x
  set Cov := univ.filter fun x : Cube d => ∃ y, D₀.Adj x y
  set U := univ.filter fun x : Cube d => ¬ ∃ y, D₀.Adj x y
  have hD₀Cov : IsPairingOn Cov D₀ := by
    constructor
    · intro x y h; exact mem_filter.mpr ⟨mem_univ _, y, h⟩
    · intro x hx
      obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
      exact ⟨y, hy, fun z hz => hD₀ _ _ _ hz hy⟩
  have hcomp : ∀ x y, D₀.Adj x y → comp x = comp y := fun x y h =>
    ConnectedComponent.eq.mpr (hD₀K x y h)
  -- each class meets `U` evenly
  have hUeven : ∀ k, Even (U.filter fun x => comp x = k).card := by
    intro k
    set S := univ.filter fun x : Cube d => comp x = k
    have hcov : IsPairingOn (Cov.filter fun x => comp x = k) (restrictPairs D₀ S) := by
      constructor
      · rintro x y ⟨h, hx, -⟩
        exact mem_filter.mpr ⟨hD₀Cov.supp _ _ h, (mem_filter.mp hx).2⟩
      · intro x hx
        obtain ⟨hxC, hxk⟩ := mem_filter.mp hx
        obtain ⟨y, hy, hyu⟩ := hD₀Cov.unique x hxC
        refine ⟨y, ⟨hy, mem_filter.mpr ⟨mem_univ _, hxk⟩,
          mem_filter.mpr ⟨mem_univ _, (hcomp x y hy).symm.trans hxk⟩⟩, fun z hz => hyu z hz.1⟩
    have h1 := hcov.even_card
    have h2 : Even S.card := heven k
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x => ∃ y, D₀.Adj x y)
    have e1 : (S.filter fun x => ∃ y, D₀.Adj x y) = Cov.filter fun x => comp x = k := by
      ext x; simp [S, Cov, and_comm]
    have e2 : (S.filter fun x => ¬ ∃ y, D₀.Adj x y) = U.filter fun x => comp x = k := by
      ext x; simp [S, U, and_comm]
    rw [e1, e2] at hsplit
    rcases h1 with ⟨a, ha⟩; rcases h2 with ⟨b, hb⟩
    exact ⟨b - a, by omega⟩
  obtain ⟨Q, hQ, hQc⟩ := exists_pairing_within comp U hUeven
  have hPi : IsPairing (D₀ ⊔ Q) := by
    have := hD₀Cov.sup hQ (disjoint_filter_filter_not _ _ _)
    rw [filter_union_filter_not_eq _ _] at this
    exact isPairingOn_univ_iff.mp this
  obtain ⟨F, hF⟩ := hFink d hd _ hPi
  refine ⟨F, hF.le_host, hF.perfect, hF.disjoint.mono_left le_sup_left, ?_⟩
  have : Nonempty (Cube d) := ⟨fun _ => false⟩
  refine Connected.mk fun u v => ?_
  refine reachable_of_adj_reachable ?_ (hF.connected.preconnected u v)
  rintro x y ((h | h) | h)
  · exact (hD₀K x y h).mono le_sup_left
  · exact (ConnectedComponent.eq.mp (hQc x y h)).mono le_sup_left
  · exact Adj.reachable (Or.inr h)

end X1362
