import X1362.GluingBasic

/-!
# Combinatorial tools for guard-preserving elimination

`signed-cell-preliminaries.md` l. 169–200.

* `IsPairingOn.even_card` – a set with a pairing has even order.
* `exists_pairingOn` – every even set has a pairing.
* `exists_pairing_avoiding` – on at least four free ports a pairing can avoid
  any matching of forbidden edges (the switching argument of l. 192–196).
* `exists_J` – the temporary pairing of a leaf with at least four ports:
  avoid the blockers and retain all planted pairs but at most one
  (l. 186–200).
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A matching (as a simple graph): every vertex has at most one neighbour. -/
def IsMatchingGraph (M : SimpleGraph V) : Prop := ∀ x y z, M.Adj x y → M.Adj x z → y = z

lemma IsPairingOn.isMatchingGraph {W : Finset V} {P : SimpleGraph V} (h : IsPairingOn W P) :
    IsMatchingGraph P := fun _ _ _ => h.eq

/-- A set carrying a pairing has even order. -/
lemma IsPairingOn.even_card {W : Finset V} {P : SimpleGraph V} (h : IsPairingOn W P) :
    Even W.card := by
  classical
  have hsum := P.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, P.degree v = if v ∈ W then 1 else 0 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hv
    · obtain ⟨y, hy, hyu⟩ := h.unique v hv
      rw [card_eq_one]; refine ⟨y, ?_⟩
      ext z; simp only [mem_neighborFinset, mem_singleton]
      exact ⟨fun hz => hyu z hz, fun hz => hz ▸ hy⟩
    · rw [card_eq_zero]; ext z; simp only [mem_neighborFinset, notMem_empty, iff_false]
      exact h.not_adj hv
  simp_rw [hdeg, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one] at hsum
  rw [hsum]; exact even_two_mul _

/-- The pair graph on two vertices. -/
def pairGraph (a b : V) : SimpleGraph V := SimpleGraph.fromEdgeSet {s(a, b)}

lemma pairGraph_adj {a b x y : V} : (pairGraph a b).Adj x y ↔ s(x, y) = s(a, b) ∧ x ≠ y := by
  simp [pairGraph]

lemma isPairingOn_pair {a b : V} (hab : a ≠ b) : IsPairingOn {a, b} (pairGraph a b) := by
  constructor
  · intro x y h
    rw [pairGraph_adj, Sym2.eq_iff] at h
    rcases h.1 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · refine ⟨b, pairGraph_adj.mpr ⟨rfl, hab⟩, fun y hy => ?_⟩
      have hy : (pairGraph x b).Adj x y := hy
      rw [pairGraph_adj, Sym2.eq_iff] at hy
      rcases hy.1 with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd rfl hy.2
    · refine ⟨a, pairGraph_adj.mpr ⟨Sym2.eq_swap, hab.symm⟩, fun y hy => ?_⟩
      have hy : (pairGraph a x).Adj x y := hy
      rw [pairGraph_adj, Sym2.eq_iff] at hy
      rcases hy.1 with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
      · exact absurd rfl hy.2
      · rfl

/-- Union of pairings on disjoint sets. -/
lemma IsPairingOn.sup {W₁ W₂ : Finset V} {P₁ P₂ : SimpleGraph V} (h₁ : IsPairingOn W₁ P₁)
    (h₂ : IsPairingOn W₂ P₂) (hd : Disjoint W₁ W₂) : IsPairingOn (W₁ ∪ W₂) (P₁ ⊔ P₂) := by
  constructor
  · rintro x y (h | h)
    · exact mem_union_left _ (h₁.supp _ _ h)
    · exact mem_union_right _ (h₂.supp _ _ h)
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨y, hy, hyu⟩ := h₁.unique x hx
      refine ⟨y, Or.inl hy, ?_⟩
      rintro z (hz | hz)
      · exact hyu z hz
      · exact absurd (h₂.supp _ _ hz) (Finset.disjoint_left.mp hd hx)
    · obtain ⟨y, hy, hyu⟩ := h₂.unique x hx
      refine ⟨y, Or.inr hy, ?_⟩
      rintro z (hz | hz)
      · exact absurd (h₁.supp _ _ hz) (Finset.disjoint_right.mp hd hx)
      · exact hyu z hz

/-- Every even set has a pairing. -/
lemma exists_pairingOn : ∀ (X : Finset V), Even X.card → ∃ Q : SimpleGraph V, IsPairingOn X Q := by
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
  intro hX
  by_cases h0 : X = ∅
  · subst h0; exact ⟨⊥, ⟨fun _ _ h => h.elim, fun _ h => by simp at h⟩⟩
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr h0
  have h1 : 1 < X.card := by
    rcases hX with ⟨r, hr⟩
    have := card_pos.mpr ⟨a, ha⟩
    omega
  obtain ⟨b, hb, hba⟩ := exists_mem_ne h1 a
  set X' := X \ {a, b}
  have hsub : X' ⊂ X := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => ?_⟩
    have : a ∈ X' := by rw [h]; exact ha
    simp [X'] at this
  have hab : {a, b} ⊆ X := by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hcard : X'.card + 2 = X.card := by
    rw [card_sdiff_of_subset hab, card_pair hba.symm]; have := card_le_card hab
    rw [card_pair hba.symm] at this; omega
  obtain ⟨Q', hQ'⟩ := ih X' hsub (by
    rcases hX with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩)
  refine ⟨Q' ⊔ pairGraph a b, ?_⟩
  have := hQ'.sup (isPairingOn_pair hba.symm) (by
    rw [Finset.disjoint_left]; intro x hx; simp [X'] at hx; simp; tauto)
  rwa [sdiff_union_of_subset hab] at this

/-! ## Avoiding a matching of forbidden pairs -/

/-- **Switching** (l. 192–196): on at least four vertices a pairing can avoid any
matching of forbidden pairs. -/
lemma exists_pairing_avoiding (X : Finset V) (hX : Even X.card) (h4 : 4 ≤ X.card)
    (Bl : SimpleGraph V) (hBl : IsMatchingGraph Bl) :
    ∃ Q, IsPairingOn X Q ∧ ∀ x y, Q.Adj x y → ¬ Bl.Adj x y := by
  classical
  obtain ⟨Q0, hQ0⟩ := exists_pairingOn X hX
  set S := (univ : Finset (SimpleGraph V)).filter fun Q => IsPairingOn X Q
  obtain ⟨Q, hQS, hmin⟩ := S.exists_min_image (fun Q => (Q ⊓ Bl).edgeFinset.card) ⟨Q0, by simp [S, hQ0]⟩
  have hQ : IsPairingOn X Q := by simpa [S] using hQS
  refine ⟨Q, hQ, ?_⟩
  intro a b hab hbl
  exfalso
  have ha : a ∈ X := hQ.supp _ _ hab
  have hb : b ∈ X := hQ.mem_right hab
  -- another vertex `c` and its mate `d`
  obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ X, c ≠ a ∧ c ≠ b := by
    have : 2 < (X.erase a).card := by rw [card_erase_of_mem ha]; omega
    obtain ⟨c, hc, hcb⟩ := exists_mem_ne (by
      have := this; omega : 1 < (X.erase a).card) b
    exact ⟨c, (mem_erase.mp hc).2, (mem_erase.mp hc).1, hcb⟩
  obtain ⟨d, hcd⟩ := hQ.exists hc
  have hda : d ≠ a := by rintro rfl; exact hcb (hQ.eq hcd.symm hab)
  have hdb : d ≠ b := by rintro rfl; exact hca (hQ.eq hcd.symm hab.symm)
  have hdc : d ≠ c := hcd.ne.symm
  have hd : d ∈ X := hQ.mem_right hcd
  set T : Finset V := {a, b, c, d}
  -- the switched pairing
  let Q' : SimpleGraph V :=
    { Adj := fun x y => (Q.Adj x y ∧ x ∉ T) ∨ (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨
        (x = b ∧ y = d) ∨ (x = d ∧ y = b)
      symm := ⟨fun x y h => by
        rcases h with ⟨hxy, hx⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; refine ⟨hxy.symm, fun hy => hx ?_⟩
          simp only [T, mem_insert, mem_singleton] at hy ⊢
          rcases hy with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl (hQ.eq hab hxy.symm).symm)
          · exact Or.inl (hQ.eq hab.symm hxy.symm).symm
          · exact Or.inr (Or.inr (Or.inr (hQ.eq hcd hxy.symm).symm))
          · exact Or.inr (Or.inr (Or.inl (hQ.eq hcd.symm hxy.symm).symm))
        all_goals simp⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨hxy, -⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hxy.ne rfl
        · exact hca h.symm
        · exact hca h
        · exact hdb h.symm
        · exact hdb h⟩ }
  have hQ' : IsPairingOn X Q' := by
    constructor
    · rintro x y (⟨hxy, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)
      · exact hQ.supp _ _ hxy
      all_goals assumption
    · intro x hx
      by_cases hxT : x ∈ T
      · simp only [T, mem_insert, mem_singleton] at hxT
        rcases hxT with rfl | rfl | rfl | rfl
        · refine ⟨c, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
          rintro y (⟨-, hx⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
          · simp [T] at hx
          · rfl
          · exact absurd h.symm hca
          · exact absurd h hab.ne
          · exact absurd h.symm hda
        · refine ⟨d, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), ?_⟩
          rintro y (⟨-, hx⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩)
          · simp [T] at hx
          · exact absurd h.symm hab.ne
          · exact absurd h.symm hcb
          · rfl
          · exact absurd h.symm hdb
        · refine ⟨a, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
          rintro y (⟨-, hx⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩)
          · simp [T] at hx
          · exact absurd h hca
          · rfl
          · exact absurd h hcb
          · exact absurd h.symm hdc
        · refine ⟨b, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), ?_⟩
          rintro y (⟨-, hx⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩)
          · simp [T] at hx
          · exact absurd h hda
          · exact absurd h hdc
          · exact absurd h hdb
          · rfl
      · obtain ⟨y, hy, hyu⟩ := hQ.unique x hx
        refine ⟨y, Or.inl ⟨hy, hxT⟩, ?_⟩
        rintro z (⟨hz, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)
        · exact hyu z hz
        all_goals simp [T] at hxT
  -- fewer forbidden pairs
  have hsub : (Q' ⊓ Bl).edgeFinset ⊂ (Q ⊓ Bl).edgeFinset := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | h x y =>
      rw [mem_edgeFinset, mem_edgeSet] at he ⊢
      obtain ⟨hxy, hbxy⟩ := he
      refine ⟨?_, hbxy⟩
      rcases hxy with ⟨hxy, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · exact absurd (hBl _ _ _ hbl hbxy) hcb.symm
      · exact absurd (hBl _ _ _ hbl hbxy.symm) hcb.symm
      · exact absurd (hBl _ _ _ hbl.symm hbxy) hda.symm
      · exact absurd (hBl _ _ _ hbl.symm hbxy.symm) hda.symm
    · intro heq
      have : s(a, b) ∈ (Q ⊓ Bl).edgeFinset := by
        rw [mem_edgeFinset, mem_edgeSet]; exact ⟨hab, hbl⟩
      rw [← heq, mem_edgeFinset, mem_edgeSet] at this
      rcases this.1 with ⟨-, hx⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · simp [T] at hx
      · exact hcb h.symm
      · exact hca h.symm
      · exact hab.ne h
      · exact hda h.symm
  have h1 := hmin Q' (by simp [S, hQ'])
  have h2 := card_lt_card hsub
  exact (not_lt.mpr h1) (by convert h2 using 2; ext e; simp [mem_edgeFinset])

/-! ## The temporary pairing of a leaf -/

/-- **Temporary pairing** (l. 186–200). On at least four ports, given a matching
`Bl` of blockers and a matching `Pl` of planted pairs inside `B`, disjoint from
the blockers, there is a pairing `J` of `B` avoiding the blockers that
contains every planted pair except possibly one. -/
lemma exists_J (B : Finset V) (hBe : Even B.card) (hB4 : 4 ≤ B.card) (Bl Pl : SimpleGraph V)
    (hBl : IsMatchingGraph Bl) (hPl : IsMatchingGraph Pl) (hPlB : ∀ x y, Pl.Adj x y → x ∈ B)
    (hPlBl : ∀ x y, Pl.Adj x y → ¬ Bl.Adj x y) :
    ∃ J, IsPairingOn B J ∧ (∀ x y, J.Adj x y → ¬ Bl.Adj x y) ∧
      ∃ e₀ : Sym2 V, ∀ x y, Pl.Adj x y → ¬ J.Adj x y → s(x, y) = e₀ := by
  classical
  set Cov := B.filter fun x => ∃ y, Pl.Adj x y
  set Fr := B.filter fun x => ¬ ∃ y, Pl.Adj x y
  have hPlCov : IsPairingOn Cov Pl := by
    constructor
    · intro x y h; exact mem_filter.mpr ⟨hPlB _ _ h, y, h⟩
    · intro x hx
      obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
      exact ⟨y, hy, fun z hz => hPl _ _ _ hz hy⟩
  have hsplit := card_filter_add_card_filter_not (s := B) (fun x => ∃ y, Pl.Adj x y)
  have hCov := hPlCov.even_card
  have hFr : Even Fr.card := by
    rcases hBe with ⟨r, hr⟩; rcases hCov with ⟨t, ht⟩
    exact ⟨r - t, by simp only [Cov, Fr] at *; omega⟩
  have hdisj : Disjoint Cov Fr := disjoint_filter_filter_not _ _ _
  have hunion : Cov ∪ Fr = B := filter_union_filter_not_eq _ _
  -- can the free ports be paired avoiding the blockers?
  by_cases hgood : Fr.card ≠ 2 ∨ ∀ x ∈ Fr, ∀ y ∈ Fr, ¬ Bl.Adj x y
  · obtain ⟨Q, hQ, hQa⟩ : ∃ Q, IsPairingOn Fr Q ∧ ∀ x y, Q.Adj x y → ¬ Bl.Adj x y := by
      rcases hgood with h2 | hok
      · rcases hFr with ⟨r, hr⟩
        by_cases h0 : Fr.card = 0
        · rw [card_eq_zero] at h0
          exact ⟨⊥, ⟨fun _ _ h => h.elim, fun x hx => by rw [h0] at hx; simp at hx⟩,
            fun _ _ h => h.elim⟩
        · exact exists_pairing_avoiding Fr ⟨r, hr⟩ (by omega) Bl hBl
      · obtain ⟨Q, hQ⟩ := exists_pairingOn Fr hFr
        exact ⟨Q, hQ, fun x y h => hok x (hQ.supp _ _ h) y (hQ.mem_right h)⟩
    obtain ⟨z, -⟩ : B.Nonempty := card_pos.mp (by omega)
    refine ⟨Pl ⊔ Q, ?_, ?_, s(z, z), ?_⟩
    · have := hPlCov.sup hQ hdisj; rwa [hunion] at this
    · rintro x y (h | h)
      · exact hPlBl x y h
      · exact hQa x y h
    · intro x y h hn; exact absurd (Or.inl h) hn
  · push Not at hgood
    obtain ⟨hF2, x, hx, y, hy, hxy⟩ := hgood
    have hxyne : x ≠ y := hxy.ne
    have hFr2 : Fr = {x, y} := by
      symm; apply eq_of_subset_of_card_le
      · intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
      · rw [hF2, card_pair hxyne]
    have hCov2 : 2 ≤ Cov.card := by simp only [Cov, Fr] at *; omega
    obtain ⟨u, hu⟩ : Cov.Nonempty := card_pos.mp (by omega)
    obtain ⟨v, huv⟩ := hPlCov.exists hu
    have hv : v ∈ Cov := hPlCov.mem_right huv
    have huvne : u ≠ v := huv.ne
    -- remove the planted pair `uv`
    let Pl₀ : SimpleGraph V :=
      { Adj := fun a b => Pl.Adj a b ∧ s(a, b) ≠ s(u, v)
        symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
        loopless := ⟨fun a h => h.1.ne rfl⟩ }
    have hPl₀ : IsPairingOn (Cov \ {u, v}) Pl₀ := by
      constructor
      · rintro a b ⟨hab, hne⟩
        refine mem_sdiff.mpr ⟨hPlCov.supp _ _ hab, ?_⟩
        simp only [mem_insert, mem_singleton, not_or]
        constructor
        · rintro rfl; exact hne (by rw [hPl _ _ _ hab huv])
        · rintro rfl; exact hne (by rw [hPl _ _ _ hab huv.symm, Sym2.eq_swap])
      · intro a ha
        obtain ⟨haC, hauv⟩ := mem_sdiff.mp ha
        simp only [mem_insert, mem_singleton, not_or] at hauv
        obtain ⟨m, hm, hmu⟩ := hPlCov.unique a haC
        refine ⟨m, ⟨hm, ?_⟩, fun z hz => hmu z hz.1⟩
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hauv.1 h1
        · exact hauv.2 h1
    set X : Finset V := Fr ∪ {u, v}
    have hFX : Disjoint Fr {u, v} := by
      rw [Finset.disjoint_left]; intro w hw hw'
      simp only [mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact Finset.disjoint_left.mp hdisj hu hw
      · exact Finset.disjoint_left.mp hdisj hv hw
    have hX4 : X.card = 4 := by
      rw [card_union_of_disjoint hFX, hF2, card_pair huvne]
    obtain ⟨Q, hQ, hQa⟩ := exists_pairing_avoiding X ⟨2, by omega⟩ (by omega) Bl hBl
    have hdisj' : Disjoint (Cov \ {u, v}) X := by
      rw [Finset.disjoint_left]; intro w hw hwX
      obtain ⟨hwC, hwuv⟩ := mem_sdiff.mp hw
      rcases mem_union.mp hwX with h | h
      · exact Finset.disjoint_left.mp hdisj hwC h
      · exact hwuv h
    have hBeq : (Cov \ {u, v}) ∪ X = B := by
      rw [← hunion]; ext w
      simp only [X, mem_union, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ((⟨h, -⟩) | h | h | h)
        · exact Or.inl h
        · exact Or.inr h
        · subst h; exact Or.inl hu
        · subst h; exact Or.inl hv
      · rintro (h | h)
        · by_cases hw : w = u ∨ w = v
          · rcases hw with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · exact Or.inl ⟨h, hw⟩
        · exact Or.inr (Or.inl h)
    refine ⟨Pl₀ ⊔ Q, ?_, ?_, s(u, v), ?_⟩
    · have := hPl₀.sup hQ hdisj'; rwa [hBeq] at this
    · rintro a b (h | h)
      · exact hPlBl a b h.1
      · exact hQa a b h
    · intro a b hab hn
      by_contra hne
      exact hn (Or.inl ⟨hab, hne⟩)

end X1362
