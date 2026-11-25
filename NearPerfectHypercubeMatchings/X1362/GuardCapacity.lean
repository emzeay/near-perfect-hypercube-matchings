import X1362.GuardSelect

/-!
# Guards give acyclic capacity

`guarded-pure-deletions.md` l. 186–193. Form the union of a pairing and `k`
disjoint guards, none of which is a pair. Every cycle uses at least two
guards. Omitting one guard per cycle leaves an acyclic selection of at least
`k/2` guards.

**Proof used here.** Take a maximal acyclic sub-selection `S`. A guard
`g = uv` left out closes a path of `P ∪ S` from `u` to `v`. The `P`-mate of
`u` then carries an edge of `S`. Distinct omitted guards give distinct such
edges, because a path component has only two leaves.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degrees in the union of two matchings. -/
lemma degree_sup_le_two {P S : SimpleGraph V} [DecidableRel P.Adj] [DecidableRel S.Adj]
    (hP : IsMatchingGraph P) (hS : IsMatchingGraph S) (x : V) :
    (P ⊔ S).degree x ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have : (P ⊔ S).neighborFinset x ⊆ (univ.filter fun y => P.Adj x y) ∪
      (univ.filter fun y => S.Adj x y) := by
    intro y hy
    rcases (mem_neighborFinset _ _ _).mp hy with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  refine (card_le_card this).trans ((card_union_le _ _).trans ?_)
  have h1 : (univ.filter fun y => P.Adj x y).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    hP _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have h2 : (univ.filter fun y => S.Adj x y).card ≤ 1 := card_le_one.mpr fun a ha b hb =>
    hS _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
  omega

open Classical in
/-- **Guards give acyclic capacity.** A matching `Gd` of guards, disjoint
from a matching `P` and with every guard end paired by `P`, contains an
acyclic selection of at least half of its edges. -/
theorem guard_capacity {P Gd : SimpleGraph V} (hP : IsMatchingGraph P) (hG : IsMatchingGraph Gd)
    (hd : Disjoint P Gd) (hmate : ∀ x y, Gd.Adj x y → ∃ z, P.Adj x z) :
    ∃ T ⊆ Gd.edgeFinset, (P ⊔ fromEdgeSet (T : Set (Sym2 V))).IsAcyclic ∧
      Gd.edgeFinset.card ≤ 2 * T.card := by
  classical
  set 𝒯 := Gd.edgeFinset.powerset.filter fun T : Finset (Sym2 V) =>
    (P ⊔ fromEdgeSet (T : Set (Sym2 V))).IsAcyclic
  have h0 : ∅ ∈ 𝒯 := mem_filter.mpr ⟨empty_mem_powerset _, by
    simpa using isAcyclic_of_matching hP⟩
  obtain ⟨T, hT𝒯, hmax⟩ := 𝒯.exists_max_image card ⟨∅, h0⟩
  obtain ⟨hTsub, hTac⟩ := mem_filter.mp hT𝒯
  have hTsub' : T ⊆ Gd.edgeFinset := mem_powerset.mp hTsub
  set S := fromEdgeSet (T : Set (Sym2 V))
  set K := P ⊔ S
  have hSadj : ∀ x y, S.Adj x y → s(x, y) ∈ T := fun x y h => (fromEdgeSet_adj _).mp h |>.1
  have hSG : ∀ x y, S.Adj x y → Gd.Adj x y := by
    intro x y h
    have := hTsub' (hSadj x y h); rwa [mem_edgeFinset, mem_edgeSet] at this
  have hSm : IsMatchingGraph S := fun x y z h1 h2 => hG x y z (hSG _ _ h1) (hSG _ _ h2)
  -- an omitted guard closes a path
  have hreach : ∀ u v, Gd.Adj u v → s(u, v) ∉ T → K.Reachable u v := by
    intro u v huv hT
    by_contra hr
    have hac := hTac.sup_edge_of_not_reachable hr
    have heq : K ⊔ edge u v = P ⊔ fromEdgeSet ((insert (s(u, v)) T : Finset _) : Set (Sym2 V)) := by
      ext x y
      simp only [K, S, sup_adj, fromEdgeSet_adj, edge_adj, coe_insert, Set.mem_insert_iff,
        mem_coe]
      constructor
      · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨Or.inr h1, h2⟩
        · refine Or.inr ⟨Or.inl ?_, h2⟩
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
      · rintro (h | ⟨h1 | h1, h2⟩)
        · exact Or.inl (Or.inl h)
        · refine Or.inr ⟨?_, h2⟩
          rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
    rw [heq] at hac
    have hmem : insert (s(u, v)) T ∈ 𝒯 := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ?_ hTsub'), hac⟩
      rw [mem_edgeFinset]; exact huv
    have := hmax _ hmem
    rw [card_insert_of_notMem hT] at this; omega
  -- the ends of an omitted guard are leaves
  have hleafnbr : ∀ u v, Gd.Adj u v → s(u, v) ∉ T → ∀ y, K.Adj u y → P.Adj u y := by
    intro u v huv hT y hy
    rcases hy with h | h
    · exact h
    · exfalso
      have := hG _ _ _ (hSG _ _ h) huv
      subst this; exact hT (hSadj _ _ h)
  -- the mate of an omitted guard's end carries an edge of `S`
  have hmateS : ∀ u v a, Gd.Adj u v → s(u, v) ∉ T → P.Adj u a → ∃ w, S.Adj a w := by
    intro u v a huv hT hua
    by_contra hno; push Not at hno
    have hcl : ∀ x ∈ ({u, a} : Set V), ∀ y, K.Adj x y → y ∈ ({u, a} : Set V) := by
      rintro x (rfl | rfl) y hy
      · exact Or.inr (hP _ _ _ (hleafnbr x v huv hT y hy) hua)
      · rcases hy with h | h
        · exact Or.inl (hP _ _ _ h hua.symm)
        · exact absurd h (hno y)
    have hv := reach_closed hcl (Or.inl rfl) (hreach u v huv hT)
    rcases hv with h | h
    · exact huv.ne h.symm
    · subst h; exact (disjoint_iff_inf_le.mp hd) ⟨hua, huv⟩
  -- every vertex of a component of `K` through a guard end has degree one or two
  have hclosed : ∀ x ∈ {x : V | ∃ z, P.Adj x z}, ∀ y, K.Adj x y → y ∈ {x : V | ∃ z, P.Adj x z} := by
    rintro x ⟨z, hz⟩ y (h | h)
    · exact ⟨x, h.symm⟩
    · exact hmate y x (hSG _ _ h).symm
  have hdeg12 : ∀ u, (∃ z, P.Adj u z) → ∀ w ∈ (K.connectedComponentMk u).supp,
      K.degree w = 1 ∨ K.degree w = 2 := by
    intro u hu w hw
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw
    obtain ⟨z, hz⟩ := reach_closed hclosed hu hw.symm
    have h1 : 0 < K.degree w := (K.degree_pos_iff_exists_adj w).mpr ⟨z, Or.inl hz⟩
    have h2 : K.degree w ≤ 2 := by convert degree_sup_le_two hP hSm w using 2
    omega
  have hdeg1 : ∀ u v, Gd.Adj u v → s(u, v) ∉ T → K.degree u = 1 := by
    intro u v huv hT
    obtain ⟨a, ha⟩ := hmate u v huv
    rw [← card_neighborFinset_eq_degree, card_eq_one]
    refine ⟨a, ?_⟩
    ext y; simp only [mem_neighborFinset, mem_singleton]
    exact ⟨fun h => hP _ _ _ (hleafnbr u v huv hT y h) ha, fun h => h ▸ Or.inl ha⟩
  -- the injection
  set Om := Gd.edgeFinset \ T
  have hOm : ∀ g ∈ Om, Gd.Adj g.out.1 g.out.2 ∧ s(g.out.1, g.out.2) ∉ T := by
    intro g hg
    have he := Sym2.mk_fst_out_snd_out g
    obtain ⟨hg1, hg2⟩ := mem_sdiff.mp hg
    rw [← he] at hg1 hg2
    exact ⟨by rwa [mem_edgeFinset, mem_edgeSet] at hg1, hg2⟩
  have hsplit : Om.card + T.card = Gd.edgeFinset.card := card_sdiff_add_card_eq_card hTsub'
  rcases Om.eq_empty_or_nonempty with hOm0 | ⟨g0, -⟩
  · rw [hOm0, card_empty] at hsplit; exact ⟨T, hTsub', hTac, by omega⟩
  haveI : Nonempty V := ⟨g0.out.1⟩
  choose! am ham using fun g (hg : g ∈ Om) => hmate _ _ (hOm g hg).1
  choose! wm hwm using fun g (hg : g ∈ Om) => hmateS _ _ _ (hOm g hg).1 (hOm g hg).2 (ham g hg)
  have hmaps : ∀ g ∈ Om, s(am g, wm g) ∈ T := fun g hg => hSadj _ _ (hwm g hg)
  have hinj : Set.InjOn (fun g => s(am g, wm g)) (Om : Set (Sym2 V)) := by
    intro g hg g' hg' heq
    have hg₀ := mem_coe.mp hg; have hg₀' := mem_coe.mp hg'
    obtain ⟨huv, hT⟩ := hOm g hg₀
    obtain ⟨htv, hT'⟩ := hOm g' hg₀'
    set u := g.out.1; set v := g.out.2; set t := g'.out.1; set s' := g'.out.2
    have hgg : g = s(u, v) := (Sym2.mk_fst_out_snd_out g).symm
    have hgg' : g' = s(t, s') := (Sym2.mk_fst_out_snd_out g').symm
    have hua := ham g hg₀
    have htb := ham g' hg₀'
    simp only at heq
    by_cases hab : am g = am g'
    · have hut : u = t := hP _ _ _ hua.symm (hab ▸ htb.symm)
      have hvs : v = s' := hG _ _ _ huv (hut ▸ htv)
      rw [hgg, hgg', hut, hvs]
    · -- `am g` and `am g'` are the two ends of an edge of `S`
      have hS' : S.Adj (am g) (am g') := by
        rcases Sym2.eq_iff.mp heq with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact absurd h1 hab
        · rw [← h2]; exact hwm g hg₀
      -- three leaves in one component
      set c := K.connectedComponentMk u
      have hreach_t : K.Reachable u t :=
        (Adj.reachable (Or.inl hua)).trans ((Adj.reachable (Or.inr hS')).trans
          (Adj.reachable (Or.inl htb.symm)))
      have hreach_v : K.Reachable u v := hreach u v huv hT
      have hleaf : ∀ x, K.Reachable u x → K.degree x = 1 →
          x ∈ c.supp.toFinset.filter fun w => K.degree w = 1 := by
        intro x hx hdx
        exact mem_filter.mpr ⟨by simpa [c, ConnectedComponent.eq] using hx.symm, hdx⟩
      have hTv : s(v, u) ∉ T := by rwa [Sym2.eq_swap]
      have hu1 := hleaf u (Reachable.refl _) (hdeg1 u v huv hT)
      have hv1 := hleaf v hreach_v (hdeg1 v u huv.symm hTv)
      have ht1 := hleaf t hreach_t (hdeg1 t s' htv hT')
      rcases component_leaves K c (hdeg12 u ⟨_, hua⟩) with h0 | h2
      · rw [card_eq_zero] at h0; rw [h0] at hu1; simp at hu1
      · obtain ⟨p, q, hpq, hS2⟩ := card_eq_two.mp h2
        rw [hS2] at hu1 hv1 ht1
        simp only [mem_insert, mem_singleton] at hu1 hv1 ht1
        have huv' : u ≠ v := huv.ne
        have htuv : t = u ∨ t = v := by
          rcases hu1 with h1 | h1 <;> rcases hv1 with h2 | h2 <;> rcases ht1 with h3 | h3
          · exact Or.inl (h3.trans h1.symm)
          · exact absurd (h1.trans h2.symm) huv'
          · exact Or.inl (h3.trans h1.symm)
          · exact Or.inr (h3.trans h2.symm)
          · exact Or.inr (h3.trans h2.symm)
          · exact Or.inl (h3.trans h1.symm)
          · exact absurd (h1.trans h2.symm) huv'
          · exact Or.inl (h3.trans h1.symm)
        rcases htuv with h | h
        · have htb' : P.Adj u (am g') := by rw [← h]; exact htb
          exact absurd (hP _ _ _ hua htb') hab
        · have htv' : Gd.Adj v s' := by rw [← h]; exact htv
          have : s' = u := hG _ _ _ htv' huv.symm
          rw [hgg, hgg', this, h, Sym2.eq_swap]
  have hcount : Om.card ≤ T.card := card_le_card_of_injOn _ (fun g hg => mem_coe.mpr
    (hmaps g (mem_coe.mp hg))) hinj
  exact ⟨T, hTsub', hTac, by omega⟩

end X1362
