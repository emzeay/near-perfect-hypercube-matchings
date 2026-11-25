import X1362.CommonTag

/-!
# Two roots on a matching

`tree-splice.md` l. 34–40. Adding two disjoint edges `u v`, `x y` (neither a
pair of `P`) to a matching `P` creates a cycle only if `P` pairs `u, v` with
`x, y`, i.e. the second edge joins the two mates of the first edge's ends.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Two roots on a matching.** -/
theorem isAcyclic_two_roots {P : SimpleGraph V} (hP : IsMatchingGraph P) {u v x y : V}
    (huv : u ≠ v) (hxy : x ≠ y) (hd : u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y)
    (hfu : ¬ P.Adj u v) (hfx : ¬ P.Adj x y)
    (hno : ¬ (P.Adj u x ∧ P.Adj v y)) (hno' : ¬ (P.Adj u y ∧ P.Adj v x)) :
    (P ⊔ pairGraph u v ⊔ pairGraph x y).IsAcyclic := by
  classical
  set G := P ⊔ pairGraph u v ⊔ pairGraph x y
  rw [isAcyclic_iff_forall_not_isCycle]
  intro w c hc
  -- the neighbours of a vertex in `G`
  have hpg : ∀ {a b z t : V}, (pairGraph a b).Adj z t → (z = a ∧ t = b) ∨ (z = b ∧ t = a) := by
    intro a b z t h; rw [pairGraph_adj, Sym2.eq_iff] at h; exact h.1
  have hnbr : ∀ z t, G.Adj z t → P.Adj z t ∨ (z = u ∧ t = v) ∨ (z = v ∧ t = u) ∨
      (z = x ∧ t = y) ∨ (z = y ∧ t = x) := by
    rintro z t ((h | h) | h)
    · exact Or.inl h
    · rcases hpg h with h | h; exacts [Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h))]
    · rcases hpg h with h | h
      exacts [Or.inr (Or.inr (Or.inr (Or.inl h))), Or.inr (Or.inr (Or.inr (Or.inr h)))]
  -- in the cycle, each vertex has two distinct neighbours
  have htwo : ∀ z ∈ c.support, ∃ t₁ t₂, t₁ ≠ t₂ ∧ G.Adj z t₁ ∧ G.Adj z t₂ ∧
      t₁ ∈ c.support ∧ t₂ ∈ c.support := by
    intro z hz
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hz
    obtain ⟨t₁, t₂, hne, hset⟩ := Set.ncard_eq_two.mp h2
    have h1 : t₁ ∈ c.toSubgraph.neighborSet z := by rw [hset]; simp
    have h2' : t₂ ∈ c.toSubgraph.neighborSet z := by rw [hset]; simp
    have hs : ∀ t ∈ c.toSubgraph.neighborSet z, t ∈ c.support := by
      intro t ht
      have := c.toSubgraph.edge_vert (c.toSubgraph.adj_symm ht)
      rwa [Walk.verts_toSubgraph] at this
    exact ⟨t₁, t₂, hne, c.toSubgraph.adj_sub h1, c.toSubgraph.adj_sub h2', hs _ h1, hs _ h2'⟩
  -- a vertex outside the roots has at most one neighbour
  have hroot : ∀ z ∈ c.support, z = u ∨ z = v ∨ z = x ∨ z = y := by
    intro z hz
    obtain ⟨t₁, t₂, hne, h1, h2, -, -⟩ := htwo z hz
    by_contra hz'
    push Not at hz'
    obtain ⟨n1, n2, n3, n4⟩ := hz'
    have e1 : P.Adj z t₁ := by
      rcases hnbr _ _ h1 with h | h | h | h | h <;> [exact h; exact absurd h.1 n1;
        exact absurd h.1 n2; exact absurd h.1 n3; exact absurd h.1 n4]
    have e2 : P.Adj z t₂ := by
      rcases hnbr _ _ h2 with h | h | h | h | h <;> [exact h; exact absurd h.1 n1;
        exact absurd h.1 n2; exact absurd h.1 n3; exact absurd h.1 n4]
    exact hne (hP _ _ _ e1 e2)
  -- the mate of a root in the cycle lies among the other root's ends
  have hmate : ∀ z ∈ c.support, ∀ z' : V, (∀ t, G.Adj z t → P.Adj z t ∨ t = z') →
      ∃ t, P.Adj z t ∧ t ∈ c.support := by
    intro z hz z' hz'
    obtain ⟨t₁, t₂, hne, h1, h2, s1, s2⟩ := htwo z hz
    rcases hz' _ h1 with e1 | e1
    · exact ⟨t₁, e1, s1⟩
    · rcases hz' _ h2 with e2 | e2
      · exact ⟨t₂, e2, s2⟩
      · exact absurd (e1.trans e2.symm) hne
  -- neighbour descriptions at the four roots
  have nu : ∀ t, G.Adj u t → P.Adj u t ∨ t = v := by
    intro t h; rcases hnbr _ _ h with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h.2
    · exact absurd h.1 huv
    · exact absurd h.1 hd.1
    · exact absurd h.1 hd.2.1
  have nv : ∀ t, G.Adj v t → P.Adj v t ∨ t = u := by
    intro t h; rcases hnbr _ _ h with h | h | h | h | h
    · exact Or.inl h
    · exact absurd h.1.symm huv
    · exact Or.inr h.2
    · exact absurd h.1 hd.2.2.1
    · exact absurd h.1 hd.2.2.2
  have nx : ∀ t, G.Adj x t → P.Adj x t ∨ t = y := by
    intro t h; rcases hnbr _ _ h with h | h | h | h | h
    · exact Or.inl h
    · exact absurd h.1.symm hd.1
    · exact absurd h.1.symm hd.2.2.1
    · exact Or.inr h.2
    · exact absurd h.1 hxy
  have ny : ∀ t, G.Adj y t → P.Adj y t ∨ t = x := by
    intro t h; rcases hnbr _ _ h with h | h | h | h | h
    · exact Or.inl h
    · exact absurd h.1.symm hd.2.1
    · exact absurd h.1.symm hd.2.2.2
    · exact absurd h.1.symm hxy
    · exact Or.inr h.2
  -- every root in the cycle has its mate in the cycle, among the other pair
  have mu : u ∈ c.support → ∃ t, P.Adj u t ∧ (t = x ∨ t = y) := by
    intro hu
    obtain ⟨t, ht, hts⟩ := hmate u hu v nu
    rcases hroot t hts with rfl | rfl | rfl | rfl
    · exact absurd ht (P.irrefl)
    · exact absurd ht hfu
    · exact ⟨_, ht, Or.inl rfl⟩
    · exact ⟨_, ht, Or.inr rfl⟩
  have mv : v ∈ c.support → ∃ t, P.Adj v t ∧ (t = x ∨ t = y) := by
    intro hv
    obtain ⟨t, ht, hts⟩ := hmate v hv u nv
    rcases hroot t hts with rfl | rfl | rfl | rfl
    · exact absurd ht.symm hfu
    · exact absurd ht (P.irrefl)
    · exact ⟨_, ht, Or.inl rfl⟩
    · exact ⟨_, ht, Or.inr rfl⟩
  -- the cycle contains `u` and `v`
  have huv_in : u ∈ c.support ∧ v ∈ c.support := by
    obtain ⟨z, hz⟩ : ∃ z, z ∈ c.support := ⟨w, c.start_mem_support⟩
    -- from any root in the cycle we reach `u` or `v` and then both
    have both_u : u ∈ c.support → v ∈ c.support := by
      intro hu
      obtain ⟨t₁, t₂, hne, h1, h2, s1, s2⟩ := htwo u hu
      rcases nu _ h1 with e1 | e1 <;> rcases nu _ h2 with e2 | e2
      · exact absurd (hP _ _ _ e1 e2) hne
      · exact e2 ▸ s2
      · exact e1 ▸ s1
      · exact absurd (e1.trans e2.symm) hne
    have both_v : v ∈ c.support → u ∈ c.support := by
      intro hv
      obtain ⟨t₁, t₂, hne, h1, h2, s1, s2⟩ := htwo v hv
      rcases nv _ h1 with e1 | e1 <;> rcases nv _ h2 with e2 | e2
      · exact absurd (hP _ _ _ e1 e2) hne
      · exact e2 ▸ s2
      · exact e1 ▸ s1
      · exact absurd (e1.trans e2.symm) hne
    have from_x : x ∈ c.support → u ∈ c.support ∨ v ∈ c.support := by
      intro hx
      obtain ⟨t, ht, hts⟩ := hmate x hx y nx
      rcases hroot t hts with rfl | rfl | rfl | rfl
      · exact Or.inl hts
      · exact Or.inr hts
      · exact absurd ht (P.irrefl)
      · exact absurd ht hfx
    have from_y : y ∈ c.support → u ∈ c.support ∨ v ∈ c.support := by
      intro hy
      obtain ⟨t, ht, hts⟩ := hmate y hy x ny
      rcases hroot t hts with rfl | rfl | rfl | rfl
      · exact Or.inl hts
      · exact Or.inr hts
      · exact absurd ht.symm hfx
      · exact absurd ht (P.irrefl)
    have huv' : u ∈ c.support ∨ v ∈ c.support := by
      rcases hroot z hz with rfl | rfl | rfl | rfl
      · exact Or.inl hz
      · exact Or.inr hz
      · exact from_x hz
      · exact from_y hz
    rcases huv' with h | h
    · exact ⟨h, both_u h⟩
    · exact ⟨both_v h, h⟩
  obtain ⟨tu, htu, htu'⟩ := mu huv_in.1
  obtain ⟨tv, htv, htv'⟩ := mv huv_in.2
  have hne : tu ≠ tv := by
    intro h; subst h; exact huv (hP _ _ _ htu.symm htv.symm)
  rcases htu' with rfl | rfl <;> rcases htv' with rfl | rfl
  · exact hne rfl
  · exact hno ⟨htu, htv⟩
  · exact hno' ⟨htu, htv⟩
  · exact hne rfl

end X1362
