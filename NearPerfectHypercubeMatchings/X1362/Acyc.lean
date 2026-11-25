import X1362.PF2

/-!
# Acyclicity from a potential

`X1362-proof.md` l. 3083–3088. In the union of two matchings `M ⊔ J` with
`J` edges oriented from one colour to the other, suppose the potential `f`
strictly decreases along every `J` edge between internal vertices (matched by
both), and is constant on `M` edges between internal vertices. Then
`M ⊔ J` is acyclic (**`acyclic_of_potential`**): every vertex of a cycle is
internal with both its mates on the cycle, and a vertex of minimal
potential on the cycle has a smaller neighbour two steps away.
-/

namespace X1362

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Internal: matched by both. -/
def Intl (M J : SimpleGraph V) (v : V) : Prop := (∃ y, M.Adj v y) ∧ ∃ y, J.Adj v y

/-- **Acyclicity from a potential.** -/
theorem acyclic_of_potential {M J : SimpleGraph V} (hM : IsMatchingGraph M) (hJ : IsMatchingGraph J)
    (col : V → Bool) (f : V → ℝ)
    (hcolM : ∀ x y, M.Adj x y → col x ≠ col y)
    (hJf : ∀ x y, J.Adj x y → col x = true → Intl M J x → Intl M J y → f y < f x)
    (hMf : ∀ x y, M.Adj x y → Intl M J x → Intl M J y → f x = f y) :
    (M ⊔ J).IsAcyclic := by
  classical
  intro u c hc
  set S := c.support.toFinset
  have hS : S.Nonempty := ⟨u, by simp [S]⟩
  -- each vertex of the cycle has an `M` mate and a `J` mate on the cycle
  have hnb : ∀ v ∈ S, (∃ y ∈ S, M.Adj v y) ∧ (∃ y ∈ S, J.Adj v y) := by
    intro v hv
    have hv' : v ∈ c.support := by simpa [S] using hv
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hv'
    obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp h2
    have ha : c.toSubgraph.Adj v a := by
      have : a ∈ c.toSubgraph.neighborSet v := by rw [hset]; simp
      exact this
    have hb : c.toSubgraph.Adj v b := by
      have : b ∈ c.toSubgraph.neighborSet v := by rw [hset]; simp
      exact this
    have haS : a ∈ S := by simpa [S] using c.mem_support_of_adj_toSubgraph ha.symm
    have hbS : b ∈ S := by simpa [S] using c.mem_support_of_adj_toSubgraph hb.symm
    have ga := ha.adj_sub
    have gb := hb.adj_sub
    rcases ga with ga | ga <;> rcases gb with gb | gb
    · exact absurd (hM _ _ _ ga gb) hab
    · exact ⟨⟨a, haS, ga⟩, ⟨b, hbS, gb⟩⟩
    · exact ⟨⟨b, hbS, gb⟩, ⟨a, haS, ga⟩⟩
    · exact absurd (hJ _ _ _ ga gb) hab
  have hint : ∀ v ∈ S, Intl M J v := fun v hv =>
    ⟨(hnb v hv).1.elim fun y h => ⟨y, h.2⟩, (hnb v hv).2.elim fun y h => ⟨y, h.2⟩⟩
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image f hS
  obtain ⟨⟨z, hzS, hvz⟩, ⟨w, hwS, hvw⟩⟩ := hnb v hv
  cases hcv : col v
  · -- `v` on the `false` side: go along `M` to `z`, then along `J` from `z`
    have hz : col z = true := by
      have := hcolM v z hvz; rw [hcv] at this; simpa using this
    obtain ⟨y, hyS, hzy⟩ := (hnb z hzS).2
    have h1 := hJf z y hzy hz (hint z hzS) (hint y hyS)
    have h2 := hMf v z hvz (hint v hv) (hint z hzS)
    have := hmin y hyS
    linarith
  · -- `v` on the `true` side: its `J` mate is smaller
    have := hJf v w hvw hcv (hint v hv) (hint w hwS)
    have := hmin w hwS
    linarith

end X1362
