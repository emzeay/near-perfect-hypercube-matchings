import X1362.SurvD2

/-!
# Survivor assembly: translations into the `SurvReady` form

Small facts used by the master theorem: every label is matched by `M` or by
the actual `J` (`cover_of_sat`); the reserve count over `Q_n` equals the box
count (`card_res_cube`); the exact slab balance of `survivor_forest` in the
`psg`/`exposedBy` form (`slab_bal_psg`); the reserve is exposed
(`res_exposed`); the sampled exposure of an active covered label is
unmatchedness by the sampled `J` (`exF_active`).
-/

namespace X1362

open Finset

variable {n : ℕ}

/-- **Every label is matched by `M` or by `J`.** -/
lemma cover_of_sat {M : (cubeGraph n).Subgraph} (hM : IsMaximalMatching M) {J : SimpleGraph (Cube n)}
    (hsat : ∀ h ∈ holes M, ∃ u, J.Adj h u) (v : Cube n) :
    (∃ y, M.spanningCoe.Adj v y) ∨ ∃ y, J.Adj v y := by
  by_cases hv : v ∈ holes M
  · exact Or.inr (hsat v hv)
  · left
    have : v ∈ M.verts := by simpa using hv
    obtain ⟨w, hw, -⟩ := hM.1 this
    exact ⟨w, by simpa using hw⟩

open Classical in
/-- **The reserve count on the cube.** -/
lemma card_res_cube (Ob : Finset (Fin n)) (F : Finset (Cube Ob.card)) :
    (univ.filter fun u : Cube n => (splitO Ob u).1 ∈ F).card =
      (univ.filter fun q : Cube Ob.card × Cube (n - Ob.card) => q.1 ∈ F).card := by
  apply card_bij (fun u _ => splitO Ob u)
  · intro u hu; exact Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_filter.mp hu).2⟩
  · intro a _ b _ h; exact (splitO Ob).injective h
  · intro q hq
    exact ⟨(splitO Ob).symm q, Finset.mem_filter.mpr ⟨mem_univ _, by simpa using (Finset.mem_filter.mp hq).2⟩,
      by simp⟩

variable {d : ℕ}

open Classical in
/-- **The slab balance in the `SurvReady` form.** -/
lemma slab_bal_psg (j : Fin (d + 1)) (M' J'' : SimpleGraph (Cube (d + 1))) (s : Bool)
    (h : ∑ x ∈ slabC j s, cs j x * exI M' J'' x = 0) :
    ∑ v ∈ univ.filter (fun v : Cube (d + 1) => v j = s),
      (if v ∈ exposedBy M' J'' then psg v else 0) = 0 := by
  refine Eq.trans ?_ h
  apply sum_congr (by ext v; simp [slabC])
  intro v _
  have hcs : cs j v = psg v := by
    unfold cs psg sg
    rw [lpar_labEquiv]
    by_cases hv : IsEven v
    · have : parity v = 0 := hv
      simp [hv, this]
    · have : parity v ≠ 0 := hv
      simp [hv, this]
  unfold exI
  split_ifs <;> simp [hcs]

/-- **The reserve is exposed.** -/
lemma res_exposed {M : (cubeGraph n).Subgraph} {J'' : SimpleGraph (Cube n)} (Rs : Finset (Cube n))
    (hres : ∀ v ∈ Rs, v ∉ holes M → ∀ u, ¬ J''.Adj v u) {v : Cube n} (hv : v ∈ Rs) :
    v ∈ exposedBy M.spanningCoe J'' := by
  rw [mem_exposedBy]
  rintro ⟨⟨y, hy⟩, ⟨u, hu⟩⟩
  have hvh : v ∉ holes M := by
    rw [mem_holes]; rw [SimpleGraph.Subgraph.spanningCoe_adj] at hy; exact not_not.mpr (M.edge_vert hy)
  exact hres v hv hvh u hu

end X1362
