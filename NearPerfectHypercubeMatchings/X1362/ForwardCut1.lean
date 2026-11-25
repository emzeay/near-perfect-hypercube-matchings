import X1362.ChartExtend

/-!
# The forward-cut bound, part 1: transfers and counts

* `boxBdry_eq_outDeg`: the boundary of a box cut equals `outDeg` of its
  image in `Q_N` under a graph isomorphism `Q_N ≃ Q_D □ Q_R`.
* `nvar_rvar_eq`: for the `0/1` indicator of a nonreserve cut, the
  nonreserve variation counts the crossing nonreserve edges in both
  directions.
-/

namespace X1362

open Finset SimpleGraph

variable {N D R : ℕ}

open Classical in
lemma boxBdry_eq_gBdry (C : Finset (Cube D × Cube R)) : boxBdry C = gBdry (boxHost D R) ∅ C := by
  unfold boxBdry gBdry boxEdges
  rw [filter_filter, card_filter, sum_product]
  rw [← sum_filter_add_sum_filter_not univ (fun q => q ∈ C)]
  rw [sum_eq_zero (s := univ.filter fun q => ¬ q ∈ C) (fun q hq => by
    apply sum_eq_zero; intro y _; rw [if_neg]; rintro ⟨-, h, -⟩; exact (mem_filter.mp hq).2 h)]
  rw [add_zero, filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl; intro q hq
  rw [card_filter]
  apply sum_congr rfl; intro y _
  simp [hq]

open Classical in
/-- **Box boundary and cube boundary.** -/
lemma boxBdry_eq_outDeg (ψ : cubeGraph N ≃g boxHost D R) (C : Finset (Cube D × Cube R)) :
    boxBdry C = outDeg (C.map ψ.symm.toEquiv.toEmbedding) := by
  rw [boxBdry_eq_gBdry]
  have h1 : outDeg (C.map ψ.symm.toEquiv.toEmbedding) =
      survBdry ∅ (C.map ψ.symm.toEquiv.toEmbedding) := by
    unfold outDeg survBdry; simp
  rw [h1, survBdry_eq_gBdry, gBdry_iso ψ]
  have hmm : (C.map ψ.symm.toEquiv.toEmbedding).map ψ.toEquiv.toEmbedding = C := by
    ext q
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
      have : ψ.toEquiv (ψ.symm.toEquiv y) = y := ψ.apply_symm_apply y
      rw [this]; exact hy
    · intro hq
      exact ⟨ψ.symm.toEquiv q, ⟨q, hq, rfl⟩, ψ.apply_symm_apply q⟩
  rw [hmm]
  congr 1

open Classical in
/-- **Nonreserve crossings.** For the `0/1` indicator of a cut `C`, the nonreserve
variation counts, at each nonreserve label, its crossing nonreserve neighbours. -/
lemma crossX_eq (F : Finset (Cube D)) (C : Finset (Cube D × Cube R)) :
    ∑ y : Cube R, nvar F (fun b => if (b, y) ∈ C then (1 : ℝ) else 0) +
      rvarN F (fun q => if q ∈ C then (1 : ℝ) else 0) =
    ∑ q ∈ univ.filter (fun q : Cube D × Cube R => q.1 ∉ F),
      ((univ.filter fun v => (boxHost D R).Adj q v ∧ v.1 ∉ F ∧ (q ∈ C) ≠ (v ∈ C)).card : ℝ) := by
  have habs : ∀ u v : Cube D × Cube R, |(if u ∈ C then (1 : ℝ) else 0) - (if v ∈ C then 1 else 0)| =
      if (u ∈ C) ≠ (v ∈ C) then 1 else 0 := by
    intro u v; by_cases hu : u ∈ C <;> by_cases hv : v ∈ C <;> simp [hu, hv]
  -- the background part, over the nonreserve labels
  have h1 : ∑ y : Cube R, nvar F (fun b => if (b, y) ∈ C then (1 : ℝ) else 0) =
      ∑ q ∈ univ.filter (fun q : Cube D × Cube R => q.1 ∉ F),
        ∑ i ∈ freeD F q.1, (if (q ∈ C) ≠ ((flip i q.1, q.2) ∈ C) then (1 : ℝ) else 0) := by
    unfold nvar
    rw [sum_comm]
    conv_rhs => rw [sum_filter, Fintype.sum_prod_type]
    conv_lhs => rw [show (Fᶜ : Finset (Cube D)) = univ.filter fun b => b ∉ F by ext; simp, sum_filter]
    apply sum_congr rfl; intro b _
    by_cases hb : b ∈ F
    · simp [hb]
    · simp only [hb, not_false_eq_true, if_true]
      apply sum_congr rfl; intro y _
      apply sum_congr rfl; intro i _
      exact habs (b, y) (flip i b, y)
  have h2 : rvarN F (fun q => if q ∈ C then (1 : ℝ) else 0) =
      ∑ q ∈ univ.filter (fun q : Cube D × Cube R => q.1 ∉ F),
        ∑ k : Fin R, (if (q ∈ C) ≠ ((q.1, flip k q.2) ∈ C) then (1 : ℝ) else 0) := by
    unfold rvarN
    apply sum_congr rfl; intro q _
    apply sum_congr rfl; intro k _
    exact habs q (q.1, flip k q.2)
  rw [h1, h2, ← sum_add_distrib]
  apply sum_congr rfl; intro q hq
  have hqF := (mem_filter.mp hq).2
  -- the crossing neighbours split into background and rest flips
  have hnb : (univ.filter fun v => (boxHost D R).Adj q v ∧ v.1 ∉ F ∧ (q ∈ C) ≠ (v ∈ C)) =
      ((freeD F q.1).filter (fun i => (q ∈ C) ≠ ((flip i q.1, q.2) ∈ C))).image
        (fun i => (flip i q.1, q.2)) ∪
      ((univ : Finset (Fin R)).filter (fun k => (q ∈ C) ≠ ((q.1, flip k q.2) ∈ C))).image
        (fun k => (q.1, flip k q.2)) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro ⟨hadj, hvF, hcr⟩
      rcases box_adj_cases hadj with ⟨i, h1, h2⟩ | ⟨k, h1, h2⟩
      · have hv : v = (flip i q.1, q.2) := Prod.ext h1 h2
        subst hv
        exact Or.inl ⟨i, ⟨mem_freeD.mpr hvF, hcr⟩, rfl⟩
      · have hv : v = (q.1, flip k q.2) := Prod.ext h1 h2
        subst hv
        exact Or.inr ⟨k, hcr, rfl⟩
    · rintro (⟨i, ⟨hi, hcr⟩, rfl⟩ | ⟨k, hcr, rfl⟩)
      · exact ⟨boxProd_adj.mpr (Or.inl ⟨cubeGraph_adj_iff_flip.mpr ⟨i, rfl⟩, rfl⟩),
          mem_freeD.mp hi, hcr⟩
      · exact ⟨boxProd_adj.mpr (Or.inr ⟨cubeGraph_adj_iff_flip.mpr ⟨k, rfl⟩, rfl⟩), hqF, hcr⟩
  rw [hnb, card_union_of_disjoint, card_image_of_injective, card_image_of_injective]
  · push_cast
    rw [sum_boole, sum_boole]
  · intro k l h; exact flip_inj_index (Prod.ext_iff.mp h).2
  · intro i j h; exact flip_inj_index (Prod.ext_iff.mp h).1
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, -, rfl⟩ := mem_image.mp hv
    obtain ⟨k, -, he⟩ := mem_image.mp hv'
    exact flip_ne i q.1 (Prod.ext_iff.mp he).1.symm

end X1362
