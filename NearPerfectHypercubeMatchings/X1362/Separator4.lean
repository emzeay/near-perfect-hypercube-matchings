import X1362.Separator3

/-!
# Lemma 8, part 4: splitting the energy over a separation

`packet-transport.md` l. 44–49. With `S, T, U` partitioning the labels, the
edges leaving `S` go to `U` or to `T`. The `S`–`U` edges, counted at their
`U` ends, contribute at most `|U| √d g(t)`. The `S`–`T` edges, counted at
their `S` ends, are collected in `stSum`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- The contribution of the `S`–`T` edges, counted at their `S` ends. -/
noncomputable def stSum (S T : Finset (Cube d)) (t : ℝ) : ℝ :=
  ∑ i : Fin d, ∑ x, (if x ∈ S ∧ flip i x ∈ T then cderiv i (noise (exp (-t)) (ind S)) x else 0)

lemma abs_ind_le (S : Finset (Cube d)) (y : Cube d) : |ind S y| ≤ 1 := by
  unfold ind; split_ifs <;> simp

/-- The energy of `1_S` over a separation. -/
theorem energy_le (S T U : Finset (Cube d)) (hcover : ∀ x, x ∈ S ∨ x ∈ T ∨ x ∈ U)
    (hST : Disjoint S T) (hSU : Disjoint S U) (hTU : Disjoint T U) {t : ℝ} (ht : 0 < t) :
    2 ^ d * energy (ind S) t ≤ U.card * √d * gfun t + |stSum S T t| := by
  classical
  set g := noise (exp (-t)) (ind S)
  have h2 : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero _ two_ne_zero
  have hE : 2 ^ d * energy (ind S) t =
      ∑ i : Fin d, ∑ x, (if x ∈ S ∧ flip i x ∉ S then cderiv i g x else 0) := by
    unfold energy expect
    rw [mul_sum]
    apply sum_congr rfl; intro i _
    rw [← sum_cderiv_ind S i g]
    field_simp
    rfl
  have hsplit : ∀ i x, (if x ∈ S ∧ flip i x ∉ S then cderiv i g x else 0) =
      (if x ∈ S ∧ flip i x ∈ T then cderiv i g x else 0) +
      (if x ∈ S ∧ flip i x ∈ U then cderiv i g x else 0) := by
    intro i x
    by_cases hT : flip i x ∈ T <;> by_cases hU : flip i x ∈ U
    · exact absurd hU (Finset.disjoint_left.mp hTU hT)
    · have hS : flip i x ∉ S := fun h => Finset.disjoint_left.mp hST h hT
      simp [hS, hT, hU]
    · have hS : flip i x ∉ S := fun h => Finset.disjoint_left.mp hSU h hU
      simp [hS, hT, hU]
    · have hS : flip i x ∈ S := by rcases hcover (flip i x) with h | h | h <;> tauto
      simp [hS, hT, hU]
  -- the `S`–`U` part, counted at the `U` ends
  set SU := ∑ i : Fin d, ∑ x, (if x ∈ S ∧ flip i x ∈ U then cderiv i g x else 0)
  have hSU' : SU = - ∑ x ∈ U, ∑ i ∈ univ.filter (fun i => flip i x ∈ S), cderiv i g x := by
    have : ∀ i : Fin d, ∑ x, (if x ∈ S ∧ flip i x ∈ U then cderiv i g x else 0) =
        - ∑ x, (if x ∈ U ∧ flip i x ∈ S then cderiv i g x else 0) := by
      intro i
      rw [← sum_flip i, ← sum_neg_distrib]
      apply sum_congr rfl; intro x _
      rw [flip_flip, cderiv_flip]
      split_ifs <;> simp_all
    simp only [SU, this, sum_neg_distrib]
    congr 1
    rw [sum_comm]
    rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ U)]
    rw [sum_eq_zero (s := univ.filter fun x => x ∉ U) (fun x hx => by
      rw [sum_eq_zero]; intro i _; simp [(mem_filter.mp hx).2])]
    rw [add_zero, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl; intro x hx
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    simp [hx]
  have hSUb : |SU| ≤ U.card * √d * gfun t := by
    rw [hSU', abs_neg]
    calc |∑ x ∈ U, ∑ i ∈ univ.filter (fun i => flip i x ∈ S), cderiv i g x|
        ≤ ∑ x ∈ U, |∑ i ∈ univ.filter (fun i => flip i x ∈ S), cderiv i g x| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ U, √d * gfun t := by
          apply sum_le_sum; intro x _
          refine (abs_sum_cderiv_le _ (abs_ind_le S) ht x _).trans ?_
          apply mul_le_mul_of_nonneg_right _ (gfun_nonneg t)
          apply Real.sqrt_le_sqrt
          have := card_le_univ (univ.filter fun i : Fin d => flip i x ∈ S)
          rw [Fintype.card_fin] at this
          exact_mod_cast this
      _ = U.card * √d * gfun t := by rw [sum_const, nsmul_eq_mul]; ring
  rw [hE]
  simp_rw [hsplit, sum_add_distrib]
  have : ∑ i : Fin d, ∑ x, (if x ∈ S ∧ flip i x ∈ T then cderiv i g x else 0) = stSum S T t := rfl
  rw [this]
  linarith [le_abs_self (stSum S T t), le_abs_self SU, neg_abs_le SU]

/-- **The early bound** on the `S`–`T` part: with at most `k` removed edges at
each vertex, `|stSum| ≤ |S| √k g(t)`. -/
theorem stSum_le_early (S T : Finset (Cube d)) (k : ℕ)
    (hk : ∀ x ∈ S, (univ.filter fun i : Fin d => flip i x ∈ T).card ≤ k) {t : ℝ} (ht : 0 < t) :
    |stSum S T t| ≤ S.card * √k * gfun t := by
  classical
  set g := noise (exp (-t)) (ind S)
  have : stSum S T t = ∑ x ∈ S, ∑ i ∈ univ.filter (fun i => flip i x ∈ T), cderiv i g x := by
    unfold stSum
    rw [sum_comm, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
    rw [sum_eq_zero (s := univ.filter fun x => x ∉ S) (fun x hx => by
      rw [sum_eq_zero]; intro i _; simp [(mem_filter.mp hx).2])]
    rw [add_zero, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl; intro x hx
    rw [sum_filter]
    apply sum_congr rfl; intro i _
    simp [hx, g]
  rw [this]
  calc |∑ x ∈ S, ∑ i ∈ univ.filter (fun i => flip i x ∈ T), cderiv i g x|
      ≤ ∑ x ∈ S, |∑ i ∈ univ.filter (fun i => flip i x ∈ T), cderiv i g x| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, √k * gfun t := by
        apply sum_le_sum; intro x hx
        refine (abs_sum_cderiv_le _ (abs_ind_le S) ht x _).trans ?_
        apply mul_le_mul_of_nonneg_right _ (gfun_nonneg t)
        exact Real.sqrt_le_sqrt (by exact_mod_cast hk x hx)
    _ = S.card * √k * gfun t := by rw [sum_const, nsmul_eq_mul]; ring

end X1362
