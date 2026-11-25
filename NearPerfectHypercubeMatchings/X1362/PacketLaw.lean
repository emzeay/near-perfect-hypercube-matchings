import X1362.Supports

/-!
# The law of a packet position

`packet-transport.md` l. 135–147. A position uses a set `J` of support
symbols. Its label flips the bits of `z` at the coordinates assigned to `J`.
Under a uniform assignment the label has exactly the noise law at `z` with
correlation `ρ = 1 - 2|J|/5`. So the number of assignments putting it in `F`
is `5^m · T_ρ 1_F(z)`. Each single label is hit by at most `4^m`
assignments.
-/

namespace X1362

open Finset

variable {m : ℕ}

/-- The label of a position using the symbols `J`. -/
def labelOf (z : Cube m) (J : Finset (Fin 5)) (f : Fin m → Fin 5) : Cube m :=
  fun i => xor (z i) (decide (f i ∈ J))

/-- The assignments giving label `w` form a product set. -/
lemma label_eq_piFinset (z w : Cube m) (J : Finset (Fin 5)) :
    ((univ : Finset (Fin m → Fin 5)).filter fun f => labelOf z J f = w) =
      Fintype.piFinset fun i => if w i = z i then Jᶜ else J := by
  classical
  ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · intro h i
    have := congrFun h i
    unfold labelOf at this
    by_cases hz : w i = z i
    · rw [if_pos hz, mem_compl]
      intro hf; rw [decide_eq_true hf] at this; rw [← this] at hz; cases z i <;> simp at hz
    · rw [if_neg hz]
      by_contra hf; rw [decide_eq_false hf] at this; simp at this; exact hz this.symm
  · intro h
    funext i
    have := h i
    unfold labelOf
    by_cases hz : w i = z i
    · rw [if_pos hz, mem_compl] at this; rw [decide_eq_false this, hz]; simp
    · rw [if_neg hz] at this; rw [decide_eq_true this]
      cases hw : w i <;> cases hzi : z i <;> simp_all

/-- **The exact law**: `#{f : label = w} = 5^m · K_ρ(z, w)`,
`ρ = 1 - 2|J|/5`. -/
theorem card_label (z w : Cube m) (J : Finset (Fin 5)) :
    (((univ : Finset (Fin m → Fin 5)).filter fun f => labelOf z J f = w).card : ℝ) =
      5 ^ m * nkernel (1 - 2 * J.card / 5) z w := by
  classical
  rw [label_eq_piFinset, Fintype.card_piFinset]
  push_cast
  unfold nkernel
  rw [show (5 : ℝ) ^ m = ∏ _i : Fin m, (5 : ℝ) by simp, ← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  have hc : (Jᶜ.card : ℝ) = 5 - J.card := by
    have := card_le_univ J
    rw [Fintype.card_fin] at this
    rw [card_compl, Fintype.card_fin, Nat.cast_sub this]; norm_num
  by_cases hz : w i = z i
  · rw [if_pos hz, hc, hz]
    cases z i <;> simp [sgn] <;> ring
  · rw [if_neg hz]
    have : sgn (z i) * sgn (w i) = -1 := by
      cases hw : w i <;> cases hzi : z i <;> simp_all [sgn]
    rw [this]; ring

/-- **Landing in a set**: `#{f : label ∈ F} = 5^m · T_ρ 1_F(z)`. -/
theorem card_label_mem (z : Cube m) (J : Finset (Fin 5)) (F : Finset (Cube m)) :
    (((univ : Finset (Fin m → Fin 5)).filter fun f => labelOf z J f ∈ F).card : ℝ) =
      5 ^ m * noise (1 - 2 * J.card / 5) (ind F) z := by
  classical
  rw [noise_eq_kernel, mul_sum]
  have : ((univ : Finset (Fin m → Fin 5)).filter fun f => labelOf z J f ∈ F) =
      F.biUnion fun w => (univ : Finset (Fin m → Fin 5)).filter fun f => labelOf z J f = w := by
    ext f; simp
  rw [this, card_biUnion (fun w _ w' _ hww' => by
    rw [Function.onFun, Finset.disjoint_left]
    intro f h1 h2
    exact hww' ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
  push_cast
  rw [← sum_filter_add_sum_filter_not univ (fun w => w ∈ F)]
  rw [sum_eq_zero (s := univ.filter fun w => w ∉ F) (fun w hw => by
    simp [ind, (mem_filter.mp hw).2])]
  rw [add_zero, filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl; intro w hw
  rw [card_label]; simp [ind, hw]

/-- **A single label** (l. 137–138): for `1 ≤ |J| ≤ 4`, at most `4^m`
assignments give a specified label. -/
theorem card_label_le (z w : Cube m) {J : Finset (Fin 5)} (h1 : 1 ≤ J.card) (h4 : J.card ≤ 4) :
    ((univ : Finset (Fin m → Fin 5)).filter fun f => labelOf z J f = w).card ≤ 4 ^ m := by
  classical
  rw [label_eq_piFinset, Fintype.card_piFinset]
  calc ∏ i, (if w i = z i then Jᶜ else J).card ≤ ∏ _i : Fin m, 4 := by
        apply prod_le_prod' ; intro i _
        split_ifs
        · rw [card_compl, Fintype.card_fin]; omega
        · exact h4
    _ = 4 ^ m := by simp

end X1362
