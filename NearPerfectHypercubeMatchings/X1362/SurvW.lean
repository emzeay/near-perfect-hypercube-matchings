import Mathlib

/-!
# Tested weights on the actual forest

`X1362-proof.md` l. 3129–3140. The normalized nominal weights `gn` passed
the outbound and inbound tests for the sampled exposure `eS`. On the actual
forest the exposure is `eA`, and some targets are deleted (reserve, the
partner arcs). Restrict `gn` to the allowed arcs `adj'`. The outgoing weight
drops by at most `gm` per sampled-exposed neighbour lost, and the incoming
weight from actual sources exceeds the tested one by at most `gm` per source
whose exposure appeared after sampling (**`tested_weights`**).
-/

namespace X1362

open Finset

variable {A B : Type*} [Fintype A] [Fintype B]

open Classical in
/-- **Tested weights restricted to the actual allowed arcs.** -/
theorem tested_weights (gn : A → B → ℝ) (gm : ℝ) (hgn0 : ∀ x y, 0 ≤ gn x y) (hgm : ∀ x y, gn x y ≤ gm)
    (adj adj' : A → B → Prop) (hsupp : ∀ x y, gn x y ≠ 0 → adj x y) (eS : B → ℝ) (eA : A → ℝ)
    (heS : ∀ v, eS v = 0 ∨ eS v = 1) (heA : ∀ v, eA v = 0 ∨ eA v = 1) :
    let wZ := fun x y => if adj' x y then gn x y else 0
    (∀ x y, 0 ≤ wZ x y) ∧ (∀ x y, wZ x y ≤ if adj' x y then gm else 0) ∧
    (∀ x, ∑ y, gn x y * eS y - gm * (univ.filter fun y => adj x y ∧ eS y = 1 ∧ ¬ adj' x y).card ≤
      ∑ y, wZ x y) ∧
    (∀ (Xs : Finset A) y, ∑ x ∈ Xs, wZ x y ≤
      ∑ x, gn x y * eA x + gm * (Xs.filter fun x => adj x y ∧ eA x = 0).card) := by
  intro wZ
  have hgm0 : ∀ x y, adj x y → 0 ≤ gm := fun x y _ => (hgn0 x y).trans (hgm x y)
  refine ⟨fun x y => by simp only [wZ]; split_ifs <;> first | exact hgn0 x y | exact le_rfl,
    fun x y => by simp only [wZ]; split_ifs <;> first | exact hgm x y | exact le_rfl, ?_, ?_⟩
  · intro x
    have hpt : ∀ y, gn x y * eS y - (if adj x y ∧ eS y = 1 ∧ ¬ adj' x y then gm else 0) ≤ wZ x y := by
      intro y
      simp only [wZ]
      by_cases ha : adj' x y
      · simp only [ha, not_true_eq_false, and_false, and_false, ↓reduceIte, sub_zero]
        rcases heS y with h | h <;> rw [h] <;> nlinarith [hgn0 x y]
      · simp only [ha, not_false_eq_true, and_true, ↓reduceIte]
        by_cases hxy : adj x y
        · rcases heS y with h | h
          · rw [h]; simp only [mul_zero, zero_ne_one, and_false, ↓reduceIte, sub_zero, le_refl]
          · rw [h]; simp only [mul_one, hxy, and_self, ↓reduceIte, sub_nonpos]; exact hgm x y
        · have : gn x y = 0 := by by_contra hne; exact hxy (hsupp x y hne)
          rw [this]; simp only [hxy, false_and, ↓reduceIte, zero_mul, sub_zero, le_refl]
    calc ∑ y, gn x y * eS y - gm * (univ.filter fun y => adj x y ∧ eS y = 1 ∧ ¬ adj' x y).card
        = ∑ y, (gn x y * eS y - (if adj x y ∧ eS y = 1 ∧ ¬ adj' x y then gm else 0)) := by
          rw [sum_sub_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y, wZ x y := sum_le_sum fun y _ => hpt y
  · intro Xs y
    have hpt : ∀ x, wZ x y ≤ gn x y * eA x + (if adj x y ∧ eA x = 0 then gm else 0) := by
      intro x
      simp only [wZ]
      by_cases hxy : adj x y
      · rcases heA x with h | h
        · rw [h]; simp only [mul_zero, zero_add, hxy, and_self, ↓reduceIte]
          split_ifs
          · exact hgm x y
          · exact hgm0 x y hxy
        · rw [h]; simp only [mul_one, one_ne_zero, and_false, ↓reduceIte, add_zero]
          split_ifs
          · exact le_rfl
          · exact hgn0 x y
      · have : gn x y = 0 := by by_contra hne; exact hxy (hsupp x y hne)
        rw [this]; simp only [hxy, false_and, ↓reduceIte, zero_mul, add_zero]
        split_ifs <;> exact le_rfl
    calc ∑ x ∈ Xs, wZ x y ≤ ∑ x ∈ Xs, (gn x y * eA x + (if adj x y ∧ eA x = 0 then gm else 0)) :=
          sum_le_sum fun x _ => hpt x
      _ = ∑ x ∈ Xs, gn x y * eA x + gm * (Xs.filter fun x => adj x y ∧ eA x = 0).card := by
          rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x, gn x y * eA x + gm * (Xs.filter fun x => adj x y ∧ eA x = 0).card := by
          gcongr
          intro x _ _
          rcases heA x with h | h <;> rw [h] <;> nlinarith [hgn0 x y]
          exact subset_univ _

end X1362
