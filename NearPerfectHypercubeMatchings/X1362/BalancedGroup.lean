import X1362.LocalRoots2

/-!
# A balanced group

`tree-splice.md` l. 9–16. Two parallel edges `w₁ w₁^j`, `w₂ w₂^j` in
opposite phases of `j` have four distinct endpoints, two of each parity.
In every coordinate they split evenly between the two phases. So removing
them preserves parity balance and the equality of phase counts.
-/

namespace X1362

open Finset

variable {m : ℕ}

lemma outEven_flip_other {i j : Fin m} (h : j ≠ i) (w : Cube m) :
    outEven i (flip j w) ↔ ¬ outEven i w := by
  unfold outEven
  have : Function.update (flip j w) i false = flip j (Function.update w i false) := by
    funext k; by_cases hk : k = i
    · subst hk; simp [Function.update_self, flip_apply_ne (Ne.symm h)]
    · rw [Function.update_of_ne hk]
      by_cases hkj : k = j
      · subst hkj; simp [flip_apply_self, Function.update_of_ne hk]
      · simp [flip_apply_ne hkj, Function.update_of_ne hk]
  rw [this, isEven_flip]

/-- **The balanced group**: with `w₁, w₂` in opposite phases of `j`, each
phase of each coordinate contains exactly two of the four labels, and two of
them are even. -/
theorem balanced_group {j : Fin m} {w₁ w₂ : Cube m} (hj₁ : w₁ j = false) (hj₂ : w₂ j = false)
    (hph : outEven j w₁ ↔ ¬ outEven j w₂) (hd : w₁ ≠ w₂) :
    (rootGroup w₁ (flip j w₁) w₂ (flip j w₂)).card = 4 ∧
    ((rootGroup w₁ (flip j w₁) w₂ (flip j w₂)).filter fun w => IsEven w).card = 2 ∧
    ∀ i e, ((rootGroup w₁ (flip j w₁) w₂ (flip j w₂)).filter fun w => inPhase i e w).card = 2 := by
  classical
  have d1 := flip_ne_of_false hj₁ hj₂
  have d2 : flip j w₁ ≠ w₂ := fun h => flip_ne_of_false hj₂ hj₁ h.symm
  have d3 : flip j w₁ ≠ flip j w₂ := fun h => hd (flip_injective j h)
  have n1 : w₁ ≠ flip j w₁ := (flip_ne_self j w₁).symm
  have n2 : w₂ ≠ flip j w₂ := (flip_ne_self j w₂).symm
  have hG : rootGroup w₁ (flip j w₁) w₂ (flip j w₂) = {w₁, flip j w₁, w₂, flip j w₂} := rfl
  -- a four-element filter count
  have count : ∀ p : Cube m → Prop, [DecidablePred p] →
      (({w₁, flip j w₁, w₂, flip j w₂} : Finset (Cube m)).filter p).card =
        (if p w₁ then 1 else 0) + (if p (flip j w₁) then 1 else 0) +
        (if p w₂ then 1 else 0) + (if p (flip j w₂) then 1 else 0) := by
    intro p _
    rw [filter_insert, filter_insert, filter_insert, filter_singleton]
    split_ifs <;> simp_all [card_insert_of_notMem, mem_insert, mem_singleton]
  refine ⟨?_, ?_, ?_⟩
  · rw [hG, card_insert_of_notMem (by simp [n1, hd, d1]),
      card_insert_of_notMem (by simp [d2, d3]), card_pair n2]
  · rw [hG, count]
    have e1 := isEven_flip j w₁
    have e2 := isEven_flip j w₂
    by_cases h1 : IsEven w₁ <;> by_cases h2 : IsEven w₂ <;> simp_all
  · intro i e
    rw [hG, count]
    unfold inPhase
    by_cases hij : j = i
    · subst hij
      have f1 := outEven_flip_self j w₁
      have f2 := outEven_flip_self j w₂
      by_cases h1 : outEven j w₁ <;> cases e <;> simp_all
    · have f1 := outEven_flip_other hij w₁
      have f2 := outEven_flip_other hij w₂
      by_cases h1 : outEven i w₁ <;> by_cases h2 : outEven i w₂ <;> cases e <;> simp_all

end X1362
