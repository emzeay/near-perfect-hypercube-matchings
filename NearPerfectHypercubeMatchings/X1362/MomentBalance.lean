import X1362.T11Statement

/-!
# Phase balance as vanishing moments

`guarded-pure-deletions.md` l. 39–50. For a row `x` and a set `D` of its
deleted labels, the parity coordinate of `Σ_{w∈D} μ_x(w)` is `±` the parity
imbalance of `D`. The coordinate `j` is `±` the imbalance between the two
phases of `j`. So `D` is phase-balanced exactly when its moment vector
vanishes.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- The moment vector of a set of labels in row `x`. -/
def rowMoment (x : Cube d) (D : Finset (Cube m)) (k : Option (Fin m)) : ℤ :=
  ∑ w ∈ D, moment x w k

lemma psgn_eq_pow {k : ℕ} (w : Cube k) :
    psgn w = (-1) ^ (univ.filter fun i => w i = true).card := by
  classical
  unfold psgn zsgn
  rw [prod_ite, prod_const, prod_const_one, mul_one]

lemma psgn_eq_one_iff {k : ℕ} (w : Cube k) : psgn w = 1 ↔ IsEven w := by
  classical
  rw [psgn_eq_pow, neg_one_pow_eq_one_iff_even (by norm_num)]
  unfold IsEven parity
  rw [sum_boole, ZMod.natCast_eq_zero_iff_even]

lemma psgn_cases {k : ℕ} (w : Cube k) : psgn w = 1 ∨ psgn w = -1 := by
  rw [psgn_eq_pow]; exact neg_one_pow_eq_or ℤ _

lemma psgn_update_false (w : Cube m) (j : Fin m) :
    psgn (Function.update w j false) = psgn w * zsgn (w j) := by
  classical
  unfold psgn
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j),
    Function.update_self]
  rw [prod_congr rfl (fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)])]
  cases w j <;> simp [zsgn]

/-- A sum of signs vanishes exactly when the two classes are equal. -/
lemma sum_sign_eq_zero_iff (D : Finset (Cube m)) (s : Cube m → ℤ) (hs : ∀ w, s w = 1 ∨ s w = -1) :
    ∑ w ∈ D, s w = 0 ↔ (D.filter fun w => s w = 1).card = (D.filter fun w => ¬ s w = 1).card := by
  classical
  rw [← sum_filter_add_sum_filter_not D (fun w => s w = 1)]
  rw [sum_congr rfl (fun w hw => (mem_filter.mp hw).2), sum_const,
    sum_congr rfl (fun w hw => ((hs w).resolve_left (mem_filter.mp hw).2)), sum_const]
  simp only [nsmul_eq_mul, mul_one, mul_neg]
  omega

/-- **Phase balance is vanishing moment.** -/
theorem phaseBal_iff_moment (x : Cube d) (D : Finset (Cube m)) :
    PhaseBal D ↔ ∀ k, rowMoment x D k = 0 := by
  classical
  have hx := psgn_cases x
  have hxne : psgn x ≠ 0 := by rcases hx with h | h <;> rw [h] <;> norm_num
  -- the parity coordinate
  have hpar : rowMoment x D none = 0 ↔
      (D.filter fun w => IsEven w).card = (D.filter fun w => ¬ IsEven w).card := by
    unfold rowMoment moment
    rw [← mul_sum, mul_eq_zero, or_iff_right hxne,
      sum_sign_eq_zero_iff D psgn psgn_cases]
    simp_rw [psgn_eq_one_iff]
  -- the coordinate `j`
  have hcoord : ∀ j, rowMoment x D (some j) = 0 ↔
      (D.filter fun w => inPhase j true w).card = (D.filter fun w => inPhase j (!true) w).card := by
    intro j
    unfold rowMoment moment
    simp_rw [mul_assoc]
    rw [← mul_sum, mul_eq_zero, or_iff_right hxne]
    simp_rw [← psgn_update_false]
    rw [sum_sign_eq_zero_iff D (fun w => psgn (Function.update w j false)) (fun w => psgn_cases _)]
    simp only [psgn_eq_one_iff, inPhase, outEven, Bool.not_true, Bool.false_eq_true, iff_false,
      iff_true]
  constructor
  · rintro ⟨h1, h2⟩ k
    cases k with
    | none => exact hpar.mpr h1
    | some j => exact (hcoord j).mpr (h2 j true)
  · intro h
    refine ⟨hpar.mp (h none), fun j e => ?_⟩
    cases e
    · exact ((hcoord j).mp (h (some j))).symm
    · exact (hcoord j).mp (h (some j))

end X1362
