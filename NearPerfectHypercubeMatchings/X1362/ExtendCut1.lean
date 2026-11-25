import X1362.RepairBase

/-!
# Extending a nonreserve cut, part 1: averages and per-edge bounds

`repair-and-row-closure.md` l. 22–74 (`X1362-proof.md` l. 3189–3241). In the
background cube `Q_D` with flagged addresses `F`, extend a function `f` from
the unflagged addresses by averaging over the unflagged neighbours. This file
gives the elementary average comparisons.
-/

namespace X1362

open Finset

variable {D : ℕ}

open Classical in
/-- The unflagged directions at `b`. -/
noncomputable def freeD (F : Finset (Cube D)) (b : Cube D) : Finset (Fin D) :=
  univ.filter fun i => flip i b ∉ F

lemma mem_freeD {F : Finset (Cube D)} {b : Cube D} {i : Fin D} : i ∈ freeD F b ↔ flip i b ∉ F := by
  classical simp [freeD]

/-- The extension: averages over unflagged neighbours at flagged addresses. -/
noncomputable def extF (F : Finset (Cube D)) (f : Cube D → ℝ) (b : Cube D) : ℝ := by
  classical exact
    if b ∈ F then (∑ i ∈ freeD F b, f (flip i b)) / (freeD F b).card else f b

/-- Average comparison: `|avg_A g - avg_C g| ≤ (1/(|A||C|)) Σ_{A×C} |g i - g j|`. -/
lemma abs_avg_sub_avg_le {ι : Type*} (A C : Finset ι) (g : ι → ℝ) (hA : A.Nonempty) (hC : C.Nonempty) :
    |(∑ i ∈ A, g i) / A.card - (∑ j ∈ C, g j) / C.card| ≤
      (∑ i ∈ A, ∑ j ∈ C, |g i - g j|) / (A.card * C.card) := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hC0 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
  have hs : ∑ i ∈ A, ∑ j ∈ C, (g i - g j) = C.card * ∑ i ∈ A, g i - A.card * ∑ j ∈ C, g j := by
    have : ∀ i ∈ A, ∑ j ∈ C, (g i - g j) = C.card * g i - ∑ j ∈ C, g j := by
      intro i _; rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [sum_congr rfl this, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum, mul_sum]
  have e : (∑ i ∈ A, g i) / A.card - (∑ j ∈ C, g j) / C.card =
      (∑ i ∈ A, ∑ j ∈ C, (g i - g j)) / (A.card * C.card) := by
    rw [hs]; field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hA0 hC0)]
  apply div_le_div_of_nonneg_right _ (mul_pos hA0 hC0).le
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)

/-- `|avg_A g - x| ≤ avg_A |g - x|`. -/
lemma abs_avg_sub_le {ι : Type*} (A : Finset ι) (g : ι → ℝ) (x : ℝ) (hA : A.Nonempty) :
    |(∑ i ∈ A, g i) / A.card - x| ≤ (∑ i ∈ A, |g i - x|) / A.card := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have e : (∑ i ∈ A, g i) / A.card - x = (∑ i ∈ A, (g i - x)) / A.card := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; field_simp
  rw [e, abs_div, abs_of_pos hA0]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hA0.le

end X1362
