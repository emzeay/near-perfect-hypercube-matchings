import Mathlib

/-!
# Deterministic rows of the fixed sources

`X1362-proof.md` l. 3069–3075. A fixed source `x` of `Z` distributes `c = 1 + 16e`
uniformly over its set `N` of active transverse neighbours, before dividing by the
nominal exposure `b_y ≥ β` (**`fixed_row`**): the entries are at most
`c/(|N| β)`, the row has mean at least `c(1 - 1/(qβ))` when the exposure means are
within `1/q` of `b`, and total weight at most `c/β`.
-/

namespace X1362

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The row of a fixed source. -/
noncomputable def fixedRow (N : Finset A) (b : A → ℝ) (c : ℝ) (y : A) : ℝ :=
  if y ∈ N then c / (N.card * b y) else 0

/-- **The row of a fixed source.** -/
theorem fixed_row (N : Finset A) (hN : N.Nonempty) (b mexp : A → ℝ) {c β : ℝ} {q : ℕ} (hq : 0 < q)
    (hc : 0 ≤ c) (hβ : 0 < β) (hb : ∀ y ∈ N, β ≤ b y) (hm : ∀ y ∈ N, |mexp y - b y| ≤ 1 / q) :
    (∀ y, 0 ≤ fixedRow N b c y) ∧ (∀ y, fixedRow N b c y ≤ c / (N.card * β)) ∧
    c * (1 - 1 / (q * β)) ≤ ∑ y, fixedRow N b c y * mexp y ∧ ∑ y, fixedRow N b c y ≤ c / β := by
  have hNc : (0 : ℝ) < N.card := by exact_mod_cast hN.card_pos
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hbpos : ∀ y ∈ N, 0 < b y := fun y hy => lt_of_lt_of_le hβ (hb y hy)
  refine ⟨fun y => ?_, fun y => ?_, ?_, ?_⟩
  · unfold fixedRow; split_ifs with h
    · exact div_nonneg hc (mul_pos hNc (hbpos y h)).le
    · exact le_rfl
  · unfold fixedRow; split_ifs with h
    · exact div_le_div_of_nonneg_left hc (by positivity) (mul_le_mul_of_nonneg_left (hb y h) hNc.le)
    · positivity
  · have hpt : ∀ y ∈ N, c / N.card * (1 - 1 / (q * β)) ≤ fixedRow N b c y * mexp y := by
      intro y hy
      unfold fixedRow; rw [if_pos hy]
      have hby := hbpos y hy
      have h1 := (abs_le.mp (hm y hy)).1
      -- `mexp y / b y ≥ 1 - 1/(q b y) ≥ 1 - 1/(q β)`
      have h2 : 1 - 1 / (q * β) ≤ mexp y / b y := by
        rw [le_div_iff₀ hby]
        have : 1 / (q * β) * b y ≥ 1 / q := by
          rw [ge_iff_le, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hqr]
          nlinarith [hb y hy]
        nlinarith
      calc c / N.card * (1 - 1 / (q * β)) ≤ c / N.card * (mexp y / b y) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = c / (N.card * b y) * mexp y := by field_simp
    calc c * (1 - 1 / (q * β)) = ∑ _y ∈ N, c / N.card * (1 - 1 / (q * β)) := by
          rw [sum_const, nsmul_eq_mul]; field_simp
      _ ≤ ∑ y ∈ N, fixedRow N b c y * mexp y := sum_le_sum hpt
      _ = ∑ y, fixedRow N b c y * mexp y := by
          apply sum_subset (subset_univ _)
          intro y _ hy; unfold fixedRow; rw [if_neg hy, zero_mul]
  · calc ∑ y, fixedRow N b c y = ∑ y ∈ N, c / (N.card * b y) := by
          symm; rw [← sum_subset (subset_univ N)]
          · exact sum_congr rfl fun y hy => by unfold fixedRow; rw [if_pos hy]
          · intro y _ hy; unfold fixedRow; rw [if_neg hy]
      _ ≤ ∑ _y ∈ N, c / (N.card * β) := sum_le_sum fun y hy =>
          div_le_div_of_nonneg_left hc (by positivity) (mul_le_mul_of_nonneg_left (hb y hy) hNc.le)
      _ = c / β := by rw [sum_const, nsmul_eq_mul]; field_simp

end X1362
