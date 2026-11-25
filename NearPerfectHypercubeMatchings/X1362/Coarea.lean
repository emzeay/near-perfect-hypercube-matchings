import X1362.ExtendCut4

/-!
# A discrete coarea bound

For `p` with values in `[0, 1]` and a finite family `E` of (directed) edges,
some grid threshold `θ = m / M` with `m < M` cuts at most
`Σ_{e ∈ E} |p e.1 - p e.2| + |E| / M` edges. The level set `{p > θ}` agrees
with any `{0, 1}`-valued restriction of `p`.
-/

namespace X1362

open Finset

variable {V : Type*} [DecidableEq V]

lemma card_grid_le {M : ℕ} (hM : 0 < M) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (((range M).filter fun m : ℕ => a ≤ (m : ℝ) / M ∧ (m : ℝ) / M < b).card : ℝ) ≤ M * (b - a) + 1 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : ((range M).filter fun m : ℕ => a ≤ (m : ℝ) / M ∧ (m : ℝ) / M < b) ⊆
      Ico ⌈M * a⌉₊ ⌈M * b⌉₊ := by
    intro m hm
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hm
    rw [le_div_iff₀ hMr] at h1
    rw [div_lt_iff₀ hMr] at h2
    refine mem_Ico.mpr ⟨Nat.ceil_le.mpr (by linarith), Nat.lt_ceil.mpr (by linarith)⟩
  have h1 := card_le_card hsub
  rw [Nat.card_Ico] at h1
  have hb0 : 0 ≤ (M : ℝ) * b := mul_nonneg hMr.le (le_trans ha hab)
  have hb : (⌈M * b⌉₊ : ℝ) < M * b + 1 := Nat.ceil_lt_add_one hb0
  have ha' : M * a ≤ (⌈M * a⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (((range M).filter fun m : ℕ => a ≤ (m : ℝ) / M ∧ (m : ℝ) / M < b).card : ℝ) ≤
      ((⌈M * b⌉₊ - ⌈M * a⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
  rcases le_total ⌈M * a⌉₊ ⌈M * b⌉₊ with h | h
  · rw [Nat.cast_sub h] at h2; linarith
  · rw [Nat.sub_eq_zero_of_le h] at h2
    have h3 : (((range M).filter fun m : ℕ => a ≤ (m : ℝ) / M ∧ (m : ℝ) / M < b).card : ℝ) ≤ 0 := by
      exact_mod_cast h2
    have : 0 ≤ (M : ℝ) * (b - a) := mul_nonneg hMr.le (by linarith)
    linarith

open Classical in
/-- **A good threshold.** -/
theorem coarea_grid (E : Finset (V × V)) (p : V → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1)
    {M : ℕ} (hM : 0 < M) :
    ∃ m < M, ((E.filter fun e => ((m : ℝ) / M < p e.1) ≠ ((m : ℝ) / M < p e.2)).card : ℝ) ≤
      ∑ e ∈ E, |p e.1 - p e.2| + E.card / M := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set cross : ℕ → ℝ := fun m => ((E.filter fun e => ((m : ℝ) / M < p e.1) ≠ ((m : ℝ) / M < p e.2)).card : ℝ)
  have htot : ∑ m ∈ range M, cross m ≤ M * ∑ e ∈ E, |p e.1 - p e.2| + E.card := by
    have : ∑ m ∈ range M, cross m = ∑ e ∈ E, (((range M).filter fun m : ℕ =>
        ((m : ℝ) / M < p e.1) ≠ ((m : ℝ) / M < p e.2)).card : ℝ) := by
      simp only [cross]
      simp_rw [card_filter]; push_cast
      rw [sum_comm]
    rw [this, mul_sum, card_eq_sum_ones, Nat.cast_sum, ← sum_add_distrib]
    apply sum_le_sum; intro e _
    set a := min (p e.1) (p e.2)
    set b := max (p e.1) (p e.2)
    have hfeq : ((range M).filter fun m : ℕ => ((m : ℝ) / M < p e.1) ≠ ((m : ℝ) / M < p e.2)) =
        (range M).filter fun m : ℕ => a ≤ (m : ℝ) / M ∧ (m : ℝ) / M < b := by
      ext m; simp only [mem_filter, mem_range, a, b]
      constructor
      · rintro ⟨hm, h⟩
        refine ⟨hm, ?_, ?_⟩
        · by_contra hc; push Not at hc
          rw [lt_min_iff] at hc; exact h (by simp [hc.1, hc.2])
        · by_contra hc; push Not at hc
          rw [max_le_iff] at hc; exact h (by simp [not_lt.mpr hc.1, not_lt.mpr hc.2])
      · rintro ⟨hm, h1, h2⟩
        refine ⟨hm, fun h => ?_⟩
        rcases le_total (p e.1) (p e.2) with hle | hle
        · rw [min_eq_left hle] at h1; rw [max_eq_right hle] at h2
          have : ¬ ((m : ℝ) / M < p e.1) := not_lt.mpr h1
          rw [h] at this; exact this h2
        · rw [min_eq_right hle] at h1; rw [max_eq_left hle] at h2
          have : ¬ ((m : ℝ) / M < p e.2) := not_lt.mpr h1
          rw [← h] at this; exact this h2
    rw [hfeq]
    have hab : |p e.1 - p e.2| = b - a := by
      simp only [a, b]; rcases le_total (p e.1) (p e.2) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (by linarith)]
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [hab, Nat.cast_one]
    exact card_grid_le hM (le_min (hp0 _) (hp0 _)) (min_le_max)
  by_contra hc
  push Not at hc
  have : ∑ m ∈ range M, (∑ e ∈ E, |p e.1 - p e.2| + E.card / M) < ∑ m ∈ range M, cross m :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hM.ne') fun m hm => hc m (mem_range.mp hm)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  have e : (M : ℝ) * (∑ e ∈ E, |p e.1 - p e.2| + E.card / M) = M * ∑ e ∈ E, |p e.1 - p e.2| + E.card := by
    field_simp
  linarith

end X1362
