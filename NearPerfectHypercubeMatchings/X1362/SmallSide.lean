import X1362.NearHalf

/-!
# The smaller side of a cut with small boundary

`X1362-proof.md` l. 2219–2222. If `outDeg U ≤ B` with `log₂ B ≤ d - D/2`,
`0 < D`, then the smaller side `V` of `U` has `|V| ≤ 2B/D`: first
`|V| ≤ B` since `d - log₂ |V| ≥ 1`, then `d - log₂ |V| ≥ D/2`
(**`small_side`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

theorem small_side_of (V : Finset (Cube d)) (hV : 2 * V.card ≤ 2 ^ d) {B D : ℝ} (hB : (outDeg V : ℝ) ≤ B)
    (hD : 0 < D) (hlog : logb 2 B ≤ d - D / 2) : (V.card : ℝ) ≤ 2 * B / D := by
  rcases V.eq_empty_or_nonempty with h | h
  · rw [h, card_empty, Nat.cast_zero]
    have : (0 : ℝ) ≤ outDeg V := by positivity
    have : 0 ≤ B := le_trans this hB
    positivity
  have hpos : (0 : ℝ) < V.card := by exact_mod_cast h.card_pos
  have h1 := outDeg_ge V
  -- `d - log₂ |V| ≥ 1`
  have hlogV1 : logb 2 V.card ≤ d - 1 := by
    have : (V.card : ℝ) ≤ 2 ^ ((d : ℝ) - 1) := by
      rw [rpow_sub (by norm_num), rpow_one, rpow_natCast, le_div_iff₀ (by norm_num)]
      have : ((2 * V.card : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast hV
      push_cast at this; linarith
    calc logb 2 V.card ≤ logb 2 (2 ^ ((d : ℝ) - 1)) := logb_le_logb_of_le (by norm_num) hpos this
      _ = d - 1 := by rw [logb_rpow (by norm_num) (by norm_num)]
  have hVB : (V.card : ℝ) ≤ B := by nlinarith
  have hB0 : 0 < B := lt_of_lt_of_le hpos hVB
  have hlogV : logb 2 V.card ≤ logb 2 B := logb_le_logb_of_le (by norm_num) hpos hVB
  have : (V.card : ℝ) * (D / 2) ≤ B := by nlinarith
  rw [le_div_iff₀ hD]; linarith

/-- **The smaller side.** -/
theorem small_side (U : Finset (Cube d)) {B D : ℝ} (hB : (outDeg U : ℝ) ≤ B) (hD : 0 < D)
    (hlog : logb 2 B ≤ d - D / 2) : (min U.card Uᶜ.card : ℝ) ≤ 2 * B / D := by
  have hsum : U.card + Uᶜ.card = 2 ^ d := by
    rw [card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rcases le_total U.card Uᶜ.card with h | h
  · rw [min_eq_left (by exact_mod_cast h)]
    exact small_side_of U (by omega) hB hD hlog
  · rw [min_eq_right (by exact_mod_cast h)]
    exact small_side_of Uᶜ (by omega) (by rw [outDeg_compl]; exact hB) hD hlog

end X1362
