import Mathlib

/-!
# The positive reduced deficit

`X1362-proof.md` l. 1919–1937. With `q = e_F/d`, `ℓ = L_*/d`,
`Δ_* = β h' - (1 - β) S_* + b_Ω - 4q` and the reflected bound
`S_* ≥ -q - ℓ`, a positive reduced deficit forces
`q + |S_*| ≤ 3 (β h'₊ + |b_Ω|) + 2ℓ` (**`pos_deficit`**), for `0 < β ≤ 1/2`.
-/

namespace X1362

theorem pos_deficit {β h' S q ℓ bΩ : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hq : 0 ≤ q) (hℓ : 0 ≤ ℓ)
    (hS : -q - ℓ ≤ S) (hΔ : 0 < β * h' - (1 - β) * S + bΩ - 4 * q) :
    q + |S| ≤ 3 * (β * max h' 0 + |bΩ|) + 2 * ℓ := by
  set B0 := β * max h' 0 + |bΩ|
  have hB : β * h' + bΩ ≤ B0 := by
    have := le_abs_self bΩ
    have := mul_le_mul_of_nonneg_left (le_max_left h' 0) hβ0.le
    linarith
  have hB0 : 0 ≤ B0 := by positivity
  -- `(3 + β) q < B0 + (1 - β) ℓ`
  have h1 : (3 + β) * q < B0 + (1 - β) * ℓ := by nlinarith
  have hq3 : q ≤ (B0 + ℓ) / 3 := by nlinarith
  -- `S < 2 B0`
  have hS2 : S ≤ 2 * B0 := by
    by_contra h; push Not at h
    have : (1 - β) * S ≥ (1 / 2) * S := by nlinarith
    nlinarith
  rcases le_total 0 S with h | h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

end X1362
