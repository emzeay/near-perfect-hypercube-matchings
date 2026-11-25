import Mathlib

/-!
# Nominal assignments, II: the cut arithmetic

`X1362-proof.md` l. 2985–3006. For a cut with source part `S` (size `s`) and
target part `Y` (size `y`), write `E`, `Q'`, `R'` for the numbers of active
transverse arcs `S → Y`, `S → Ȳ` and `S̄ → Y`. The three cases of the
manuscript (`|Y| ≥ 2|S|`; a large forward boundary `Q' ≥ δd|S|/8`; small
sets, where the cube edge bound `2E ≤ (d - δd/2)(s + y)` gives
`|Y| ≥ (1 + cδ)|S|` and a reverse boundary floor) give
**`na_count`**: `320 e E ≤ β R' + Q'`. Then **`na_alg`** converts this into
the cut inequality `(1+16e)b(S) ≤ (1-16e)b(Y) + (8/d) Q'` using the diffuse
cut identity `b(S) = P + Q`, `b(Y) = P + R` and the bounds
`β/d ≤ f ≤ (4+β)/d`.
-/

namespace X1362

/-- **The three cut cases.** -/
theorem na_count {d e β δ ξ s y E Q' R' : ℝ} (hd : 0 < d) (he : 0 ≤ e) (hβ1 : β ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 ≤ ξ) (hξδ : ξ ≤ δ / 8) (heβ : 2560 * e ≤ β * δ)
    (hs : 0 ≤ s) (hy : 0 ≤ y) (hE : 0 ≤ E) (hQ' : 0 ≤ Q') (hR' : 0 ≤ R')
    (hrow : d * (1 - ξ) * s ≤ E + Q') (hrow' : E + Q' ≤ d * s) (hcol : d * (1 - ξ) * y ≤ E + R')
    (hcube : y < 2 * s → Q' < δ * d * s / 8 → 2 * E ≤ (d - δ * d / 2) * (s + y)) :
    320 * e * E ≤ β * R' + Q' := by
  have hβ0 : 0 ≤ β := by
    by_contra h; push Not at h; nlinarith
  have he1 : 2560 * e ≤ δ := by nlinarith
  have he2 : 2560 * e ≤ β := by nlinarith
  have hEs : E ≤ d * s := by linarith
  by_cases c1 : 2 * s ≤ y
  · -- `|Y| ≥ 2|S|`: the reverse arcs number at least `3d|Y|/8`
    have hEy : E ≤ d * y / 2 := by nlinarith
    have hR : 3 * d * y / 8 ≤ R' := by nlinarith
    have : 320 * e * E ≤ 160 * e * (d * y) := by nlinarith
    have h2 : 160 * e * (d * y) ≤ β * (3 * d * y / 8) := by
      have : 0 ≤ d * y := by positivity
      nlinarith
    nlinarith
  push Not at c1
  by_cases c2 : δ * d * s / 8 ≤ Q'
  · -- a large forward boundary
    have : 320 * e * E ≤ 320 * e * (d * s) := by nlinarith
    have h2 : 320 * e * (d * s) ≤ δ * d * s / 8 := by
      have : 0 ≤ d * s := by positivity
      nlinarith
    nlinarith
  push Not at c2
  -- small sets: the cube edge bound
  have hc := hcube c1 c2
  have hE1 : d * s * (1 - δ / 4) ≤ E := by nlinarith
  have hE2 : E ≤ d * (1 - δ / 2) * (1 - δ / 4) * y := by
    have h4 : 0 ≤ 1 - δ / 4 := by linarith
    have h2 : 0 ≤ 1 - δ / 2 := by linarith
    have := mul_le_mul_of_nonneg_left hc h4
    have h5 : (1 - δ / 2) * (d * s * (1 - δ / 4)) ≤ (1 - δ / 2) * E := mul_le_mul_of_nonneg_left hE1 h2
    nlinarith
  have hE3 : (1 + δ / 8) * E ≤ d * (1 - δ / 8) * y := by
    have hdy : 0 ≤ d * y := by positivity
    have h1 : (1 + δ / 8) * E ≤ (1 + δ / 8) * (d * (1 - δ / 2) * (1 - δ / 4) * y) :=
      mul_le_mul_of_nonneg_left hE2 (by linarith)
    have h2 : (1 + δ / 8) * ((1 - δ / 2) * (1 - δ / 4)) ≤ 1 - δ / 8 := by
      have q1 : δ * δ ≤ δ := by nlinarith
      have q2 : δ * δ * δ ≤ δ * δ := by nlinarith
      nlinarith
    nlinarith
  have hR : δ / 8 * E ≤ R' := by nlinarith
  have h3 : 320 * e * E ≤ β * (δ / 8 * E) := by nlinarith
  nlinarith

/-- **The cut inequality.** -/
theorem na_alg {d e β δ ξ s y E Q' R' P Q R : ℝ} (hd : 0 < d) (he : 0 ≤ e) (he1 : e ≤ 1 / 32)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 ≤ ξ) (hξδ : ξ ≤ δ / 8) (heβ : 2560 * e ≤ β * δ)
    (hs : 0 ≤ s) (hy : 0 ≤ y) (hE : 0 ≤ E) (hQ' : 0 ≤ Q') (hR' : 0 ≤ R')
    (hrow : d * (1 - ξ) * s ≤ E + Q') (hrow' : E + Q' ≤ d * s) (hcol : d * (1 - ξ) * y ≤ E + R')
    (hcube : y < 2 * s → Q' < δ * d * s / 8 → 2 * E ≤ (d - δ * d / 2) * (s + y))
    (hP : P ≤ (4 + β) / d * E) (hQ : Q ≤ (4 + β) / d * Q') (hR : β / d * R' ≤ R) :
    (1 + 16 * e) * (P + Q) ≤ (1 - 16 * e) * (P + R) + 8 / d * Q' := by
  have key := na_count hd he hβ1 hδ hδ1 hξ hξδ heβ hs hy hE hQ' hR' hrow hrow' hcol hcube
  set t := 1 / d with ht
  have ht0 : 0 < t := by positivity
  have e1 : (4 + β) / d = (4 + β) * t := by rw [ht]; ring
  have e2 : β / d = β * t := by rw [ht]; ring
  have e3 : 8 / d = 8 * t := by rw [ht]; ring
  rw [e1] at hP hQ; rw [e2] at hR; rw [e3]
  have a1 : 32 * e * P ≤ 32 * e * ((4 + β) * t * E) := mul_le_mul_of_nonneg_left hP (by linarith)
  have a2 : (1 + 16 * e) * Q ≤ (1 + 16 * e) * ((4 + β) * t * Q') := mul_le_mul_of_nonneg_left hQ (by linarith)
  have a3 : (1 - 16 * e) * (β * t * R') ≤ (1 - 16 * e) * R := mul_le_mul_of_nonneg_left hR (by linarith)
  have tE : 0 ≤ t * E := by positivity
  have tQ : 0 ≤ t * Q' := by positivity
  have tR : 0 ≤ t * R' := by positivity
  have b1 : 32 * e * ((4 + β) * t * E) ≤ 160 * e * (t * E) := by
    have : 32 * e * (4 + β) ≤ 160 * e := by nlinarith
    nlinarith
  have b2 : (1 + 16 * e) * ((4 + β) * t * Q') ≤ 15 / 2 * (t * Q') := by
    have : (1 + 16 * e) * (4 + β) ≤ 15 / 2 := by nlinarith
    nlinarith
  have b3 : β / 2 * (t * R') ≤ (1 - 16 * e) * (β * t * R') := by
    have : β / 2 ≤ (1 - 16 * e) * β := by nlinarith
    nlinarith
  have b4 : 320 * e * (t * E) ≤ β * (t * R') + t * Q' := by
    have := mul_le_mul_of_nonneg_left key ht0.le
    linarith
  linarith

end X1362
