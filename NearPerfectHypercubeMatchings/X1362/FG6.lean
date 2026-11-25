import X1362.FG5

/-!
# Fixed guards, part 6: explicit parameters and the cube form

`X1362-proof.md` l. 2886–2977 with `λ = δ^16`, `ξ = δ^12`. With `2⌈λk⌉`
guard groups, selection rates `ρ₁ = 8λ`, `ρ₂ = 32λ` and thresholds
`Θ₁ = Θ₂ = ξd`, the hypotheses of `fixed_part` follow from

  `0 < λ`, `384 λ ≤ ξ ≤ 1`, `36 ≤ ξd`, `18 d exp(−ξ² d / 54) ≤ 1`,
  `1 ≤ λk`, `40⌈λk⌉(9d²+1) + 2k + 10⌈λk⌉ ≤ 2^{d−1}`

(**`fixed_part_param`**). The erased set then has `|Om| ≤ 100 λ k`, every
tag has at most `3ξd` neighbours in `Om ∪ PO` (Theorem 14's `hθl` with
`θ = 3ξ`), and `⌈λk⌉ ≥ λk` switches of each sign are available.
**`fixed_part_cube`** states this for a maximal matching of `Q_{d+1}` with
`k` holes of each parity, through `chartOf`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

/-- The exponential tail in the explicit regime. -/
lemma exp_tail_le {ξ s c : ℝ} (hd : (0 : ℝ) < d) (hc0 : 0 < c) (hc : c ≤ 27) (hs : ξ * d / 2 ≤ s)
    (hξ : 0 ≤ ξ) : exp (-2 * s ^ 2 / (c * d)) ≤ exp (-(ξ ^ 2 * d / 54)) := by
  apply exp_le_exp.mpr
  have hs0 : 0 ≤ ξ * d / 2 := by positivity
  have hsq : (ξ * d / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs0 hs 2
  have hcd : 0 < c * d := by positivity
  rw [neg_mul, neg_div, neg_le_neg_iff, le_div_iff₀ hcd]
  have h1 : ξ ^ 2 * d / 54 * (c * d) = (ξ * d) ^ 2 * c / 54 := by ring
  have h2 : (ξ * d) ^ 2 * c / 54 ≤ (ξ * d) ^ 2 / 2 := by
    have : 0 ≤ (ξ * d) ^ 2 := sq_nonneg _
    nlinarith
  have h3 : 2 * (ξ * d / 2) ^ 2 = (ξ * d) ^ 2 / 2 := by ring
  nlinarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The fixed part with explicit parameters** `λ` (`lam`) and `ξ`. -/
theorem fixed_part_param (hd : 1 ≤ d) (k : ℕ)
    (hk0 : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 0).card = k)
    (hk1 : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 1).card = k)
    {lam ξ : ℝ} (hlam : 0 < lam) (hlξ : 384 * lam ≤ ξ) (hξ1 : ξ ≤ 1) (hξd : 36 ≤ ξ * d)
    (hexp : 18 * d * exp (-(ξ ^ 2 * d / 54)) ≤ 1) (hlk : 1 ≤ lam * k)
    (hpad : 40 * ⌈lam * k⌉₊ * (9 * d ^ 2 + 1) + 2 * k + 10 * ⌈lam * k⌉₊ ≤ 2 ^ (d - 1)) :
    ∃ Om arm Sw, C.FixedPart ⌈lam * k⌉₊ (3 * ξ * d) Om arm Sw ∧ (Om.card : ℝ) ≤ 100 * lam * k ∧
      lam * k ≤ ⌈lam * k⌉₊ := by
  set m := ⌈lam * k⌉₊ with hm
  set x := lam * k with hx
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hξ0 : 0 ≤ ξ := by linarith
  have hk0r : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmx : x ≤ m := Nat.le_ceil x
  have hmx' : (m : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm2 : (m : ℝ) ≤ 2 * x := by linarith
  have hlk' : x ≤ k / 384 := by
    have : lam ≤ 1 / 384 := by linarith
    rw [hx]; nlinarith
  have hE : exp (-(ξ ^ 2 * d / 54)) ≤ 1 / (18 * d) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hmk : 4 * m ≤ k := by
    have : ((4 * m : ℕ) : ℝ) ≤ k := by push_cast; linarith
    exact_mod_cast this
  have hld : lam * d ≤ ξ * d / 384 := by nlinarith
  -- stage 1
  have hs₁ : ξ * d / 2 ≤ ξ * d - 9 - 8 * lam * (3 * d) := by nlinarith
  have hX₁ : 9 * d * exp (-2 * (ξ * d - 9 - 8 * lam * (3 * d)) ^ 2 / (9 * (3 * d))) ≤ 1 / 2 := by
    have h := exp_tail_le hdr (c := 27) (by norm_num) le_rfl hs₁ hξ0
    rw [show (27 : ℝ) * d = 9 * (3 * d) by ring] at h
    have h2 : 9 * d * exp (-(ξ ^ 2 * d / 54)) ≤ 9 * d * (1 / (18 * d)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h3 : 9 * (d : ℝ) * (1 / (18 * d)) = 1 / 2 := by field_simp; ring
    calc _ ≤ 9 * d * exp (-(ξ ^ 2 * d / 54)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 1 / 2 := h2.trans h3.le
  -- stage 2
  have hs₂ : ξ * d / 2 ≤ ξ * d - 3 - 32 * lam * (3 * d) := by nlinarith
  have hX₂ : 3 * d * exp (-2 * (ξ * d - 3 - 32 * lam * (3 * d)) ^ 2 / (3 * (3 * d))) ≤ 1 / 2 := by
    have h := exp_tail_le hdr (c := 9) (by norm_num) (by norm_num) hs₂ hξ0
    rw [show (9 : ℝ) * d = 3 * (3 * d) by ring] at h
    have h2 : 3 * d * exp (-(ξ ^ 2 * d / 54)) ≤ 3 * d * (1 / (18 * d)) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have h3 : 3 * (d : ℝ) * (1 / (18 * d)) ≤ 1 / 2 := by
      rw [show 3 * (d : ℝ) * (1 / (18 * d)) = 1 / 6 by field_simp; ring]; norm_num
    calc _ ≤ 3 * d * exp (-(ξ ^ 2 * d / 54)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 1 / 2 := h2.trans h3
  have hm₂ : (4 * m : ℝ) ≤ 32 * lam * (k - 4 * m) / 2 := by
    have h1 : (k : ℝ) / 2 ≤ k - 4 * m := by nlinarith
    have h2 : 16 * lam * ((k : ℝ) / 2) = 8 * x := by rw [hx]; ring
    nlinarith
  obtain ⟨Om, arm, Sw, h⟩ := C.fixed_part hd k hk0 hk1 m hmk (ρ₁ := 8 * lam) (Θ₁ := ξ * d)
    (ρ₂ := 32 * lam) (Θ₂ := ξ * d) (by linarith) (by linarith) (by linarith) hX₁
    (by rw [hx] at hm2; nlinarith) (by linarith) (by linarith) (by linarith) hX₂ hm₂ hpad
  refine ⟨Om, arm, Sw, { h with nbr_le := fun v => (h.nbr_le v).trans (by nlinarith) }, ?_, hmx⟩
  have : (Om.card : ℝ) ≤ 50 * m := by exact_mod_cast h.card_le
  nlinarith

end ErasedChart

lemma withOm_chartOf {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (Om : Finset (Cube d)) : (chartOf M hM j ∅).withOm Om = chartOf M hM j Om := rfl

open Classical in
/-- **The fixed part for a maximal matching of `Q_{d+1}`** with `k` holes of
each parity and axis `j`: the erased chart `chartOf M hM j Om` has equal
active hole counts and satisfies Theorem 14's `hθl` with `θ = 3ξ`; the
fixed part is exactly balanced in both slabs with `⌈λk⌉` switches of each sign. -/
theorem fixed_part_cube (hd : 1 ≤ d) {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M)
    (j : Fin (d + 1)) (k : ℕ) (hk0 : ((holes M).filter fun x => parity x = 0).card = k)
    (hk1 : ((holes M).filter fun x => parity x = 1).card = k)
    {lam ξ : ℝ} (hlam : 0 < lam) (hlξ : 384 * lam ≤ ξ) (hξ1 : ξ ≤ 1) (hξd : 36 ≤ ξ * d)
    (hexp : 18 * d * exp (-(ξ ^ 2 * d / 54)) ≤ 1) (hlk : 1 ≤ lam * k)
    (hpad : 40 * ⌈lam * k⌉₊ * (9 * d ^ 2 + 1) + 2 * k + 10 * ⌈lam * k⌉₊ ≤ 2 ^ (d - 1)) :
    ∃ Om arm Sw, (chartOf M hM j ∅).FixedPart ⌈lam * k⌉₊ (3 * ξ * d) Om arm Sw ∧
      (Om.card : ℝ) ≤ 100 * lam * k ∧ lam * k ≤ ⌈lam * k⌉₊ ∧
      (univ.filter fun v => (chartOf M hM j Om).Hole v ∧ lpar v = 0).card =
        (univ.filter fun v => (chartOf M hM j Om).Hole v ∧ lpar v = 1).card ∧
      ∀ v, (chartOf M hM j Om).Act v →
        ((univ.filter fun i : Fin d => flip i v.2 ∈ (chartOf M hM j Om).Om ∪
          (chartOf M hM j Om).PO).card : ℝ) ≤ 3 * ξ * d := by
  have h0 := card_uncov_lpar hM j ∅ 0
  have h1 := card_uncov_lpar hM j ∅ 1
  rw [hk0] at h0; rw [hk1] at h1
  obtain ⟨Om, arm, Sw, h, hc, hm⟩ := (chartOf M hM j ∅).fixed_part_param hd k h0 h1 hlam hlξ hξ1 hξd
    hexp hlk hpad
  refine ⟨Om, arm, Sw, h, hc, hm, ?_, fun v _ => ?_⟩
  · have := h.holes_eq; rwa [withOm_chartOf] at this
  · have := h.nbr_le v; rwa [withOm_chartOf] at this

end X1362
