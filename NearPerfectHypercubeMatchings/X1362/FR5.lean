import X1362.FR4

/-!
# Flat reserve, part 5: the chosen reserve and its expansion, with constants

`X1362-proof.md` l. 2723–2818, assembled. **`flat_reserve`**: for
`ρ ∈ (0, 1]` and `D ≥ 6`, under the explicit numerical conditions of
`select_flags`, there is a set `F` of flagged background addresses with
* `ρD/2 ≤ |flagD F x| ≤ 2ρD` at every address `x`;
* **expansion**: `|S| (D - log₂(6|S|/ρ)) ≤ (580/ρ⁶) e(S, F \ S)` for every
  `S ⊆ F` (the manuscript's `e(S, R \ S) ≥ c₄ ρ⁶ δ n |S|`, with `c₄`
  explicit once `D - log₂(6|S|/ρ) ≥ c₃ δ n` is supplied);
* the tag tests `|A v ∩ F| < kt`;
* the averaged counts `#{b ∈ items j : B b ∩ F ≠ ∅} ≤ 2 m ρ Σ_b |B b|`.

**`flat_reserve_hresx`**: the expansion in the form `hresx` consumed by
`repair_section`: if `580 b ≤ ρ⁶ (D - log₂(6 sc/ρ))`, then
`b |S| ≤ bdryTo S (F \ S)` for all `S ⊆ F` with `|S| ≤ sc`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

open Finset Real

variable {D : ℕ}

lemma lambda_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 6 ≤ D) :
    4 * (1 + 8 * D ^ 2 / ((ρ * D / 2) * (((D : ℝ) - 3) * ρ ^ 4 / 2)) +
      5 * D ^ 3 / ((ρ * D / 2) ^ 2 * (((D : ℝ) - 3) * ρ ^ 4 / 2))) ≤ 580 / ρ ^ 6 := by
  have hDr : (6 : ℝ) ≤ D := by exact_mod_cast hD
  have hD3 : (0 : ℝ) < (D : ℝ) - 3 := by linarith
  have hDp : (0 : ℝ) < D := by linarith
  have hr : D / ((D : ℝ) - 3) ≤ 2 := by rw [div_le_iff₀ hD3]; linarith
  have e1 : 8 * (D : ℝ) ^ 2 / ((ρ * D / 2) * (((D : ℝ) - 3) * ρ ^ 4 / 2)) =
      32 / ρ ^ 5 * (D / ((D : ℝ) - 3)) := by
    field_simp; ring
  have e2 : 5 * (D : ℝ) ^ 3 / ((ρ * D / 2) ^ 2 * (((D : ℝ) - 3) * ρ ^ 4 / 2)) =
      40 / ρ ^ 6 * (D / ((D : ℝ) - 3)) := by
    field_simp; ring
  rw [e1, e2]
  have hp5 : 0 < ρ ^ 5 := by positivity
  have hp6 : 0 < ρ ^ 6 := by positivity
  have h56 : ρ ^ 6 ≤ ρ ^ 5 := pow_le_pow_of_le_one hρ0.le hρ1 (by norm_num)
  have h06 : ρ ^ 6 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have t1 : 32 / ρ ^ 5 * (D / ((D : ℝ) - 3)) ≤ 64 / ρ ^ 6 := by
    calc 32 / ρ ^ 5 * (D / ((D : ℝ) - 3)) ≤ 32 / ρ ^ 5 * 2 :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 64 / ρ ^ 5 := by ring
      _ ≤ 64 / ρ ^ 6 := div_le_div_of_nonneg_left (by norm_num) hp6 h56
  have t2 : 40 / ρ ^ 6 * (D / ((D : ℝ) - 3)) ≤ 80 / ρ ^ 6 := by
    calc 40 / ρ ^ 6 * (D / ((D : ℝ) - 3)) ≤ 40 / ρ ^ 6 * 2 :=
          mul_le_mul_of_nonneg_left hr (by positivity)
      _ = 80 / ρ ^ 6 := by ring
  have t0 : (1 : ℝ) ≤ 1 / ρ ^ 6 := by rw [le_div_iff₀ hp6]; linarith
  have : 580 / ρ ^ 6 = 4 * (1 / ρ ^ 6 + 64 / ρ ^ 6 + 80 / ρ ^ 6) := by ring
  rw [this]
  linarith

/-- The expansion with explicit constants, from the degree and helper tests. -/
theorem expansion_const (F : Finset (Cube D)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 6 ≤ D)
    (hdeg : ∀ x, ρ * D / 2 ≤ ((flagD F x).card : ℝ))
    (hhelp : HelperProp F (((D : ℝ) - 3) * ρ ^ 4 / 2)) (S : Finset (Cube D)) (hS : S ⊆ F) :
    (S.card : ℝ) * (D - logb 2 (6 * S.card / ρ)) ≤ 580 / ρ ^ 6 * bdryTo S (F \ S) := by
  have hDr : (6 : ℝ) ≤ D := by exact_mod_cast hD
  have hr0 : 0 < ρ * D / 2 := by positivity
  have hH : 0 < ((D : ℝ) - 3) * ρ ^ 4 / 2 := by
    have : (0 : ℝ) < (D : ℝ) - 3 := by linarith
    positivity
  have h := reserve_expansion F hr0 hH hdeg hhelp S hS
  have hΛ := lambda_le hρ0 hρ1 hD
  have hb : (0 : ℝ) ≤ bdryTo S (F \ S) := Nat.cast_nonneg _
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
  have hS1 : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hlog : logb 2 (2 * S.card * (1 + D / (ρ * D / 2))) ≤ logb 2 (6 * S.card / ρ) := by
    apply logb_le_logb_of_le (by norm_num) (by positivity)
    have e : (D : ℝ) / (ρ * D / 2) = 2 / ρ := by field_simp
    rw [e]
    have : 2 * (S.card : ℝ) * (1 + 2 / ρ) = 6 * S.card / ρ - 2 * S.card * (1 / ρ - 1) := by
      field_simp; ring
    rw [this]
    have : 0 ≤ 2 * (S.card : ℝ) * (1 / ρ - 1) := by
      have : 1 ≤ 1 / ρ := by rw [le_div_iff₀ hρ0]; linarith
      nlinarith
    linarith
  calc (S.card : ℝ) * (D - logb 2 (6 * S.card / ρ))
      ≤ S.card * (D - logb 2 (2 * S.card * (1 + D / (ρ * D / 2)))) :=
        mul_le_mul_of_nonneg_left (by linarith) hS1.le
    _ ≤ _ := h
    _ ≤ 580 / ρ ^ 6 * bdryTo S (F \ S) := mul_le_mul_of_nonneg_right hΛ hb

/-- **The flat reserve** (selection and expansion). -/
theorem flat_reserve {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 6 ≤ D)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (A : τ → Finset (Cube D)) (aMax : ℕ)
    (haMax : ∀ v, (A v).card ≤ aMax)
    (Γt : ℕ) (hΓt : ∀ z, (univ.filter fun v => z ∈ A v).card ≤ Γt) (kt : ℕ)
    {q₁ q₂ : ℝ} (hq1 : 2 * Real.exp (-(ρ ^ 2 * D / 2)) ≤ q₁)
    (hq2 : Real.exp (-((((D : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * D)) ≤ q₁)
    (hq3 : ((aMax.choose kt : ℕ) : ℝ) * ρ ^ kt ≤ q₂) (hq₁1 : 2 * q₁ < 1) (hq₂1 : 2 * q₂ < 1)
    (hsmall : 2 * q₁ * (((4 * D + aMax) * (D + 3 * D ^ 3 + 4 * D ^ 4) : ℕ) : ℝ) +
      2 * q₂ * (((4 * D + aMax) * Γt : ℕ) : ℝ) ≤ 1 / 2)
    {m : ℕ} {β : Type*} (items : Fin m → Finset β) (B : β → Finset (Cube D)) :
    ∃ F : Finset (Cube D),
      (∀ x, ρ * D / 2 ≤ ((flagD F x).card : ℝ) ∧ ((flagD F x).card : ℝ) ≤ 2 * ρ * D) ∧
      (∀ S ⊆ F, (S.card : ℝ) * (D - logb 2 (6 * S.card / ρ)) ≤ 580 / ρ ^ 6 * bdryTo S (F \ S)) ∧
      (∀ v, ((A v).filter fun z => z ∈ F).card < kt) ∧
      ∀ j, (((items j).filter fun b => ∃ z ∈ B b, z ∈ F).card : ℝ) ≤
        m * 2 * ρ * ∑ b ∈ items j, ((B b).card : ℝ) := by
  obtain ⟨F, hdeg, hhelp, htag, hfun⟩ := select_flags hρ0 hρ1 (by omega) A aMax haMax Γt hΓt
    kt hq1 hq2 hq3 hq₁1 hq₂1 hsmall items B
  exact ⟨F, hdeg, fun S hS => expansion_const F hρ0 hρ1 hD (fun x => (hdeg x).1) hhelp S hS,
    htag, hfun⟩

/-- **The reserve expansion in the form used by the repair section.** -/
theorem flat_reserve_hresx (F : Finset (Cube D)) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hexp : ∀ S ⊆ F, (S.card : ℝ) * (D - logb 2 (6 * S.card / ρ)) ≤
      580 / ρ ^ 6 * bdryTo S (F \ S))
    (b sc : ℕ) (hb : (b : ℝ) * 580 ≤ ρ ^ 6 * (D - logb 2 (6 * sc / ρ))) :
    ∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S) := by
  intro S hS hsc
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]; simp
  have hS1 : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hscr : (S.card : ℝ) ≤ sc := by exact_mod_cast hsc
  have hlog : logb 2 (6 * S.card / ρ) ≤ logb 2 (6 * sc / ρ) :=
    logb_le_logb_of_le (by norm_num) (by positivity)
      (div_le_div_of_nonneg_right (by linarith) hρ0.le)
  have h := hexp S hS
  have hp6 : 0 < ρ ^ 6 := by positivity
  have h2 : (b : ℝ) * 580 * S.card ≤ ρ ^ 6 * (D - logb 2 (6 * S.card / ρ)) * S.card := by
    apply mul_le_mul_of_nonneg_right _ hS1.le
    refine hb.trans (mul_le_mul_of_nonneg_left (by linarith) hp6.le)
  have h3 : ρ ^ 6 * (D - logb 2 (6 * S.card / ρ)) * S.card ≤ 580 * bdryTo S (F \ S) := by
    have : ρ ^ 6 * (S.card * (D - logb 2 (6 * S.card / ρ))) ≤
        ρ ^ 6 * (580 / ρ ^ 6 * bdryTo S (F \ S)) := mul_le_mul_of_nonneg_left h hp6.le
    have e : ρ ^ 6 * (580 / ρ ^ 6 * (bdryTo S (F \ S) : ℝ)) = 580 * bdryTo S (F \ S) := by
      field_simp
    linarith
  have : (b : ℝ) * S.card ≤ bdryTo S (F \ S) := by nlinarith
  exact_mod_cast this

end X1362
