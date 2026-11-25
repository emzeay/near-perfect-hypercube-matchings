import X1362.FR8

/-!
# Flat reserve, part 9: the section output in the form used by the repair

`X1362-proof.md` l. 2695–2876. **`flat_reserve_out`** packages the flat
reserve for the repair section (`RepairHyp`, `repair_section`):
* `hsF`: `|flagD F x| ≤ ⌊2ρD⌋₊` at every address (and `≥ ρD/2`);
* `hres`: the reserve labels of the box chart `Q_D □ Q_R` number at most
  `2 (m+1) ρ 2^(D+R)` (reserve volume `O(ρ)` of the total);
* `hresx`: for all `b sc` with `580 b ≤ ρ⁶ (D - log₂(6 sc/ρ))`, every
  `S ⊆ F` with `|S| ≤ sc` has `b |S| ≤ bdryTo S (F \ S)`;
* the tag tests `|A v ∩ F| < kt`;
* the further counting functionals `j < m` (e.g. `J` edges meeting the
  reserve, guard groups meeting it): at most `2 (m+1) ρ Σ_b |B b|`;
* the weights `resW F T` with the exact weighted degree `D + R` and
  `ω = ⌊2ρD⌋₊ / |T|` (`reserve_weights`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

open Finset Real

variable {D R : ℕ}

lemma card_reserve_labels (F : Finset (Cube D)) :
    (univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card = F.card * 2 ^ R := by
  have : (univ.filter fun q : Cube D × Cube R => q.1 ∈ F) = F ×ˢ (univ : Finset (Cube R)) := by
    ext q; simp
  rw [this, card_product, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **The flat reserve, as consumed by the repair section.** -/
theorem flat_reserve_out {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 6 ≤ D)
    {τ : Type*} [Fintype τ] [DecidableEq τ] (A : τ → Finset (Cube D)) (aMax : ℕ)
    (haMax : ∀ v, (A v).card ≤ aMax)
    (Γt : ℕ) (hΓt : ∀ z, (univ.filter fun v => z ∈ A v).card ≤ Γt) (kt : ℕ)
    {q₁ q₂ : ℝ} (hq1 : 2 * Real.exp (-(ρ ^ 2 * D / 2)) ≤ q₁)
    (hq2 : Real.exp (-((((D : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * D)) ≤ q₁)
    (hq3 : ((aMax.choose kt : ℕ) : ℝ) * ρ ^ kt ≤ q₂) (hq₁1 : 2 * q₁ < 1) (hq₂1 : 2 * q₂ < 1)
    (hsmall : 2 * q₁ * (((4 * D + aMax) * (D + 3 * D ^ 3 + 4 * D ^ 4) : ℕ) : ℝ) +
      2 * q₂ * (((4 * D + aMax) * Γt : ℕ) : ℝ) ≤ 1 / 2)
    {m : ℕ} {β : Type*} (items : Fin m → Finset β) (B : β → Finset (Cube D))
    (T : Finset (Fin R)) (hT : 0 < T.card) :
    ∃ F : Finset (Cube D),
      (∀ x, ρ * D / 2 ≤ ((flagD F x).card : ℝ) ∧ (flagD F x).card ≤ ⌊2 * ρ * D⌋₊) ∧
      (((univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card : ℝ) ≤
        (m + 1) * 2 * ρ * 2 ^ (D + R)) ∧
      (∀ b sc : ℕ, (b : ℝ) * 580 ≤ ρ ^ 6 * (D - logb 2 (6 * sc / ρ)) →
        ∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S)) ∧
      (∀ v, ((A v).filter fun z => z ∈ F).card < kt) ∧
      (∀ j, (((items j).filter fun b => ∃ z ∈ B b, z ∈ F).card : ℝ) ≤
        (m + 1) * 2 * ρ * ∑ b ∈ items j, ((B b).card : ℝ)) ∧
      (∀ u v, resW F T u v = resW F T v u) ∧
      (∀ u v, resW F T u v ≠ 0 → u.1 ∉ F ∧ v.1 ∉ F ∧ (boxHost D R).Adj u v) ∧
      (∀ u v, u.1 ∉ F → v.1 ∉ F → (boxHost D R).Adj u v → 1 ≤ resW F T u v) ∧
      (∀ u v, resW F T u v ≤ 1 + (⌊2 * ρ * D⌋₊ : ℝ) / T.card) ∧
      (∀ v : Cube D × Cube R, v.1 ∉ F → ∑ u, resW F T v u = D + R) := by
  classical
  -- the volume functional together with the given ones
  let items' : Fin (m + 1) → Finset (Cube D ⊕ β) :=
    Fin.cons (univ.map Function.Embedding.inl) fun j => (items j).map Function.Embedding.inr
  let B' : Cube D ⊕ β → Finset (Cube D) := Sum.elim (fun x => {x}) B
  obtain ⟨F, hdeg, hexp, htag, hfun⟩ := flat_reserve hρ0 hρ1 hD A aMax haMax Γt hΓt kt
    hq1 hq2 hq3 hq₁1 hq₂1 hsmall items' B'
  have hdegN : ∀ x, ρ * D / 2 ≤ ((flagD F x).card : ℝ) ∧ (flagD F x).card ≤ ⌊2 * ρ * D⌋₊ :=
    fun x => ⟨(hdeg x).1, Nat.le_floor (hdeg x).2⟩
  have hw := reserve_weights F T hT ⌊2 * ρ * D⌋₊ (fun x => (hdegN x).2)
  refine ⟨F, hdegN, ?_, flat_reserve_hresx F hρ0 hexp, htag, ?_, hw⟩
  · -- volume
    have h0 := hfun 0
    simp only [items', Fin.cons_zero, B'] at h0
    rw [filter_map, card_map, sum_map] at h0
    simp only [Function.Embedding.inl_apply, Sum.elim_inl, mem_singleton, exists_eq_left,
      card_singleton, Nat.cast_one, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h0
    rw [card_reserve_labels, Nat.cast_mul]
    have hF : (F.card : ℝ) = ((univ.filter fun x : Cube D => x ∈ F).card : ℝ) := by
      congr 2; ext x; simp
    rw [hF, pow_add]
    push_cast at h0 ⊢
    have h2R : (0 : ℝ) ≤ 2 ^ R := by positivity
    calc ((univ.filter fun x : Cube D => x ∈ F).card : ℝ) * 2 ^ R
        ≤ ((m : ℝ) + 1) * 2 * ρ * 2 ^ D * 2 ^ R :=
          mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by congr 2; ext x; simp [B'])) h0) h2R
      _ = _ := by ring
  · intro j
    have h := hfun j.succ
    simp only [items', Fin.cons_succ, B'] at h
    rw [filter_map, card_map, sum_map] at h
    simp only [Function.Embedding.inr_apply, Sum.elim_inr] at h
    push_cast at h
    exact h

end X1362
