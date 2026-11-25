import X1362.RepairGrowth

/-!
# The cut condition for the diffuse repair

`X1362-proof.md` l. 3318–3349. With `κ = K / L0` put
`G(S, T) = |T| + κ e(S, T̄) - |S|`. The case analysis of the manuscript gives
`G(S, T) ≥ q min(|S|, N_ℓ - |S|)`:

* `|S| ≤ s₀`: the small-set estimate `G ≥ δ₄ |S|`;
* `|O \ T| ≤ s₀`: the reversed estimate `G ≥ δ₄ |O \ T|`, or directly
  `G ≥ |T| - |S|`;
* otherwise the smaller combined side `s` exceeds `s₀`; then the cardinality
  term (`Δ < -lam₁ s`), the absolute forward-cut bound (`-lam₁ s ≤ Δ < lam₂ s`), or
  weighted regularity (`Δ ≥ lam₂ s`).

Here `lam₁ = c₁ / n` and `lam₂ = C₁ / n`. The estimates are hypotheses; this file
checks the case analysis and the numerics, and produces the `hcut` input of
`diffuse_repair_q`.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The cut condition from the case estimates.** -/
theorem hcut_of_cases (col : V → Bool) (H : SimpleGraph V) (K L0 : ℕ) (hL0 : 0 < L0)
    {q δ₄ s₀ lam₁ lam₂ c₂ ω Nw X ε : ℝ}
    (hsmallS : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      (S.card : ℝ) ≤ s₀ → δ₄ * S.card ≤ T.card + (K / L0 : ℝ) * eB H S T - S.card)
    (hsmallT : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      (((univ.filter fun v => col v = false) \ T).card : ℝ) ≤ s₀ →
      δ₄ * ((univ.filter fun v => col v = false) \ T).card ≤ T.card + (K / L0 : ℝ) * eB H S T - S.card)
    (hfwd : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      ∀ s : ℝ, s ≤ (S.card : ℝ) + T.card →
        s ≤ ((univ.filter fun v => col v = true) \ S).card + ((univ.filter fun v => col v = false) \ T).card →
        s₀ < s → -(lam₁ * s) ≤ (S.card : ℝ) - T.card → c₂ * s ≤ eB H S T)
    (hreg : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      Nw * ((S.card : ℝ) - T.card) ≤
        (1 + ω) * (eB H S T + min (S.card : ℝ) ((univ.filter fun v => col v = false) \ T).card + X))
    (hshores : (univ.filter fun v => col v = true).card = (univ.filter fun v => col v = false).card)
    (hδ : 0 ≤ δ₄) (hq0 : 0 ≤ q) (hqδ : q ≤ δ₄ / 2) (hq2 : q ≤ 1 / 2) (hlam₁ : q ≤ lam₁) (hlam₂ : 0 < lam₂)
    (hω : 0 ≤ ω) (hs₀ : 0 ≤ s₀) (hX : X ≤ ε * s₀) (hε : 0 ≤ ε)
    (hfc : q ≤ (K / L0 : ℝ) * c₂ - lam₂)
    (hrg1 : 1 ≤ (K / L0 : ℝ) * (Nw / (1 + ω) - (1 + ε) / lam₂))
    (hrg2 : q ≤ lam₂ * ((K / L0 : ℝ) * (Nw / (1 + ω) - (1 + ε) / lam₂) - 1)) :
    ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) → S.Nonempty →
      L0 * S.card + L0 * growthF q (univ.filter fun v => col v = true).card S.card ≤
        L0 * T.card + K * eB H S T := by
  intro S T hS hT _
  set E := univ.filter fun v => col v = true
  set O := univ.filter fun v => col v = false
  set κ : ℝ := (K / L0 : ℝ)
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast hL0
  have hκ0 : 0 ≤ κ := by positivity
  set a : ℝ := (S.card : ℝ)
  set b : ℝ := (T.card : ℝ)
  set e : ℝ := (eB H S T : ℝ)
  have he0 : 0 ≤ e := by positivity
  have hSE : S ⊆ E := fun v hv => mem_filter.mpr ⟨mem_univ _, hS v hv⟩
  have hTO : T ⊆ O := fun v hv => mem_filter.mpr ⟨mem_univ _, hT v hv⟩
  set Nl : ℝ := (E.card : ℝ)
  have hA : ((E \ S).card : ℝ) = Nl - a := by
    rw [card_sdiff_of_subset hSE, Nat.cast_sub (card_le_card hSE)]
  have hB : ((O \ T).card : ℝ) = Nl - b := by
    have hEO : (E.card : ℝ) = O.card := by exact_mod_cast hshores
    rw [card_sdiff_of_subset hTO, Nat.cast_sub (card_le_card hTO), ← hEO]
  set m : ℝ := min a (Nl - a)
  have hm0 : 0 ≤ m := le_min (by positivity) (by rw [← hA]; positivity)
  -- the real claim
  have hG : q * m ≤ b + κ * e - a := by
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := by positivity
    have hA0 : 0 ≤ Nl - a := by rw [← hA]; positivity
    have hB0 : 0 ≤ Nl - b := by rw [← hB]; positivity
    have hmA : m ≤ a := min_le_left _ _
    have hmB : m ≤ Nl - a := min_le_right _ _
    by_cases h1 : a ≤ s₀
    · have := hsmallS S T hS hT h1
      nlinarith
    by_cases h2 : ((O \ T).card : ℝ) ≤ s₀
    · have := hsmallT S T hS hT h2
      rw [hB] at this
      by_cases h3 : (Nl - a) / 2 ≤ Nl - b
      · nlinarith
      · push Not at h3
        nlinarith
    push Not at h1 h2
    rw [hB] at h2
    set s : ℝ := min (a + b) ((Nl - a) + (Nl - b))
    have hs1 : s ≤ a + b := min_le_left _ _
    have hs2 : s ≤ (Nl - a) + (Nl - b) := min_le_right _ _
    have hss : s₀ < s := lt_min (by linarith) (by linarith)
    have hms : m ≤ s := le_min (by linarith) (by linarith)
    by_cases h4 : a - b < -(lam₁ * s)
    · nlinarith
    push Not at h4
    by_cases h5 : a - b < lam₂ * s
    · have := hfwd S T hS hT s hs1 (by rw [hA, hB]; exact hs2) hss h4
      have hκe : κ * (c₂ * s) ≤ κ * e := mul_le_mul_of_nonneg_left this hκ0
      nlinarith
    push Not at h5
    have hr := hreg S T hS hT
    rw [hB] at hr
    have hmin : min a (Nl - b) ≤ s := le_trans (min_le_min_left _ (le_refl _)) (le_min
      (le_trans (min_le_left _ _) (by linarith)) (le_trans (min_le_right _ _) (by linarith)))
    have hs_le : s ≤ (a - b) / lam₂ := by rw [le_div_iff₀ hlam₂]; linarith
    have hΔ0 : 0 ≤ a - b := le_trans (by positivity) h5
    -- `e ≥ γ Δ`
    set γ := Nw / (1 + ω) - (1 + ε) / lam₂
    have h1ω : 0 < 1 + ω := by linarith
    have hXs : X ≤ ε * s := le_trans hX (mul_le_mul_of_nonneg_left hss.le hε)
    have he : γ * (a - b) ≤ e := by
      have h6 : Nw * (a - b) / (1 + ω) ≤ e + min a (Nl - b) + X := by
        rw [div_le_iff₀ h1ω]; linarith
      have h7 : min a (Nl - b) + X ≤ (1 + ε) * ((a - b) / lam₂) :=
        calc min a (Nl - b) + X ≤ (1 + ε) * s := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left hs_le (by linarith)
      have h8 : γ * (a - b) = Nw * (a - b) / (1 + ω) - (1 + ε) * ((a - b) / lam₂) := by
        simp only [γ]; ring
      linarith
    have hκe : κ * (γ * (a - b)) ≤ κ * e := mul_le_mul_of_nonneg_left he hκ0
    have h9 : lam₂ * m ≤ a - b := le_trans (mul_le_mul_of_nonneg_left hms hlam₂.le) h5
    have h10 : q * m ≤ (κ * γ - 1) * (a - b) := by
      have h11 := mul_le_mul_of_nonneg_right hrg2 hm0
      have h12 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ κ * γ - 1 by linarith)
      have e1 : lam₂ * (κ * γ - 1) * m = (κ * γ - 1) * (lam₂ * m) := by ring
      linarith
    have e2 : κ * (γ * (a - b)) = (κ * γ - 1) * (a - b) + (a - b) := by ring
    linarith
  -- back to the integer form
  have hfl : (growthF q E.card S.card : ℝ) ≤ q * m := by
    unfold growthF
    have hmin : ((min S.card (E.card - S.card) : ℕ) : ℝ) = m := by
      rw [Nat.cast_min, Nat.cast_sub (card_le_card hSE)]
    rw [hmin]
    exact Nat.floor_le (by positivity)
  have key : (L0 : ℝ) * a + L0 * (growthF q E.card S.card : ℝ) ≤ L0 * b + K * e := by
    have h1 : (L0 : ℝ) * (growthF q E.card S.card : ℝ) ≤ L0 * (b + κ * e - a) :=
      mul_le_mul_of_nonneg_left (hfl.trans hG) hL0r.le
    have h2 : (L0 : ℝ) * κ = K := by simp only [κ]; field_simp
    have e3 : (L0 : ℝ) * (b + κ * e - a) = L0 * b + (L0 * κ) * e - L0 * a := by ring
    rw [e3, h2] at h1
    linarith
  have key' : ((L0 * S.card + L0 * growthF q E.card S.card : ℕ) : ℝ) ≤
      ((L0 * T.card + K * eB H S T : ℕ) : ℝ) := by
    push_cast; exact key
  exact_mod_cast key'

end X1362
