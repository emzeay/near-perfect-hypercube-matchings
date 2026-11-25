import X1362.ClockGlue
import X1362.CN5

/-!
# A finish-ready forest from the clock input, with the numerics discharged

`finishReady_of_clock` with all its numerical hypotheses supplied by
`clock_finish_numerics` (**`finishReady_of_clock_num`**). What remains are the
combinatorial hypotheses: the clock input `ClockIn`, `havail`, the surviving-row
certificate `hsurv` up to size `sc = 2 d |U|`, and the pairs bound
`32 pairsDir P i ≤ β 2^n` in every outer direction; together with the size
bounds `Cm log₂(1/δ) ≤ m ≤ Cm log₂(1/δ) + 1`, `|U| ≤ 2^{n-δn/2}`, `g ≥ δ^K n`,
`η n δ^K ≤ 1`, `δ^K ≤ ε₀ 2^m`, `ε₀ ≤ 1`, `δ^K ≤ a₀ ≤ 1`.
-/

namespace X1362

open Finset SimpleGraph

open Classical in
/-- **A finish-ready forest from the clock input, numerics discharged.** -/
theorem finishReady_of_clock_num (hHax : HaxellIT) (K : ℕ) (hK : 1 ≤ K) {β C : ℝ} (hβ : 0 < β)
    (hC : 0 < C) :
    ∃ Cm₀ : ℝ, 0 < Cm₀ ∧ ∀ Cm : ℝ, Cm₀ ≤ Cm → ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ δ : ℝ, δ = (n : ℝ) ^ (-ε) →
    ∀ (M : (cubeGraph n).Subgraph) (O : Finset (Fin n))
      {Fp P : SimpleGraph (Cube O.card × Cube (n - O.card))} {W : Finset (Cube O.card × Cube (n - O.card))}
      {U Rv : Finset (Cube O.card)} {J : Finset (Fin (n - O.card))}
      {w : Cube O.card × Cube (n - O.card) → Cube O.card × Cube (n - O.card) → ℝ} {η ε₀ : ℝ} {g : ℕ}
      (a₀ : ℝ),
      ClockIn Fp P W U Rv J w η ε₀ g →
      (∀ u v, M.Adj u v → Fp.Adj (splitO O u) (splitO O v)) →
      Cm * Real.logb 2 (1 / δ) ≤ (n - O.card : ℕ) → ((n - O.card : ℕ) : ℝ) ≤ Cm * Real.logb 2 (1 / δ) + 1 →
      (U.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) → δ ^ K * n ≤ g →
      0 < η → η * n * δ ^ K ≤ 1 → δ ^ K ≤ ε₀ * 2 ^ (n - O.card) → ε₀ ≤ 1 → δ ^ K ≤ a₀ → a₀ ≤ 1 →
      (∀ i, i ∉ J → ∀ s : ℤ, (s = 1 ∨ s = -1) →
        8 * (n - O.card + 1) * (W.filter fun q => q.1 ∈ U).card < (rowsAvail P U i s).card) →
      (∀ X : Finset (Cube O.card), Disjoint X U → X.card ≤ 2 * O.card * U.card →
        a₀ * O.card * X.card ≤ survBdry U X) →
      (∀ i : Fin O.card, 32 * (pairsDir P i : ℝ) ≤ β * 2 ^ O.card * 2 ^ (n - O.card)) →
      FinishReady β C n M := by
  obtain ⟨Cm₀, hCm₀, hnum⟩ := clock_finish_numerics K hK hβ hC
  refine ⟨Cm₀, hCm₀, fun Cm hCm => ?_⟩
  obtain ⟨ε₁, hε₁, hnum⟩ := hnum Cm hCm
  refine ⟨ε₁, hε₁, fun ε hε hεε => ?_⟩
  obtain ⟨n₀, hnum⟩ := hnum ε hε hεε
  refine ⟨n₀, fun n hn δ hδ M O Fp P W U Rv J w η ε₀ g a₀ h hM hm1 hm2 hU hg hη hηn hε₀ hε₀1 ha₀ ha₀1
    havail hsurv hpairs => ?_⟩
  have hdm : O.card + (n - O.card) = n := by
    have := O.card_le_univ; rw [Fintype.card_fin] at this; omega
  have ha : (W.filter fun q => q.1 ∈ U).card ≤ U.card * 2 ^ (n - O.card) := by
    have hsub : (W.filter fun q => q.1 ∈ U) ⊆ U ×ˢ (univ : Finset (Cube (n - O.card))) := by
      intro q hq; exact mem_product.mpr ⟨(mem_filter.mp hq).2, mem_univ _⟩
    have := card_le_card hsub
    rw [card_product, card_univ] at this
    simpa [Fintype.card_fun] using this
  obtain ⟨⟨L, τ, hL0, hτκ, hL, h2τ, h3τ, hnm⟩, ⟨γ, sc, Mb, Kc, ρ, Δ, Lf, Rep, T₀, B, hsc, hpr, r1, r2, r3,
    r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24,
    r25⟩⟩ := hnum n hn δ hδ O.card (n - O.card) U.card _ g η ε₀ a₀ hdm hm1 hm2 hU ha hg hη hηn hε₀ hε₀1
      ha₀ ha₀1
  have : NeZero L := ⟨by omega⟩
  have hε0 : 0 ≤ ε₀ := by
    have hδ0 : 0 ≤ δ := by rw [hδ]; exact Real.rpow_nonneg (Nat.cast_nonneg n) _
    have : 0 ≤ δ ^ K := pow_nonneg hδ0 K
    by_contra h0; push Not at h0
    have : ε₀ * 2 ^ (n - O.card) < 0 := mul_neg_of_neg_of_pos h0 (by positivity)
    linarith
  subst hsc
  exact finishReady_of_clock hHax M O h hM (by omega) hη hε0 hτκ hL h2τ h3τ hnm havail a₀ γ
    (2 * O.card * U.card) Mb Kc ρ Δ Lf Rep T₀ B hsurv (fun i => hpr _ (hpairs i)) r1 r2 r3 r4 r5 r6 r7 r8
    r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25

end X1362
