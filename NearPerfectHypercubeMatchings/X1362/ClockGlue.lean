import X1362.ClockBridge
import X1362.ClockMix

/-!
# From the clock input to a finish-ready forest

`X1362-proof.md` l. 3430–3640. Given the input `ClockIn` of the clock
opening in the box `Q_d □ Q_m` of an outer coordinate set `O`, the clock
opening (`clock_open_box`) gives the final forest, faults and pairing. Its
size bounds feed the hypotheses of the directed finish. Together with the
surviving-row expansion of the erasure and the numerical conditions, this
gives `FinishReady` (**`finishReady_of_clock`**).
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ}

open Classical in
/-- **A finish-ready forest from the clock input.** -/
theorem finishReady_of_clock (hHax : HaxellIT) {β' C : ℝ} (M : (cubeGraph n).Subgraph) (O : Finset (Fin n))
    {Fp P : SimpleGraph (Cube O.card × Cube (n - O.card))} {W : Finset (Cube O.card × Cube (n - O.card))}
    {U Rv : Finset (Cube O.card)} {J : Finset (Fin (n - O.card))}
    {w : Cube O.card × Cube (n - O.card) → Cube O.card × Cube (n - O.card) → ℝ} {η ε₀ : ℝ} {g : ℕ}
    (h : ClockIn Fp P W U Rv J w η ε₀ g)
    (hM : ∀ u v, M.Adj u v → Fp.Adj (splitO O u) (splitO O v))
    (hm : 2 ≤ n - O.card) {L : ℕ} [NeZero L] {τ : ℝ} (hη : 0 < η) (hε : 0 ≤ ε₀)
    (hτκ : 2 ^ (n - O.card) * η < τ)
    (hL : Real.exp 1 * Real.exp (-(τ - 2 ^ (n - O.card) * η) ^ 2 / η) *
      ((((1 + (O.card + (n - O.card)) + (O.card + (n - O.card)) + 2 ^ (n - O.card) +
        2 ^ (n - O.card) * (O.card + (n - O.card))) *
        (6 + 2 * (O.card + (n - O.card)) + 4 * (O.card + (n - O.card))) : ℕ) : ℝ) + 2) ≤ 1)
    (h2τ : 2 * τ ≤ 1 / (2 * L) * ε₀) (h3τ : 3 * τ ≤ 1 / (2 * L))
    (hnum : 2 * (4 * (2 ^ (n - O.card) * (O.card * O.card)) + 8 * (O.card * O.card) + 1) ≤ L * (g * (g - 3)))
    (havail : ∀ i, i ∉ J → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      8 * (n - O.card + 1) * (W.filter fun q => q.1 ∈ U).card < (rowsAvail P U i s).card)
    -- the hypotheses of the directed finish, with `Atot = 8 (m + 1) |W ∩ U|`
    (a₀ γ : ℝ) (sc Mb Kc ρ Δ Lf Rep T₀ : ℕ) (B : Finset (Fin (n - O.card)))
    (hsurv : ∀ X : Finset (Cube O.card), Disjoint X U → X.card ≤ sc → a₀ * O.card * X.card ≤ survBdry U X)
    (hpairs : ∀ i : Fin O.card, ((16 * (pairsDir P i + 8 * (n - O.card + 1) * (W.filter fun q => q.1 ∈ U).card) : ℕ) : ℝ) ≤
      β' * 2 ^ O.card * 2 ^ (n - O.card))
    (r1 : 1 ≤ O.card) (r2 : 4 ≤ n - O.card) (r3 : U.card + 2 ≤ 2 ^ O.card)
    (r4 : 28 ≤ a₀ * O.card) (r5 : 28 ≤ γ * O.card) (r6 : 0 < γ) (r7 : 0 < a₀) (r8 : a₀ ≤ 1)
    (r9 : Real.logb 2 Mb ≤ (1 - γ) * O.card) (r10 : 28 * sc + 2 * O.card * U.card ≤ γ * O.card * sc)
    (r11 : 2 ≤ Kc * a₀) (r12 : 2 ≤ Kc * γ)
    (r13 : ((8 * (n - O.card + 1) * (W.filter fun q => q.1 ∈ U).card : ℕ) : ℝ) ≤
      2 * Kc * (Mb / (2 * Real.pi * √(O.card : ℝ)) - U.card))
    (r14 : Lf = 2 * (Kc * 2 + 2) + 8 * (Kc * 8 + 8)) (r15 : Rep = Lf + 2)
    (r16 : T₀ = 2 + 2 * (Lf + 2 * (n - O.card) * Rep) + 4 * Δ)
    (r17 : 64 * (16 * (Lf + 2 * (n - O.card) * Rep) * (hball (fun _ : Fin (n - O.card) => false) ρ).card + 4) ≤
      2 ^ (n - O.card))
    (r18 : 2 * O.card * U.card ≤ sc) (r19 : 3 ≤ Δ) (r20 : 2 + 1 / a₀ ≤ (Δ : ℝ) - 2)
    (r21 : B.card ≤ ρ) (r22 : 16 < B.card) (r23 : C * (3 * √((Bᶜ).card + 1) + Real.log (T₀ + 2)) ≤ B.card)
    (r24 : T₀ + 4 ≤ 2 ^ (n - O.card)) (r25 : 2 * T₀ < 2 ^ (Bᶜ).card) :
    FinishReady β' C n M := by
  obtain ⟨Fp', P', A, hPD, hle, hle', hA, hbal, hsum, hdir⟩ :=
    clock_open_box hHax hm h hη hε hτκ hL h2τ h3τ hnum havail
  set a := (W.filter fun q => q.1 ∈ U).card
  refine finishReady_of_box M O hPD hle' (fun u v huv => hle (hM u v huv)) ⟨hPD.pairing, hA, hbal, ?_⟩
  refine ⟨a₀, γ, sc, Mb, Kc, 8 * (n - O.card + 1) * a, ρ, Δ, Lf, Rep, T₀, B, hsurv, ?_, r1, r2, r3, r4, r5,
    r6, r7, r8, r9, r10, r11, r12, r13, ?_, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24, r25⟩
  · intro i
    have h1 : ((16 * pairsDir P' i : ℕ) : ℝ) ≤ ((16 * (pairsDir P i + 8 * (n - O.card + 1) * a) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 16 (hdir i)
    have h2 := hpairs i
    push_cast at h1 h2 ⊢
    exact h1.trans h2
  · have : 2 * ∑ x : SurvRow U, (A x.1).card ≤ 2 * ∑ x, (A x).card := by
      apply Nat.mul_le_mul_left
      calc ∑ x : SurvRow U, (A x.1).card = ∑ x ∈ univ.filter (fun x => x ∉ U), (A x).card := by
            rw [← sum_subtype (univ.filter fun x => x ∉ U) (fun x => by simp) (fun x => (A x).card)]
        _ ≤ ∑ x, (A x).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have : 2 * ∑ x, (A x).card ≤ 8 * (n - O.card + 1) * a := by
      have := hsum; nlinarith
    omega

end X1362
