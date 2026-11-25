import X1362.ForestExpand
import X1362.Main

/-!
# Assembly of the high-hole branch from a finish-ready forest

`main-proof.md` l. 57–110 (the last paragraph). The earlier sections of the
high-hole range produce an open path forest `Fp ⊇ M` of `Q_n`. Its ends are
the live labels of a box `Q_d □ Q_m`, given by an outer coordinate set `O`,
with erased rows `U` and faults `A`. Its end-pairing `P` satisfies the
hypotheses of the directed finish (`FinishInput`). The directed finish then
gives a companion, and `forest_ham` turns `Fp` and the companion into a
Hamilton cycle containing `M`.
-/

namespace X1362

open SimpleGraph Finset

/-- The hypotheses of `directed_finish`, for the constants `β`, `C`. -/
structure FinishInput (β C : ℝ) (d m : ℕ) (U : Finset (Cube d)) (A : Cube d → Finset (Cube m))
    (P : SimpleGraph (Cube d × Cube m)) : Prop where
  pairing : IsPairingOn (liveU U A) P
  faults : ∀ x, x ∉ U → (A x).card ≤ 2
  bal : ∀ k, ∑ x : SurvRow U, rowMoment x.1 (A x.1) k = 0
  rest : ∃ (a₀ γ : ℝ) (sc M Kc Atot ρ Δ L Rep T₀ : ℕ) (B : Finset (Fin m)),
    (∀ X : Finset (Cube d), Disjoint X U → X.card ≤ sc → a₀ * d * X.card ≤ survBdry U X) ∧
    (∀ i : Fin d, (16 * pairsDir P i : ℝ) ≤ β * 2 ^ d * 2 ^ m) ∧
    1 ≤ d ∧ 4 ≤ m ∧ U.card + 2 ≤ 2 ^ d ∧
    28 ≤ a₀ * d ∧ 28 ≤ γ * d ∧ 0 < γ ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
    Real.logb 2 M ≤ (1 - γ) * d ∧ 28 * sc + 2 * d * U.card ≤ γ * d * sc ∧
    2 ≤ Kc * a₀ ∧ 2 ≤ Kc * γ ∧
    (Atot : ℝ) ≤ 2 * Kc * (M / (2 * Real.pi * √d) - U.card) ∧
    2 * ∑ x : SurvRow U, (A x.1).card ≤ Atot ∧
    L = 2 * (Kc * 2 + 2) + 8 * (Kc * 8 + 8) ∧ Rep = L + 2 ∧
    T₀ = 2 + 2 * (L + 2 * m * Rep) + 4 * Δ ∧
    64 * (16 * (L + 2 * m * Rep) * (hball (fun _ : Fin m => false) ρ).card + 4) ≤ 2 ^ m ∧
    2 * d * U.card ≤ sc ∧ 3 ≤ Δ ∧ 2 + 1 / a₀ ≤ (Δ : ℝ) - 2 ∧
    B.card ≤ ρ ∧ 16 < B.card ∧ C * (3 * √((Bᶜ).card + 1) + Real.log (T₀ + 2)) ≤ B.card ∧
    T₀ + 4 ≤ 2 ^ m ∧ 2 * T₀ < 2 ^ (Bᶜ).card

/-- **The directed finish, from its input.** -/
theorem directed_finish_input (hBB : BonamiBeckner) (hHax : HaxellIT) (hWin : WinTree)
    (h11 : Theorem11) :
    ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (d m : ℕ) (U : Finset (Cube d)) (A : Cube d → Finset (Cube m))
      (P : SimpleGraph (Cube d × Cube m)), FinishInput β C d m U A P →
      ∃ F, IsCompanionOn (boxHost d m) (liveU U A) P F := by
  obtain ⟨β, hβ, C, hC, h⟩ := directed_finish hBB hHax hWin h11
  refine ⟨β, hβ, C, hC, fun d m U A P hin => ?_⟩
  obtain ⟨hP, hA, hbal, a₀, γ, sc, M, Kc, Atot, ρ, Δ, L, Rep, T₀, B, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11', h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩ := hin
  exact h d m U A P hP hA hbal a₀ γ sc M Kc Atot ρ Δ L Rep T₀ B h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11' h12
    h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28

/-- A finish-ready forest for a matching `M` of `Q_n`. -/
def FinishReady (β C : ℝ) (n : ℕ) (M : (cubeGraph n).Subgraph) : Prop :=
  ∃ (O : Finset (Fin n)) (Fp P : SimpleGraph (Cube n)) (Ends : Finset (Cube n))
    (U : Finset (Cube O.card)) (A : Cube O.card → Finset (Cube (n - O.card))),
    PathData Fp P Ends ∧ Fp ≤ cubeGraph n ∧ (∀ u v, M.Adj u v → Fp.Adj u v) ∧
    Ends.map (splitO O).toEmbedding = liveU U A ∧
    FinishInput β C O.card (n - O.card) U A (P.comap (splitO O).symm)

/-- **A finish-ready forest gives a Hamilton cycle containing `M`.** -/
theorem ham_of_finishReady (hBB : BonamiBeckner) (hHax : HaxellIT) (hWin : WinTree)
    (h11 : Theorem11) :
    ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (n : ℕ) (M : (cubeGraph n).Subgraph), FinishReady β C n M →
      ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
        p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges := by
  classical
  obtain ⟨β, hβ, C, hC, hfin⟩ := directed_finish_input hBB hHax hWin h11
  refine ⟨β, hβ, C, hC, fun n M hR => ?_⟩
  obtain ⟨O, Fp, P, Ends, U, A, hD, hFp, hM, hmap, hin⟩ := hR
  obtain ⟨F', hF'⟩ := hfin _ _ U A _ hin
  set φ := (splitO O).symm.toEmbedding
  have hmap' : (liveU U A).map φ = Ends := by
    rw [← hmap, Finset.map_map]
    convert map_refl (s := Ends) using 2
    ext u; simp [φ]
  have hL : IsPairingOn ((liveU U A).map φ) P := by rw [hmap']; exact hD.pairing
  have hcomp := companion_map φ (boxHost O.card (n - O.card)) (cubeGraph n)
    (fun p q h => ((splitIsoO O).symm.map_adj_iff).mpr h) hL hF'
  rw [hmap'] at hcomp
  haveI : Nonempty (Cube n) := ⟨fun _ => false⟩
  obtain ⟨a, p, hp, hpe⟩ := forest_ham hD hFp hcomp
  exact ⟨a, p, hp, fun u v huv => hpe u v (hM u v huv)⟩

/-- The finish-ready claim for the high-hole range, at constants `β`, `C`. -/
def HighReady (β C ε : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ∀ M : (cubeGraph n).Subgraph, IsMaximalMatching M → ∀ k : ℕ,
    ((holes M).filter fun x => IsEven x).card = k → n < 128 * k →
    (k : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (1 - ε)) → FinishReady β C n M

/-- **The remaining internal claim** of the high-hole range: for any constants
`β, C > 0` (those of Lemma 8 and Theorem 11), the earlier sections give a
finish-ready forest. -/
def HighReadyAll : Prop :=
  ∀ β > (0 : ℝ), ∀ C > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ n₀ : ℕ, 512 ≤ n₀ ∧ HighReady β C ε n₀

/-- **X1362 from the finish-ready claim.** -/
theorem x1362_of_highReady (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) (hHax : HaxellIT)
    (hBB : BonamiBeckner) (hWin : WinTree) (hR : HighReadyAll) : X1362Statement := by
  obtain ⟨β, hβ, C, hC, hham⟩ := ham_of_finishReady hBB hHax hWin (theorem11_holds hFink hFM hHax hBB)
  obtain ⟨ε, hε, n₀, hn₀, hready⟩ := hR β hβ C hC
  refine x1362_of_highHole hFink hFM hε hn₀ ?_
  intro n hn M hM k hk hk1 hk2
  exact hham n M (hready n hn M hM k hk hk1 hk2)

end X1362
