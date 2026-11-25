import X1362

/-!
# Near-perfect matchings in large hypercubes

The main theorem uses the manuscript's cutoff, with a separate parameter
for the exponent deficit. Published results are explicit hypotheses.
-/

namespace NearPerfectHypercubeMatchings

open SimpleGraph

/-- The vertices of the $n$-dimensional hypercube. -/
abbrev Cube (n : ℕ) := X1362.Cube n

/-- The graph on binary strings with adjacency given by one bit flip. -/
abbrev cubeGraph (n : ℕ) : SimpleGraph (Cube n) := X1362.cubeGraph n

/-- Vertices incident with no edge of the matching. -/
noncomputable abbrev uncoveredVertices {n : ℕ} (M : (cubeGraph n).Subgraph) :
    Finset (Cube n) :=
  X1362.holes M

/-- A vertex has even parity when its binary string has an even number of ones. -/
abbrev IsEvenVertex {n : ℕ} (v : Cube n) : Prop := X1362.IsEven v

/-- Fink's perfect-pairing theorem for intact cubes. -/
abbrev FinkPerfectPairing : Prop := X1362.FinkPerfectPairing

/-- Fink and Mütze's extension theorem for cubes with two opposite-parity faults. -/
abbrev FinkMutzeTwoFault : Prop := X1362.FinkMutzeTwoFault

/-- Haxell's independent-transversal theorem for finite graphs. -/
abbrev HaxellIndependentTransversal : Prop := X1362.HaxellIT

/-- Bonami–Beckner hypercontractivity on the cube. -/
abbrev BonamiBecknerHypercontractivity : Prop := X1362.BonamiBeckner

/-- Win's bounded-degree spanning-tree theorem in its toughness form. -/
abbrev WinBoundedDegreeSpanningTree : Prop := X1362.WinTree

/-- Brouwer's fixed-point theorem for finite-dimensional compact convex sets. -/
abbrev BrouwerFixedPoint : Prop := X1362.BrouwerConvex

/-- In sufficiently large cubes, every matching within the stated hole bound
extends to a Hamiltonian cycle. The cycle contains each prescribed edge. -/
theorem near_perfect_matching_extends_to_hamiltonian_cycle
    (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault)
    (hHaxell : HaxellIndependentTransversal) (hBonamiBeckner : BonamiBecknerHypercontractivity)
    (hWin : WinBoundedDegreeSpanningTree) (hBrouwer : BrouwerFixedPoint) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ M : (cubeGraph n).Subgraph, M.IsMatching →
      let δ := (n : ℝ) ^ (-ε)
      (((uncoveredVertices M).filter fun x => IsEvenVertex x).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) - δ * n) →
      (((uncoveredVertices M).filter fun x => ¬ IsEvenVertex x).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) - δ * n) →
      ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
        p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges := by
  obtain ⟨ε, hε, n₀, h⟩ := X1362.x1362_of_supply hFink hFM hHaxell hBonamiBeckner hWin
    (by norm_num : (0 : ℝ) ≤ 2) (X1362.survSupply_holds hBrouwer)
  let ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε (by norm_num)
  have hε'₁ : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨ε', hε', hε'₁, max n₀ 2, ?_⟩
  intro n hn M hM
  dsimp only
  intro hEven hOdd
  have hn₂ : 2 ≤ n := (le_max_right n₀ 2).trans hn
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hpow : (n : ℝ) ^ (1 - ε') = (n : ℝ) ^ (-ε') * n := by
    rw [show 1 - ε' = -ε' + 1 by ring, Real.rpow_add hnPos, Real.rpow_one]
  have hExp : 1 - ε ≤ 1 - ε' := sub_le_sub_left (min_le_left _ _) _
  have hBound :
      (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ (-ε') * n) ≤ (2 : ℝ) ^ ((n : ℝ) - (n : ℝ) ^ (1 - ε)) := by
    rw [← hpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le hn₁ hExp) _)
  exact h n ((le_max_left n₀ 2).trans hn) M hM (hEven.trans hBound) (hOdd.trans hBound)

end NearPerfectHypercubeMatchings
