import X1362.PF2
import X1362.ChartMap
import X1362.FR9

/-!
# The output of the survivor and reserve sections

`X1362-proof.md` l. 2878–3166 and main-proof l. 64–70: "one actual open
forest, a wholly exposed reserve, exact balance of the exposed parities in
each slab, and the outward assignments on every qualifying source set of
that same forest". `SurvReady` records this output on `Q_n` for a given
axis `j`, in the coordinates of the background set `Ob` and the outer set
`O ⊇ Ob` (with `j` an inner coordinate). It is the interface between the
survivor assembly and the repair, clock and finish stages.
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ}

/-- The parity sign of a label. -/
noncomputable def psg (u : Cube n) : ℤ := by classical exact if IsEven u then 1 else -1

open Classical in
/-- **The survivor output** for the axis `j`, with sizes `D = |Ob|`, `D + t = |O|`, the
reserve degree bounds `sF₀ ≤ flagD ≤ sF`, the reserve expansion `(b, sc)`, the
selected size bound `Jmax`, the outer-axis lightness `lamO`, and the assignment parameters: source sets up to `sX`,
demand `dem`, target cap `u`, arc cap `κ`. -/
def SurvReady (M : (cubeGraph n).Subgraph) (j : Fin n) (D t sF₀ sF b sc Jmax sX : ℕ)
    (ηr dem u κ lamO : ℝ) : Prop :=
  ∃ (Ob O : Finset (Fin n)) (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (F : Finset (Cube Ob.card))
    (J : SimpleGraph (Cube n)),
    Ob.card = D ∧ O.card = D + t ∧ inO O j₀ = j ∧
    -- the outer axes are light for `M` (heavy axes are moved into the buffer)
    (∀ i : Fin O.card, ((univ.filter fun x : Cube n => M.Adj x (flip (outO O i) x)).card : ℝ) ≤ lamO * 2 ^ n) ∧
    -- the reserve
    (∀ x, sF₀ ≤ (flagD F x).card ∧ (flagD F x).card ≤ sF) ∧
    (∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S)) ∧
    ((univ.filter fun u : Cube n => (splitO Ob u).1 ∈ F).card : ℝ) ≤ ηr * 2 ^ n ∧
    -- the actual forest `M ⊔ J`
    IsMatchingGraph J ∧ J ≤ cubeGraph n ∧ (∀ x y, J.Adj x y → ¬ M.spanningCoe.Adj x y) ∧
    (M.spanningCoe ⊔ J).IsAcyclic ∧ (∀ v, (∃ y, M.spanningCoe.Adj v y) ∨ ∃ y, J.Adj v y) ∧
    J.edgeFinset.card ≤ Jmax ∧
    -- the reserve is wholly exposed (old holes there are ends of their rearmed arms)
    (∀ v, (splitO Ob v).1 ∈ F → v ∈ exposedBy M.spanningCoe J) ∧
    -- exact balance of the exposed parities in each slab
    (∀ s : Bool, ∑ v ∈ univ.filter (fun v : Cube n => v j = s),
      (if v ∈ exposedBy M.spanningCoe J then psg v else 0) = 0) ∧
    -- strict outward assignments from every small live nonreserve source class
    (∀ (s : Bool) (p : Bool) (X : Finset (Cube n)),
      (∀ x ∈ X, x ∈ exposedBy M.spanningCoe J ∧ (splitO Ob x).1 ∉ F ∧ x j = s ∧ decide (IsEven x) = p) →
      X.card ≤ sX →
      ∃ g : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph n).Adj x y ∧ y j = x j ∧
          y ∈ exposedBy M.spanningCoe J ∧ (splitO Ob y).1 ∉ F ∧
          ¬ (endPairing (M.spanningCoe ⊔ J) (exposedBy M.spanningCoe J)).Adj x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u))

end X1362
