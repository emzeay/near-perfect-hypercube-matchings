import X1362.SurvM2
import X1362.SZ1

/-!
# Survivor assembly: packaging into `SurvReady`

From the coordinates, the reserve with its properties, the final selected
matching with its forest properties, and the assignment conjunct, assemble
`SurvReady` (**`survReady_pack`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
/-- **Packaging the survivor output.** -/
theorem survReady_pack {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (D t sF₀ sF b sc Jmax sX : ℕ) (ηr dem u κ lamO : ℝ)
    (Ob O : Finset (Fin (d + 1))) (hOO : Ob ⊆ O) (j₀ : Fin (d + 1 - O.card))
    (hObc : Ob.card = D) (hOc : O.card = D + t) (hj₀ : inO O j₀ = j)
    (hlight : ∀ i : Fin O.card, ((univ.filter fun x : Cube (d + 1) => M.Adj x (flip (outO O i) x)).card : ℝ) ≤
      lamO * 2 ^ (d + 1))
    (F : Finset (Cube Ob.card)) {ρ : ℝ}
    (hdeg : ∀ x, ρ * Ob.card / 2 ≤ ((flagD F x).card : ℝ) ∧ (flagD F x).card ≤ ⌊2 * ρ * Ob.card⌋₊)
    (hsF₀ : (sF₀ : ℝ) ≤ ρ * Ob.card / 2) (hsF : ⌊2 * ρ * Ob.card⌋₊ ≤ sF)
    (hmass : (((univ.filter fun q : Cube Ob.card × Cube (d + 1 - Ob.card) => q.1 ∈ F).card : ℝ) ≤
        3 * 2 * ρ * 2 ^ (Ob.card + (d + 1 - Ob.card))))
    (hηr : 3 * 2 * ρ ≤ ηr) (hObn : Ob.card ≤ d + 1)
    (hexp : ∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S))
    (J'' : SimpleGraph (Cube (d + 1)))
    (hJm : IsMatchingGraph J'') (hJc : J'' ≤ cubeGraph (d + 1)) (hJM : ∀ x y, J''.Adj x y → ¬ M.spanningCoe.Adj x y)
    (hJa : (M.spanningCoe ⊔ J'').IsAcyclic) (hJs : ∀ h ∈ holes M, ∃ u, J''.Adj h u)
    (hJR : ∀ v ∈ univ.filter (fun u : Cube (d + 1) => (splitO Ob u).1 ∈ F), v ∉ holes M → ∀ u, ¬ J''.Adj v u)
    (hJb : ∀ s, ∑ x ∈ slabC j s, cs j x * exI M.spanningCoe J'' x = 0)
    (hJmax : (univ.filter fun v => ∃ u, J''.Adj v u).card ≤ Jmax)
    (hassign : ∀ (s : Bool) (p : Bool) (X : Finset (Cube (d + 1))),
      (∀ x ∈ X, x ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob x).1 ∉ F ∧ x j = s ∧ decide (IsEven x) = p) →
      X.card ≤ sX →
      ∃ g : Cube (d + 1) → Cube (d + 1) → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph (d + 1)).Adj x y ∧ y j = x j ∧
          y ∈ exposedBy M.spanningCoe J'' ∧ (splitO Ob y).1 ∉ F ∧
          ¬ (endPairing (M.spanningCoe ⊔ J'') (exposedBy M.spanningCoe J'')).Adj x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u)) :
    SurvReady M j D t sF₀ sF b sc Jmax sX ηr dem u κ lamO := by
  refine ⟨Ob, O, hOO, j₀, F, J'', hObc, hOc, hj₀, hlight, fun x => ⟨?_, (hdeg x).2.trans hsF⟩, hexp, ?_,
    hJm, hJc, hJM, hJa, cover_of_sat hM hJs, ?_, fun v hv => res_exposed _ hJR (by simpa using hv),
    fun s => slab_bal_psg j _ _ s (hJb s), hassign⟩
  · have := (hdeg x).1
    exact_mod_cast hsF₀.trans this
  · rw [card_res_cube]
    have e : Ob.card + (d + 1 - Ob.card) = d + 1 := by omega
    rw [e] at hmass
    exact hmass.trans (mul_le_mul_of_nonneg_right hηr (by positivity))
  · exact (card_edges_le_matched hJm).trans hJmax

end X1362
