import X1362.SurvReady

/-!
# Choosing the coordinate sets

`X1362-proof.md` l. 2711–2716: a buffer containing the axis `j`, thickening
directions and background directions. For `D + t + 1 ≤ n` there are
`Ob ⊆ O` with `|Ob| = D`, `|O| = D + t` and `j ∉ O`, and then `j = inO O j₀`
(**`choose_coords`**).
-/

namespace X1362

open Finset

variable {n : ℕ}

lemma inO_surj (O : Finset (Fin n)) {k : Fin n} (hk : k ∉ O) : ∃ j₀, inO O j₀ = k :=
  ⟨Fintype.equivFinOfCardEq (card_compl_O O) ⟨k, hk⟩, by simp [inO]⟩

/-- **The coordinate sets.** -/
theorem choose_coords (j : Fin n) (D t : ℕ) (h : D + t + 1 ≤ n) :
    ∃ (Ob O : Finset (Fin n)) (_ : Ob ⊆ O) (j₀ : Fin (n - O.card)),
      Ob.card = D ∧ O.card = D + t ∧ inO O j₀ = j := by
  classical
  have hS : D + t ≤ (univ.erase j).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨O, hOS, hOc⟩ := exists_subset_card_eq hS
  obtain ⟨Ob, hObO, hObc⟩ := exists_subset_card_eq (show D ≤ O.card by omega)
  have hj : j ∉ O := fun h => by simpa using hOS h
  obtain ⟨j₀, hj₀⟩ := inO_surj O hj
  exact ⟨Ob, O, hObO, j₀, hObc, hOc, hj₀⟩

end X1362
