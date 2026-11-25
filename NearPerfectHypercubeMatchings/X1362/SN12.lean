import X1362.SN11
import X1362.HT1

/-!
# Survivor numerics, XII: the survivor supply

The `sv*` regime definitions of `SN11` coincide with the `rx*` definitions of `RX2`
(definitionally, **`sv_eq_rx`**), and `survivor_regime` gives the survivor supply of `HT1`
with polynomial exponent `B₀ = 2` (**`survSupply_holds`**). The reindexing `n = d + 1` uses
`holes_even_card_eq_odd` for the odd hole count.
-/

namespace X1362

open Finset Real

lemma sv_eq_rx (ε Cm : ℝ) (n : ℕ) :
    svδ ε n = rxδ ε n ∧ svt ε n = rxt ε n ∧ svD ε Cm n = rxD ε Cm n ∧ svsF₀ ε Cm n = rxsF₀ ε Cm n ∧
    svsF ε Cm n = rxsF ε Cm n ∧ sva ε Cm n = rxa ε Cm n ∧ svsc ε n = rxsc ε n ∧ svsX ε n = rxsX ε n :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The survivor supply.** -/
theorem survSupply_holds (hBC : BrouwerConvex) : SurvSupply 2 := by
  refine ⟨1 / 400, by norm_num, fun ε hε0 hε Cm hCm => ?_⟩
  obtain ⟨n₀, H⟩ := survivor_regime hBC ε hε0 hε Cm hCm
  refine ⟨max n₀ 1, fun n hn M hM k hk hnk hk2 j Ob O hOO j₀ hObc hOc hj₀ _ lamO hlight => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  have hk0 : ((holes M).filter fun x => parity x = 0).card = k := hk
  have hk1 : ((holes M).filter fun x => parity x = 1).card = k := by
    rw [← hk, holes_even_card_eq_odd hn1 hM.1]
    congr 1
    apply Finset.filter_congr
    intro x _
    unfold IsEven
    rcases ZMod2_eq_zero_or_one (parity x) with h | h <;> simp [h]
  obtain ⟨Jmax, ηr, dem, u, κ, h1, h2, h3, h4, h5, h6⟩ :=
    H d (le_trans (le_max_left _ _) hn) M hM k hk0 hk1 hnk hk2 j Ob O hOO j₀ hObc hOc hj₀ lamO hlight
  exact ⟨Jmax, ηr, dem, u, κ, h1, h2, h3, h4, h5, h6⟩

end X1362
