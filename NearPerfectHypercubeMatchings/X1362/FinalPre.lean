import X1362.HT1

/-!
# The X1362 theorem from the survivor supply

`x1362_of_supply`: the published results as named hypotheses, together with the
survivor supply `SurvSupply B₀` (proved from `BrouwerConvex` in the survivor
files), give `X1362Statement`.
-/

namespace X1362

/-- **X1362 from the survivor supply.** -/
theorem x1362_of_supply (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) (hHax : HaxellIT)
    (hBB : BonamiBeckner) (hWin : WinTree) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (hS : SurvSupply B₀) :
    X1362Statement :=
  x1362_of_highReady hFink hFM hHax hBB hWin (highReadyAll_of_supply hBB hHax hB₀ hS)

end X1362
