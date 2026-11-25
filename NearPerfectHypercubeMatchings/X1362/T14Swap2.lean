import X1362.T14CaseB
import X1362.T14Swap1

/-!
# The mixed case in the other orientation

Slab one nearly full and slab zero nearly empty: transport along the slab
swap and apply `caseB_false` (**`caseB_false'`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

set_option maxHeartbeats 1000000 in
open Classical in
theorem caseB_false' (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {θ β D : ℝ}
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hR : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka)
    (hlogK : logb 2 (64 * d * ka) ≤ d - D / 2)
    (hfull : (((slab X true ∪ slab Y true).image Prod.snd)ᶜ.card : ℝ) ≤
      2 * (d * (2 * max (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) 0 +
        28 * C.Om.card)) / D)
    (hempty : (((slab X false ∪ slab Y false).image Prod.snd).card : ℝ) ≤
      2 * (d * (2 * max (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) 0 +
        28 * C.Om.card)) / D)
    (hpos : 0 < β * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) -
      (1 - β) * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
      β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)) - 4 * eF C X Y / d) : False := by
  set i₀ : Fin d := ⟨0, hd⟩
  have hc : ∀ S : Finset (Lab d), ((S.image (swp i₀)).filter fun v => ¬ (C.swap i₀).Cov v).card =
      (S.filter fun v => ¬ C.Cov v).card := fun S =>
    filter_swp i₀ S _ _ fun v => by rw [swap_Cov]
  have hh : ∀ e : ZMod 2, (univ.filter fun v : Lab d => (C.swap i₀).Hole v ∧ lpar v = e).card =
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = e).card := fun e =>
    univ_filter_swp i₀ _ _ fun v => by rw [swap_Hole, lpar_swp]
  have hOm := swap_Om_card C i₀
  refine caseB_false (C := C.swap i₀) (X := X.image (swp i₀)) (Y := Y.image (swp i₀))
    (A := A.image (swp i₀)) (B := B.image (swp i₀)) (swap_normCut C i₀ hN) hd hθ0 hβ0 hD0 hDd ?_ hθs hβs hR
    ka hka (by rw [hh]; exact hka0) (by rw [hh]; exact hka1) (by rw [hOm]; exact hr) hlogK ?_ ?_ ?_
  · intro v hv
    rw [← swp_swp i₀ v, swap_Act] at hv
    rw [← swp_swp i₀ v, swap_theta]
    exact hθl _ hv
  · rw [hc, hc, hOm, card_slab_compl_swap]; exact hfull
  · rw [hc, hc, hOm, card_slab_img_swap]; exact hempty
  · rw [hc, hc, hc, hc, card_swp, card_swp, swap_sum_rho, swap_sum_rho, swap_eF]; exact hpos

end ErasedChart

end X1362
