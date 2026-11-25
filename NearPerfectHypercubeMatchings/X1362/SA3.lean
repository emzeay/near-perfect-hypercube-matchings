import X1362.SA2
import X1362.SmallCut

/-!
# Survivor capacity: the small-source estimate

`X1362-proof.md` l. 3155–3160 with l. 3330–3335. Scaling the final strict
assignment (target cap `u`, demand `dem ≥ u (1 + δ₄)`, arc cap `κ`) by `1/u`
gives the shape consumed by `small_src_of_assign`: demand `1 + δ₄`, columns
`≤ 1`, arc cap `κ / u` (**`small_src_of_scaled`**, **`survivor_small_src`**).
With `u = 1 - 4e` and `dem = 1 + 3e`, the demand condition holds for
`0 ≤ δ₄ ≤ 7e` (**`scale_num`**).
-/

namespace X1362

open Finset

/-- The numerics of the scaling: `(1 - 4e)(1 + δ₄) ≤ 1 + 3e` for `0 ≤ δ₄ ≤ 7e`. -/
lemma scale_num {e δ₄ : ℝ} (he : 0 ≤ e) (hδ0 : 0 ≤ δ₄) (hδ : δ₄ ≤ 7 * e) :
    (1 - 4 * e) * (1 + δ₄) ≤ 1 + 3 * e := by
  have : 0 ≤ e * δ₄ := mul_nonneg he hδ0
  linarith

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **A small source set from an assignment at target cap `u`.** -/
theorem small_src_of_scaled (H : SimpleGraph V) {κ u dem δ₄ : ℝ} (hu : 0 < u) (S T : Finset V)
    (g : V → V → ℝ) (hg0 : ∀ x y, 0 ≤ g x y) (hgκ : ∀ x y, g x y ≤ κ)
    (hsupp : ∀ x y, g x y ≠ 0 → H.Adj x y) (hdem : ∀ x ∈ S, ∑ y, g x y = dem)
    (hcol : ∀ y, ∑ x, g x y ≤ u) (hnum : u * (1 + δ₄) ≤ dem) :
    δ₄ * S.card ≤ T.card + κ / u * eB H S T - S.card := by
  refine small_src_of_assign H S T (fun x y => g x y / u) (fun x y => div_nonneg (hg0 x y) hu.le)
    (fun x y => div_le_div_of_nonneg_right (hgκ x y) hu.le) (fun x y h => hsupp x y (by
      intro h0; exact h (by simp [h0]))) (fun x hx => ?_) (fun y => ?_)
  · rw [← sum_div, hdem x hx, le_div_iff₀ hu]; linarith
  · rw [← sum_div, div_le_one hu]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ => hg0 x y).trans (hcol y)

open Classical in
/-- **The survivor small-source estimate**: the final assignment of `SA2`
on a host graph, scaled by `1/u`. -/
theorem survivor_small_src (H : SimpleGraph V) (adj adj' : V → V → Prop)
    (hsub : ∀ x y, adj' x y → adj x y) (hadj : ∀ x y, adj' x y → H.Adj x y)
    {κ u e ℓ dZ dem δ₄ : ℝ} (hκ : 0 ≤ κ) (hu : 0 < u) (Tb : Finset V) (sBig : ℕ) (Z X : Finset V)
    (hX : (Z ∪ X).card ≤ sBig)
    (hincr : ∀ X' : Finset V, (Z ∪ X').card ≤ sBig →
      (1 + 4 * e) * (X' \ Z).card ≤ gT adj κ u Tb (Z ∪ X') - gT adj κ u Tb Z)
    (wZ : V → V → ℝ) (hw0 : ∀ x y, 0 ≤ wZ x y) (hwκ : ∀ x y, wZ x y ≤ if adj' x y then κ else 0)
    (hin : ∀ y, ∑ x ∈ Z ∩ X, wZ x y ≤ u) (hout : ∀ x ∈ Z ∩ X, dZ ≤ ∑ y, wZ x y)
    (hloss : ∀ x ∈ X \ Z, ((Tbᶜ.filter fun y => adj x y ∧ ¬ adj' x y).card : ℝ) ≤ ℓ)
    (hdem0 : 0 ≤ dem) (hdemZ : dem ≤ dZ) (hdemX : dem ≤ 1 + 4 * e - κ * ℓ)
    (hnum : u * (1 + δ₄) ≤ dem) (T : Finset V) :
    δ₄ * X.card ≤ T.card + κ / u * eB H X T - X.card := by
  obtain ⟨g, hg0, hgκ, hgs, hgd, hgu⟩ := final_assign adj adj' hsub hκ hu.le Tb sBig Z X hX hincr
    wZ hw0 hwκ hin hout hloss hdem0 hdemZ hdemX
  exact small_src_of_scaled H hu X T g hg0 hgκ (fun x y h => hadj x y (hgs x y h).2) hgd hgu hnum

end X1362
