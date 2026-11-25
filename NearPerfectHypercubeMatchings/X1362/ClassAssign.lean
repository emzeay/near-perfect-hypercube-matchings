import X1362.SA3
import X1362.SurvW

/-!
# The assignment for one class of live sources

`X1362-proof.md` l. 3123–3160. Fix one slab and source parity. The
normalized nominal weights `gn` on the minimizing set `Z` passed the
outbound and inbound tests for the sampled exposure `eS`. On the actual
forest, every actual source set `X` (of actually exposed sources, with
`|Z ∪ X| ≤ sBig`) receives a strict assignment on the allowed arcs `adj'`
(**`class_assign`**): the tested weights (`tested_weights`) supply the part
in `Z`, and the minimizer increments supply `X \ Z` (`final_assign`).
-/

namespace X1362

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

open Classical in
/-- **The assignment for one class.** -/
theorem class_assign (adj adj' : A → B → Prop) (hsub : ∀ x y, adj' x y → adj x y)
    {κ u e ℓ ℓ1 ℓ2 gm dZ0 u0 dem : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hgmκ : gm ≤ κ) (hgm0 : 0 ≤ gm)
    (Tb : Finset B) (sBig : ℕ) (Z X : Finset A) (hX : (Z ∪ X).card ≤ sBig)
    (hincr : ∀ X' : Finset A, (Z ∪ X').card ≤ sBig →
      (1 + 4 * e) * (X' \ Z).card ≤ gT adj κ u Tb (Z ∪ X') - gT adj κ u Tb Z)
    (gn : A → B → ℝ) (hgn0 : ∀ x y, 0 ≤ gn x y) (hgm : ∀ x y, gn x y ≤ gm)
    (hsupp : ∀ x y, gn x y ≠ 0 → x ∈ Z ∧ adj x y)
    (eS : B → ℝ) (eA : A → ℝ) (heS : ∀ v, eS v = 0 ∨ eS v = 1) (heA : ∀ v, eA v = 0 ∨ eA v = 1)
    (hout : ∀ x ∈ Z, dZ0 ≤ ∑ y, gn x y * eS y) (hin : ∀ y, (∃ x, adj' x y) → ∑ x, gn x y * eA x ≤ u0)
    (hl1 : ∀ x ∈ Z ∩ X, ((univ.filter fun y => adj x y ∧ eS y = 1 ∧ ¬ adj' x y).card : ℝ) ≤ ℓ1)
    (hl2 : ∀ y, (∃ x, adj' x y) → (((Z ∩ X).filter fun x => adj x y ∧ eA x = 0).card : ℝ) ≤ ℓ2)
    (hloss : ∀ x ∈ X \ Z, ((Tbᶜ.filter fun y => adj x y ∧ ¬ adj' x y).card : ℝ) ≤ ℓ)
    (hdem0 : 0 ≤ dem) (hdemZ : dem ≤ dZ0 - gm * ℓ1) (hdemX : dem ≤ 1 + 4 * e - κ * ℓ)
    (hu0 : u0 + gm * ℓ2 ≤ u) :
    ∃ g : A → B → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
      (∀ x y, g x y ≠ 0 → x ∈ X ∧ adj' x y) ∧ (∀ x ∈ X, ∑ y, g x y = dem) ∧
      (∀ y, ∑ x, g x y ≤ u) := by
  obtain ⟨hw0, hwg, hwout, hwin⟩ := tested_weights gn gm hgn0 hgm adj adj'
    (fun x y h => (hsupp x y h).2) eS eA heS heA
  set wZ := fun x y => if adj' x y then gn x y else 0
  refine final_assign adj adj' hsub (dZ := dZ0 - gm * ℓ1) hκ hu Tb sBig Z X hX hincr wZ hw0 ?_ ?_ ?_ hloss
    hdem0 hdemZ hdemX
  · intro x y
    have := hwg x y
    split_ifs at this ⊢ <;> linarith
  · intro y
    by_cases hy : ∃ x, adj' x y
    · have h1 := hwin (Z ∩ X) y
      have h2 := mul_le_mul_of_nonneg_left (hl2 y hy) hgm0
      have h3 := hin y hy
      linarith
    · push Not at hy
      rw [sum_eq_zero fun x _ => by simp [wZ, hy x]]
      exact hu
  · intro x hx
    have h1 := hwout x
    have h2 := mul_le_mul_of_nonneg_left (hl1 x hx) hgm0
    have h3 := hout x (mem_inter.mp hx).1
    linarith

end X1362
