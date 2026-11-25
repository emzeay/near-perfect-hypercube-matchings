import X1362.FinishCand

/-!
# Numerics of the clock opening and the directed finish: the Hamming ball

The Hamming ball of radius `ℓ` in `Q_m` has at most `17^m / 16^{m-ℓ}` points
(**`card_hball_mul_le`**): weight a point `w` by `16^{#zeros of w}`; the total
weight is `17^m`, and a point of the ball has weight at least `16^{m-ℓ}`.
-/

namespace X1362

open Finset

/-- **The Hamming ball bound.** `|B(0, ℓ)| · 16^{m-ℓ} ≤ 17^m`. -/
theorem card_hball_mul_le (m ℓ : ℕ) :
    (hball (fun _ : Fin m => false) ℓ).card * 16 ^ (m - ℓ) ≤ 17 ^ m := by
  classical
  set f : Bool → ℕ := fun b => if b then 1 else 16
  have htot : ∑ w : Cube m, ∏ i, f (w i) = 17 ^ m := by
    rw [← Fintype.sum_pow]; simp [f]
  have hw : ∀ w ∈ hball (fun _ : Fin m => false) ℓ, 16 ^ (m - ℓ) ≤ ∏ i, f (w i) := by
    intro w hw
    have hd : hammingDist w (fun _ : Fin m => false) ≤ ℓ := by
      unfold hball at hw; exact (mem_filter.mp hw).2
    have hprod : ∏ i, f (w i) = 16 ^ (univ.filter fun i => w i = false).card := by
      simp only [f]
      rw [prod_ite, prod_const_one, one_mul, prod_const]
      simp
    have hsplit : (univ.filter fun i => w i = false).card +
        (univ.filter fun i => w i ≠ false).card = m := by
      rw [card_filter_add_card_filter_not]; simp
    have hham : hammingDist w (fun _ : Fin m => false) = (univ.filter fun i => w i ≠ false).card := rfl
    rw [hprod]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc (hball (fun _ : Fin m => false) ℓ).card * 16 ^ (m - ℓ)
      = ∑ _w ∈ hball (fun _ : Fin m => false) ℓ, 16 ^ (m - ℓ) := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ w ∈ hball (fun _ : Fin m => false) ℓ, ∏ i, f (w i) := sum_le_sum hw
    _ ≤ ∑ w : Cube m, ∏ i, f (w i) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = 17 ^ m := htot

end X1362
