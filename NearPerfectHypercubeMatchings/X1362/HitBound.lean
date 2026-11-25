import X1362.TagSelect

/-!
# Packets at unblocked interfaces avoid prescribed rungs

`packet-transport.md` l. 140–147. A packet position using `j+1` symbols has
the noise law with correlation `ρ_j`, so it lands on a prescribed rung
column with probability `T_{ρ_j} 1_F(z) ≤ L_e(z)`. A one-bit change of the
tag changes every point probability by a factor at most `4`. With at most
nine positions and `α = 1/4608`, a packet at an unblocked interface
(`L_e(z) < α`), at the tag `z` or a one-bit flip of `z`, hits a prescribed
rung for at most `5^m/128` assignments.
-/

namespace X1362

open Finset

variable {m : ℕ}

/-- **One-bit change of the tag** (l. 143–146): for `|ρ| ≤ 3/5`, each kernel
value changes by a factor at most `4`. -/
lemma nkernel_flip_le {ρ : ℝ} (hρ : |ρ| ≤ 3 / 5) (i : Fin m) (z w : Cube m) :
    nkernel ρ (flip i z) w ≤ 4 * nkernel ρ z w := by
  classical
  unfold nkernel
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i)]
  have hrest : ∏ j ∈ univ.erase i, (1 + ρ * (sgn (flip i z j) * sgn (w j))) / 2 =
      ∏ j ∈ univ.erase i, (1 + ρ * (sgn (z j) * sgn (w j))) / 2 :=
    prod_congr rfl fun j hj => by rw [flip_apply_ne (ne_of_mem_erase hj)]
  rw [hrest]
  have hnn : 0 ≤ ∏ j ∈ univ.erase i, (1 + ρ * (sgn (z j) * sgn (w j))) / 2 := by
    apply prod_nonneg; intro j _
    have := agr_cases z w j; unfold agr at this
    rcases this with h | h <;> rw [h] <;> [linarith [neg_abs_le ρ]; linarith [le_abs_self ρ]]
  rw [flip_apply_self]
  have hρ1 := neg_abs_le ρ; have hρ2 := le_abs_self ρ
  have key : (1 + ρ * (sgn (!z i) * sgn (w i))) / 2 ≤ 4 * ((1 + ρ * (sgn (z i) * sgn (w i))) / 2) := by
    cases z i <;> cases w i <;> simp [sgn] <;> linarith
  calc (1 + ρ * (sgn (!z i) * sgn (w i))) / 2 * ∏ j ∈ univ.erase i, (1 + ρ * (sgn (z j) * sgn (w j))) / 2
      ≤ 4 * ((1 + ρ * (sgn (z i) * sgn (w i))) / 2) *
          ∏ j ∈ univ.erase i, (1 + ρ * (sgn (z j) * sgn (w j))) / 2 :=
        mul_le_mul_of_nonneg_right key hnn
    _ = _ := by ring

lemma noise_flip_le {ρ : ℝ} (hρ : |ρ| ≤ 3 / 5) {f : Cube m → ℝ} (hf : ∀ y, 0 ≤ f y) (i : Fin m)
    (z : Cube m) : noise ρ f (flip i z) ≤ 4 * noise ρ f z := by
  rw [noise_eq_kernel, noise_eq_kernel, mul_sum]
  apply sum_le_sum; intro w _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (nkernel_flip_le hρ i z w) (hf w)

lemma positions_card_rho (neg : Bool) : ∀ J ∈ positions neg, ∃ j : Fin 4,
    (1 : ℝ) - 2 * J.card / 5 = rhoJ j := by
  intro J hJ
  obtain ⟨-, -, h1, h4⟩ := positions_ok neg J hJ
  refine ⟨⟨J.card - 1, by omega⟩, ?_⟩
  unfold rhoJ
  simp only
  have : ((J.card - 1 : ℕ) : ℝ) + 1 = J.card := by
    rw [Nat.cast_sub h1]; simp
  rw [this]

/-- **The prescribed-rung hit bound** (l. 140–147). -/
theorem hit_bound {F : Finset (Cube m)} {z t : Cube m} (ht : t = z ∨ ∃ i, t = flip i z)
    {α : ℝ} (hα : α ≤ 1 / 4608) (hunb : noiseSum (ind F) z < α) (neg : Bool) :
    128 * ∑ J ∈ positions neg, (((univ : Finset (Fin m → Fin 5)).filter fun f =>
      labelOf t J f ∈ F).card : ℝ) ≤ 5 ^ m := by
  classical
  have hind := fun y => ind_nonneg F y
  have hterm : ∀ J ∈ positions neg, (((univ : Finset (Fin m → Fin 5)).filter fun f =>
      labelOf t J f ∈ F).card : ℝ) ≤ 5 ^ m * (4 * noiseSum (ind F) z) := by
    intro J hJ
    rw [card_label_mem]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    obtain ⟨j, hj⟩ := positions_card_rho neg J hJ
    rw [hj]
    have hle : noise (rhoJ j) (ind F) z ≤ noiseSum (ind F) z := by
      unfold noiseSum
      exact single_le_sum (f := fun j => noise (rhoJ j) (ind F) z)
        (fun j _ => noise_nonneg (abs_rhoJ_lt j) hind z) (mem_univ j)
    have hnn := noise_nonneg (abs_rhoJ_lt j) hind z
    rcases ht with rfl | ⟨i, rfl⟩
    · linarith
    · have := noise_flip_le (abs_rhoJ_le j) hind i z
      linarith
  have hsum := sum_le_sum hterm
  rw [sum_const, nsmul_eq_mul] at hsum
  have hcard : ((positions neg).card : ℝ) ≤ 9 := by exact_mod_cast card_positions_le neg
  have hL0 : 0 ≤ noiseSum (ind F) z := noiseSum_nonneg hind z
  have h5 : (0 : ℝ) < 5 ^ m := by positivity
  have : ((positions neg).card : ℝ) * (5 ^ m * (4 * noiseSum (ind F) z)) ≤ 9 * (5 ^ m * (4 * α)) := by
    apply mul_le_mul hcard _ (by positivity) (by norm_num)
    exact mul_le_mul_of_nonneg_left (by linarith) h5.le
  nlinarith

end X1362
