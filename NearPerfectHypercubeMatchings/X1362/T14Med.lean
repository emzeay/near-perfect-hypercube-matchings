import X1362.T14Int

/-!
# The median level

`X1362-proof.md` l. 2197, 2236–2238: the `2^d`-th largest diffuse price
`medv ξ = max_{|S| = 2^d} min_{v ∈ S} ξ(v_D)`. Above it there are at most
`2^d` diffuse prices (`medv_above`), below it at most `2^d`
(`medv_below`), and it depends continuously on `ξ` (`continuous_medv`).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

lemma card_lab : Fintype.card (Lab d) = 2 * 2 ^ d := by
  simp [Lab, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun]

/-- The minimum diffuse price on a set of labels. -/
noncomputable def minS (ξ : Lab d × Bool → ℝ) (S : Finset (Lab d)) : ℝ :=
  if h : S.Nonempty then S.inf' h (fun v => ξ (v, false)) else 0

lemma powNe : ((univ : Finset (Lab d)).powersetCard (2 ^ d)).Nonempty :=
  powersetCard_nonempty.mpr (by rw [card_univ, card_lab]; omega)

/-- The median level. -/
noncomputable def medv (ξ : Lab d × Bool → ℝ) : ℝ :=
  ((univ : Finset (Lab d)).powersetCard (2 ^ d)).sup' powNe (fun S => minS ξ S)

open Classical in
lemma medv_above (ξ : Lab d × Bool → ℝ) {t : ℝ} (ht : medv ξ < t) :
    (univ.filter fun v : Lab d => t < ξ (v, false)).card ≤ 2 ^ d := by
  by_contra h
  rw [not_le] at h
  obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq h.le
  have hSm : S ∈ (univ : Finset (Lab d)).powersetCard (2 ^ d) := mem_powersetCard.mpr ⟨subset_univ _, hSc⟩
  have hne : S.Nonempty := card_pos.mp (by rw [hSc]; positivity)
  have h1 : minS ξ S ≤ medv ξ := le_sup' (fun S => minS ξ S) hSm
  have h2 : t < minS ξ S := by
    unfold minS; rw [dif_pos hne, lt_inf'_iff]
    intro v hv; exact (mem_filter.mp (hS hv)).2
  linarith

open Classical in
lemma medv_below (ξ : Lab d × Bool → ℝ) {t : ℝ} (ht : t < medv ξ) :
    (univ.filter fun v : Lab d => ξ (v, false) < t).card ≤ 2 ^ d := by
  obtain ⟨S, hSm, hS⟩ := exists_mem_eq_sup' powNe (fun S => minS ξ S)
  obtain ⟨-, hSc⟩ := mem_powersetCard.mp hSm
  have hne : S.Nonempty := card_pos.mp (by rw [hSc]; positivity)
  by_contra h
  rw [not_le] at h
  have hmeet : ¬ Disjoint S (univ.filter fun v : Lab d => ξ (v, false) < t) := by
    intro hdisj
    have := card_union_of_disjoint hdisj
    have h2 := card_le_univ (S ∪ univ.filter fun v : Lab d => ξ (v, false) < t)
    rw [card_lab] at h2
    omega
  obtain ⟨v, hv1, hv2⟩ := not_disjoint_iff.mp hmeet
  have h1 : minS ξ S ≤ ξ (v, false) := by
    unfold minS; rw [dif_pos hne]; exact inf'_le _ hv1
  have h3 := (mem_filter.mp hv2).2
  unfold medv at ht
  rw [hS] at ht
  linarith

lemma continuous_minS (S : Finset (Lab d)) : Continuous fun ξ : Lab d × Bool → ℝ => minS ξ S := by
  unfold minS
  by_cases h : S.Nonempty
  · simp only [dif_pos h]
    exact Continuous.finset_inf'_apply h fun v _ => continuous_apply _
  · simp only [dif_neg h]; exact continuous_const

lemma continuous_medv : Continuous (medv : (Lab d × Bool → ℝ) → ℝ) :=
  Continuous.finset_sup'_apply powNe fun S _ => continuous_minS S

end X1362
