import X1362.M2Net2
import X1362.T14Bud

/-!
# Auxiliary facts for the slab cases of Theorem 14

* `netAct_eq`: the net weight of a set on its active incidences is the
  `actNet` of `Entropy5.lean` with the tag projection.
* `abs_mul_logb_le`: `|z log₂(N/z)| ≤ 3N` for `0 ≤ z ≤ 2N`.
* `mixLaw`, `mixLaw_isLaw`, `le_mixLaw`: the uniform mixture of finitely many
  laws dominates each component with factor the number of components.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
/-- The active incidence directions of a label. -/
noncomputable def actDir (v : Lab d) : Finset (Fin d) := univ.filter fun i => C.Act (flipL (some i) v)

open Classical in
theorem netAct_eq (ν : Cube d → ℝ) (S : Finset (Lab d)) :
    C.netAct ν S = actNet ν Prod.snd C.actDir S := by
  unfold netAct sumAct actNet actDir
  rw [← sum_sub_distrib]
  simp only [sum_filter, sum_product]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro i _
  simp only [netW, ewt, Bool.false_xor, Bool.true_xor, tgt]

end ErasedChart

/-- `|z log₂ (N/z)| ≤ 3N` for `0 ≤ z ≤ 2N`. -/
theorem abs_mul_logb_le {z N : ℝ} (hz : 0 ≤ z) (hN : 0 < N) (hzN : z ≤ 2 * N) :
    |z * logb 2 (N / z)| ≤ 3 * N := by
  rcases hz.eq_or_lt with rfl | hz'
  · simp; positivity
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  rcases le_total z N with h | h
  · -- `0 ≤ z log₂(N/z) ≤ N / (e ln 2) ≤ 2N`
    have h0 : 0 ≤ logb 2 (N / z) := logb_nonneg (by norm_num) (by rw [le_div_iff₀ hz']; linarith)
    rw [abs_of_nonneg (mul_nonneg hz'.le h0)]
    have := mul_log_inv_le (show 0 < z / N by positivity)
    rw [one_div, inv_div] at this
    -- `z log(N/z) ≤ 2 √(z/N) N ≤ 2N`
    have hs : √(z / N) ≤ 1 := by rw [sqrt_le_one]; rw [div_le_one hN]; exact h
    have e : z * logb 2 (N / z) = N * (z / N * log (N / z)) / log 2 := by
      rw [logb]; field_simp
    rw [e, div_le_iff₀ hl2]
    have h2 : z / N * log (N / z) ≤ 2 := by nlinarith [sqrt_nonneg (z / N)]
    have : N * (z / N * log (N / z)) ≤ N * 2 := mul_le_mul_of_nonneg_left h2 hN.le
    have : (2 : ℝ) ≤ 3 * log 2 := by have := log_two_gt_d9; linarith
    nlinarith
  · -- `N ≤ z ≤ 2N`: `|log₂(N/z)| ≤ 1`
    have h1 : logb 2 (N / z) ≤ 0 := logb_nonpos (by norm_num) (by positivity)
      (by rw [div_le_one hz']; exact h)
    have h2 : -1 ≤ logb 2 (N / z) := by
      have : (1 : ℝ) / 2 ≤ N / z := by rw [div_le_div_iff₀ (by norm_num) hz']; linarith
      have := logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) this
      rw [show logb 2 (1 / 2 : ℝ) = -1 by rw [one_div, logb_inv, logb_self_eq_one (by norm_num)]] at this
      exact this
    rw [abs_le]; constructor <;> nlinarith

/-- The uniform mixture of `m` laws. -/
noncomputable def mixLaw {m : ℕ} (μ : Fin m → Cube d → ℝ) (t : Cube d) : ℝ := (∑ k, μ k t) / m

theorem mixLaw_isLaw {m : ℕ} (hm : 0 < m) {μ : Fin m → Cube d → ℝ} (hμ : ∀ k, IsLaw (μ k)) :
    IsLaw (mixLaw μ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨fun t => div_nonneg (sum_nonneg fun k _ => (hμ k).nonneg t) hm'.le, ?_⟩
  unfold mixLaw
  rw [← sum_div, sum_comm, sum_congr rfl fun k _ => (hμ k).sum_one]
  simp [hm'.ne']

theorem le_mixLaw {m : ℕ} {μ : Fin m → Cube d → ℝ} (hμ : ∀ k, IsLaw (μ k)) (k : Fin m) (t : Cube d) :
    μ k t ≤ m * mixLaw μ t := by
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos k
  unfold mixLaw
  rw [mul_div_cancel₀ _ hm.ne']
  exact single_le_sum (fun j _ => (hμ j).nonneg t) (mem_univ k)

end X1362
