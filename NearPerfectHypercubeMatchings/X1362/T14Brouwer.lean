import Mathlib

/-!
# Regularized flows and the Brouwer step (Theorem 14, step 8)

`X1362-proof.md` l. 2393–2405. For capacities `c(ξ)` depending continuously
on prices `ξ`, the regularized flow `f_a = min(max(s_a/(2ε), 0), c_a)`
(`s_a` the price drop along `a`) is continuous in `ξ` and loses at most
`ε c_a²` per arc against the maximum of `ξ·F` (`arc_lb`). If
`Σ c (ξ_u - ξ_w)₊ - ξ·b ≥ -K` for all `ξ`, then Brouwer's fixed-point
theorem — a published result, kept as the named hypothesis
`BrouwerFixedPoint` for the sup-norm unit cube — gives prices with
`‖div f - b‖∞ ≤ η` whenever `K + ε |V|² C² < η` (**`brouwer_step`**).
-/

namespace X1362

open Finset Real

/-- **Brouwer's fixed-point theorem** for the unit cube of a finite product
of copies of `ℝ` (sup norm). Published result; used as a named hypothesis. -/
def BrouwerFixedPoint : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : (ι → ℝ) → (ι → ℝ)), Continuous g →
    (∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ 1) → ∃ x, ‖x‖ ≤ 1 ∧ g x = x

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The regularized flow. -/
noncomputable def rflow (ε : ℝ) (c : V → V → ℝ) (ξ : V → ℝ) (u w : V) : ℝ :=
  min (max ((ξ u - ξ w) / (2 * ε)) 0) (c u w)

/-- Divergence. -/
noncomputable def divg (f : V → V → ℝ) (n : V) : ℝ := ∑ w, f n w - ∑ u, f u n

lemma dot_divg (f : V → V → ℝ) (ξ : V → ℝ) :
    ∑ n, ξ n * divg f n = ∑ u, ∑ w, f u w * (ξ u - ξ w) := by
  unfold divg
  simp only [mul_sub, mul_sum, sum_sub_distrib]
  have h1 : ∑ n, ∑ w, ξ n * f n w = ∑ u, ∑ w, f u w * ξ u :=
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have h2 : ∑ n, ∑ u, ξ n * f u n = ∑ u, ∑ w, f u w * ξ w := by
    rw [Finset.sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [h1, h2]

lemma arc_lb {ε c s : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) :
    c * max s 0 - ε * c ^ 2 ≤ min (max (s / (2 * ε)) 0) c * s := by
  rcases le_or_gt s 0 with hs | hs
  · rw [max_eq_right hs, max_eq_right (div_nonpos_of_nonpos_of_nonneg hs (by positivity)), min_eq_left hc]
    nlinarith
  · rw [max_eq_left hs.le, max_eq_left (by positivity)]
    rcases le_total (s / (2 * ε)) c with h | h
    · rw [min_eq_left h]
      have : s / (2 * ε) * s = s ^ 2 / (2 * ε) := by ring
      rw [this]
      have h1 : c * s - ε * c ^ 2 ≤ s ^ 2 / (4 * ε) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (s - 2 * ε * c)]
      have h2 : s ^ 2 / (4 * ε) ≤ s ^ 2 / (2 * ε) :=
        div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) (by linarith)
      linarith
    · rw [min_eq_right h]; nlinarith [sq_nonneg c]

lemma rflow_nonneg {ε : ℝ} {c : V → V → ℝ} (hc : ∀ u w, 0 ≤ c u w) (ξ : V → ℝ) (u w : V) :
    0 ≤ rflow ε c ξ u w := le_min (le_max_right _ _) (hc u w)

lemma rflow_le (ε : ℝ) (c : V → V → ℝ) (ξ : V → ℝ) (u w : V) : rflow ε c ξ u w ≤ c u w := min_le_right _ _

lemma rflow_pos {ε : ℝ} {c : V → V → ℝ} {ξ : V → ℝ} {u w : V} (h : 0 < rflow ε c ξ u w) : 0 < c u w :=
  lt_of_lt_of_le h (rflow_le ε c ξ u w)

/-- The objective lower bound for the regularized flow. -/
lemma rflow_obj {ε Cm : ℝ} (hε : 0 < ε) {c : V → V → ℝ} (hc : ∀ u w, 0 ≤ c u w) (hcm : ∀ u w, c u w ≤ Cm)
    (ξ : V → ℝ) (b : V → ℝ) :
    ∑ u, ∑ w, c u w * max (ξ u - ξ w) 0 - ∑ n, ξ n * b n - ε * ((Fintype.card V : ℝ) ^ 2 * Cm ^ 2) ≤
      ∑ n, ξ n * (divg (rflow ε c ξ) n - b n) := by
  have h1 : ∑ n, ξ n * (divg (rflow ε c ξ) n - b n) =
      ∑ u, ∑ w, rflow ε c ξ u w * (ξ u - ξ w) - ∑ n, ξ n * b n := by
    rw [← dot_divg]; simp only [mul_sub, sum_sub_distrib]
  rw [h1]
  have h2 : ∑ u, ∑ w, (c u w * max (ξ u - ξ w) 0 - ε * c u w ^ 2) ≤
      ∑ u, ∑ w, rflow ε c ξ u w * (ξ u - ξ w) :=
    sum_le_sum fun u _ => sum_le_sum fun w _ => arc_lb hε (hc u w)
  have h3 : ∑ u : V, ∑ w : V, ε * c u w ^ 2 ≤ ε * ((Fintype.card V : ℝ) ^ 2 * Cm ^ 2) := by
    have : ∀ u w, ε * c u w ^ 2 ≤ ε * Cm ^ 2 := fun u w =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc u w) (hcm u w) 2) hε.le
    calc ∑ u : V, ∑ w : V, ε * c u w ^ 2 ≤ ∑ u : V, ∑ w : V, ε * Cm ^ 2 :=
          sum_le_sum fun u _ => sum_le_sum fun w _ => this u w
      _ = ε * ((Fintype.card V : ℝ) ^ 2 * Cm ^ 2) := by
          simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  simp only [sum_sub_distrib] at h2
  linarith

/-- The clamp to the unit cube. -/
noncomputable def clampC (ξ : V → ℝ) : V → ℝ := fun i => max (-1) (min 1 (ξ i))

lemma continuous_clampC : Continuous (clampC : (V → ℝ) → V → ℝ) := by
  unfold clampC; fun_prop

lemma clampC_of_norm {ξ : V → ℝ} (h : ‖ξ‖ ≤ 1) : clampC ξ = ξ := by
  funext i
  have := (norm_le_pi_norm ξ i).trans h
  rw [Real.norm_eq_abs, abs_le] at this
  simp [clampC, max_eq_right, this.1, this.2]

lemma sq_norm_le_sum (e : V → ℝ) : ‖e‖ ^ 2 ≤ ∑ n, e n ^ 2 := by
  have h0 : 0 ≤ ∑ n, e n ^ 2 := sum_nonneg fun n _ => sq_nonneg _
  have : ‖e‖ ≤ √(∑ n, e n ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun n => ?_
    rw [Real.norm_eq_abs]
    apply Real.abs_le_sqrt
    exact single_le_sum (f := fun n => e n ^ 2) (fun n _ => sq_nonneg _) (mem_univ n)
  calc ‖e‖ ^ 2 ≤ (√(∑ n, e n ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = _ := Real.sq_sqrt h0

/-- **The Brouwer step.** -/
theorem brouwer_step (hB : BrouwerFixedPoint) (cξ : (V → ℝ) → V → V → ℝ)
    (hcont : ∀ u w, Continuous fun ξ => cξ ξ u w)
    {Cm K ε η : ℝ} (hc0 : ∀ ξ u w, 0 ≤ cξ ξ u w) (hcm : ∀ ξ u w, cξ ξ u w ≤ Cm) (b : V → ℝ)
    (hlow : ∀ ξ, -K ≤ ∑ u, ∑ w, cξ ξ u w * max (ξ u - ξ w) 0 - ∑ n, ξ n * b n)
    (hε : 0 < ε) (hη : 0 < η) (hsmall : K + ε * ((Fintype.card V : ℝ) ^ 2 * Cm ^ 2) < η) :
    ∃ ξ : V → ℝ, ∀ n, |divg (rflow ε (cξ ξ) ξ) n - b n| ≤ η := by
  by_contra hcon
  push Not at hcon
  set e : (V → ℝ) → V → ℝ := fun ξ n => divg (rflow ε (cξ ξ) ξ) n - b n with he
  have hepos : ∀ ξ, η < ‖e ξ‖ := by
    intro ξ
    obtain ⟨n, hn⟩ := hcon ξ
    exact lt_of_lt_of_le hn (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (e ξ) n)
  have hecont : Continuous e := by
    apply continuous_pi; intro n
    simp only [he, divg, rflow]
    fun_prop
  set g : (V → ℝ) → V → ℝ := fun ξ => -(‖e (clampC ξ)‖⁻¹ • e (clampC ξ)) with hg
  have hgcont : Continuous g := by
    have h1 : Continuous fun ξ => e (clampC ξ) := hecont.comp continuous_clampC
    have h2 : Continuous fun ξ => ‖e (clampC ξ)‖⁻¹ :=
      (continuous_norm.comp h1).inv₀ fun ξ => (lt_trans hη (hepos _)).ne'
    exact (h2.smul h1).neg
  have hgmap : ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ 1 := by
    intro x _
    simp only [hg, norm_neg, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ (lt_trans hη (hepos _)).ne']
  obtain ⟨x, hx, hfix⟩ := hB V g hgcont hgmap
  set E := e x
  have hEpos : 0 < ‖E‖ := lt_trans hη (hepos x)
  have hxE : ∀ n, x n = -(‖E‖⁻¹ * E n) := fun n => by
    have := congrFun hfix n
    simp only [hg, clampC_of_norm hx, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hdot : ∑ n, x n * E n = -(‖E‖⁻¹ * ∑ n, E n ^ 2) := by
    simp only [hxE, mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hsq := sq_norm_le_sum E
  have hup : ∑ n, x n * E n ≤ -‖E‖ := by
    rw [hdot, neg_le_neg_iff, le_inv_mul_iff₀ hEpos]
    nlinarith
  have hlo := rflow_obj hε (hc0 x) (hcm x) x b
  have := hlow x
  have hEη := hepos x
  linarith

end X1362
