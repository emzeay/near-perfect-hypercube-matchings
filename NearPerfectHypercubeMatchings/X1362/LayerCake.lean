import Mathlib

/-!
# The threshold integral

`X1362-proof.md` l. 2381–2387. For capacities `c ≥ 0`, demands `b` with
`Σ b = 0` and prices `ξ` on a finite node set,
`Σ_{u,w} c(u,w) (ξ_u - ξ_w)₊ - ξ·b = - ∫ def(Q_t) dt`, the integral of the
deficits of the threshold cuts `Q_t = {ξ > t}`. If every threshold outside a
set `B` of measure at most `L` has nonpositive deficit, and every deficit is
at most `Dm`, the left side is at least `-Dm L` (**`layer_cake`**).
-/

namespace X1362

open MeasureTheory Set Real

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The threshold cut. -/
noncomputable def lcThr (ξ : V → ℝ) (t : ℝ) : Finset V := Finset.univ.filter fun n => t < ξ n

/-- The deficit of a cut. -/
noncomputable def lcDef (c : V → V → ℝ) (b : V → ℝ) (Q : Finset V) : ℝ :=
  ∑ n ∈ Q, b n - ∑ u ∈ Q, ∑ w ∈ Qᶜ, c u w

lemma volume_real_Ico (p q : ℝ) : volume.real (Ico p q) = max (q - p) 0 := by
  rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal']

/-- The integrand. -/
noncomputable def lcG (c : V → V → ℝ) (b : V → ℝ) (ξ : V → ℝ) (m : ℝ) (t : ℝ) : ℝ :=
  ∑ u, ∑ w, c u w * (Ico (ξ w) (ξ u)).indicator 1 t - ∑ n, b n * (Ico m (ξ n)).indicator 1 t

lemma integrable_ind (p q : ℝ) (a : ℝ) : Integrable (fun t : ℝ => a * (Ico p q).indicator 1 t) := by
  apply Integrable.const_mul
  rw [integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by simp [Real.volume_Ico])

lemma integrable_lcG (c : V → V → ℝ) (b : V → ℝ) (ξ : V → ℝ) (m : ℝ) : Integrable (lcG c b ξ m) := by
  unfold lcG
  apply Integrable.sub
  · exact integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun w _ => integrable_ind _ _ _
  · exact integrable_finsetSum _ fun n _ => integrable_ind _ _ _

lemma integral_lcG (c : V → V → ℝ) (b : V → ℝ) (hb : ∑ n, b n = 0) (ξ : V → ℝ) {m : ℝ}
    (hm : ∀ n, m ≤ ξ n) :
    ∫ t, lcG c b ξ m t = ∑ u, ∑ w, c u w * max (ξ u - ξ w) 0 - ∑ n, ξ n * b n := by
  unfold lcG
  rw [integral_sub (integrable_finsetSum _ fun u _ => integrable_finsetSum _ fun w _ => integrable_ind _ _ _)
    (integrable_finsetSum _ fun n _ => integrable_ind _ _ _)]
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun w _ => integrable_ind _ _ _,
    integral_finsetSum _ fun n _ => integrable_ind _ _ _]
  have h1 : ∀ u, ∫ t, ∑ w, c u w * (Ico (ξ w) (ξ u)).indicator 1 t = ∑ w, c u w * max (ξ u - ξ w) 0 := by
    intro u
    rw [integral_finsetSum _ fun w _ => integrable_ind _ _ _]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [integral_const_mul, integral_indicator_one measurableSet_Ico, volume_real_Ico]
  have h2 : ∀ n, ∫ t, b n * (Ico m (ξ n)).indicator 1 t = b n * (ξ n - m) := by
    intro n
    rw [integral_const_mul, integral_indicator_one measurableSet_Ico, volume_real_Ico,
      max_eq_left (by linarith [hm n])]
  simp only [h1, h2]
  have : ∑ n, b n * (ξ n - m) = ∑ n, ξ n * b n - m * ∑ n, b n := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [this, hb]; ring

open Classical in
lemma lcG_eq (c : V → V → ℝ) (b : V → ℝ) (ξ : V → ℝ) {m t : ℝ} (hmt : m ≤ t) :
    lcG c b ξ m t = - lcDef c b (lcThr ξ t) := by
  unfold lcG lcDef lcThr
  have e1 : ∑ n ∈ Finset.univ.filter (fun n => t < ξ n), b n = ∑ n, b n * (Ico m (ξ n)).indicator 1 t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : t < ξ n
    · rw [if_pos h, indicator_of_mem (show t ∈ Ico m (ξ n) from ⟨hmt, h⟩)]; simp
    · rw [if_neg h, indicator_of_notMem (show t ∉ Ico m (ξ n) from fun h' => h h'.2)]; simp
  have e2 : ∑ u ∈ Finset.univ.filter (fun n => t < ξ n), ∑ w ∈ (Finset.univ.filter (fun n => t < ξ n))ᶜ, c u w =
      ∑ u, ∑ w, c u w * (Ico (ξ w) (ξ u)).indicator 1 t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : t < ξ u
    · rw [if_pos hu]
      have : (Finset.univ.filter (fun n => t < ξ n))ᶜ = Finset.univ.filter (fun n => ¬ t < ξ n) := by
        ext n; simp
      rw [this, Finset.sum_filter]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : t < ξ w
      · rw [if_neg (not_not.mpr hw), indicator_of_notMem (show t ∉ Ico (ξ w) (ξ u) from fun h => by
          linarith [h.1])]; simp
      · rw [if_pos hw, indicator_of_mem (show t ∈ Ico (ξ w) (ξ u) from ⟨by linarith [not_lt.mp hw], hu⟩)]; simp
    · rw [if_neg hu]
      symm
      refine Finset.sum_eq_zero fun w _ => ?_
      rw [indicator_of_notMem (show t ∉ Ico (ξ w) (ξ u) from fun h => hu h.2)]; simp
  rw [e1, e2]; ring

lemma lcG_below (c : V → V → ℝ) (b : V → ℝ) (ξ : V → ℝ) {m t : ℝ} (hm : ∀ n, m ≤ ξ n) (ht : t < m) :
    lcG c b ξ m t = 0 := by
  unfold lcG
  have h1 : ∀ u w, (Ico (ξ w) (ξ u)).indicator (1 : ℝ → ℝ) t = 0 := fun u w =>
    indicator_of_notMem (fun h => by linarith [h.1, hm w]) _
  have h2 : ∀ n, (Ico m (ξ n)).indicator (1 : ℝ → ℝ) t = 0 := fun n =>
    indicator_of_notMem (fun h => by linarith [h.1]) _
  simp [h1, h2]

/-- **The threshold integral bound.** -/
theorem layer_cake (c : V → V → ℝ) (b : V → ℝ) (hb : ∑ n, b n = 0) (ξ : V → ℝ) {m Dm L : ℝ}
    (hm : ∀ n, m ≤ ξ n) (hDm0 : 0 ≤ Dm) (hDm : ∀ t, lcDef c b (lcThr ξ t) ≤ Dm)
    {B : Set ℝ} (hB : MeasurableSet B) (hBfin : volume B ≠ ⊤) (hBL : volume.real B ≤ L)
    (hpaid : ∀ t, m ≤ t → t ∉ B → lcDef c b (lcThr ξ t) ≤ 0) :
    -(Dm * L) ≤ ∑ u, ∑ w, c u w * max (ξ u - ξ w) 0 - ∑ n, ξ n * b n := by
  rw [← integral_lcG c b hb ξ hm]
  have hint : Integrable (fun t : ℝ => -Dm * B.indicator 1 t) := by
    apply Integrable.const_mul
    rw [integrable_indicator_iff hB]
    exact integrableOn_const hBfin
  have hle : (fun t : ℝ => -Dm * B.indicator 1 t) ≤ lcG c b ξ m := by
    intro t
    show -Dm * B.indicator 1 t ≤ lcG c b ξ m t
    by_cases hmt : m ≤ t
    · rw [lcG_eq c b ξ hmt]
      by_cases htB : t ∈ B
      · rw [indicator_of_mem htB]; simp only [Pi.one_apply, mul_one]; linarith [hDm t]
      · rw [indicator_of_notMem htB]; simp only [mul_zero]; linarith [hpaid t hmt htB]
    · rw [lcG_below c b ξ hm (not_le.mp hmt)]
      by_cases htB : t ∈ B
      · rw [indicator_of_mem htB]; simp only [Pi.one_apply, mul_one]; linarith
      · rw [indicator_of_notMem htB]; simp
  have := integral_mono hint (integrable_lcG c b ξ m) hle
  rw [integral_const_mul, integral_indicator_one hB] at this
  have h2 : -Dm * volume.real B ≥ -(Dm * L) := by
    have := mul_le_mul_of_nonneg_left hBL hDm0; linarith
  linarith

end X1362
