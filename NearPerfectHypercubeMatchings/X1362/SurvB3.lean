import X1362.SurvB2
import X1362.PhaseMean

/-!
# Survivor assembly, stage R1: the budget of the switching step

`X1362-proof.md` l. 3104–3108 and 3115–3121. The sampled signed exposure of
the active labels of slab `false` (the quantity in the budget of
`survivor_forest`) is the global test value plus the signed active holes. The
global test concentrates around its mean, and `phase_mean` puts the mean
within `2/q` of minus the signed holes, so the quantity is at most `tg + 2/q`
(**`budget_active`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
/-- The global test set: active covered labels of slab `false`. -/
noncomputable def globN (C : ErasedChart d) : Finset (Lab d ⊕ Lab d) :=
  (univ.filter fun v : Lab d => C.Act v ∧ C.Cov v ∧ v.1 = false).map ErasedChart.cpE

/-- The global test coefficients: the parity sign. -/
noncomputable def globA : Lab d ⊕ Lab d → ℝ := fun z => (sg (ErasedChart.labOf z) : ℝ)

lemma globA_abs (z : Lab d ⊕ Lab d) : |(globA z : ℝ)| ≤ 1 := by
  unfold globA sg; split_ifs <;> norm_num

open Classical in
/-- **The budget of the switching step.** -/
theorem budget_active {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (Om : Finset (Cube d)) (F : RForest (Lab d ⊕ Lab d)) (x : Lab d ⊕ Lab d → ℝ) (L : ℕ) (ω)
    {tg : ℝ} {q : ℕ}
    (hglob : |F.test L (globN (chartOf M hM j Om)) globA ω -
      ∑ v ∈ globN (chartOf M hM j Om), globA v * pPr (F.plaw x) (fun ω => F.expo L ω v)| ≤ tg)
    (hph : |∑ v ∈ univ.filter (fun v : Lab d => v.1 = false),
        ((if (chartOf M hM j Om).Act v ∧ (chartOf M hM j Om).Cov v then (sg v : ℝ) *
          pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v)) else 0) +
        (if (chartOf M hM j Om).Hole v then (sg v : ℝ) else 0))| ≤ 2 / q) :
    ((|∑ x ∈ aslab j Om false, (if x ∈ holes M then cs j x else
        if F.covered L ω (ErasedChart.cp (labEquiv j x)) then 0 else cs j x)| : ℤ) : ℝ) ≤ tg + 2 / q := by
  set C := chartOf M hM j Om
  set e := labEquiv j
  set f : Lab d → ℤ := fun v => if ¬ C.Cov v then sg v else
    if F.covered L ω (ErasedChart.cp v) then 0 else sg v
  set S := univ.filter fun v : Lab d => v.1 = false ∧ C.Act v
  have hS1 : ∑ x ∈ aslab j Om false, (if x ∈ holes M then cs j x else
      if F.covered L ω (ErasedChart.cp (e x)) then 0 else cs j x) = ∑ v ∈ S, f v := by
    apply Finset.sum_equiv e
    · intro x
      simp only [aslab, slabC, Finset.mem_filter, mem_univ, true_and, S]
      rfl
    · intro x _
      simp only [f, cs]
      by_cases hx : x ∈ holes M
      · have h' : ¬ C.Cov (e x) := (chartOf_not_cov_iff hM j Om x).mpr hx
        simp [hx, h', e]
      · have h' : C.Cov (e x) := by
          by_contra h; exact hx ((chartOf_not_cov_iff hM j Om x).mp h)
        simp [hx, h', e]
  -- the test value and its mean as sums over labels
  set Sc := univ.filter fun v : Lab d => C.Act v ∧ C.Cov v ∧ v.1 = false
  have htest : F.test L (globN C) globA ω =
      ∑ v ∈ Sc, (sg v : ℝ) * (if F.expo L ω (ErasedChart.cp v) then 1 else 0) := by
    unfold RForest.test globN
    rw [sum_map]
    apply sum_congr (by ext v; simp [Sc])
    intro v _
    simp only [globA, ErasedChart.cpE, Function.Embedding.coeFn_mk, ErasedChart.labOf_cp]
    by_cases h : F.expo L ω (ErasedChart.cp v) <;> simp [h]
  have hmean : ∑ v ∈ globN C, globA v * pPr (F.plaw x) (fun ω => F.expo L ω v) =
      ∑ v ∈ Sc, (sg v : ℝ) * pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v)) := by
    unfold globN; rw [sum_map]
    apply sum_congr (by ext v; simp [Sc])
    intro v _
    simp [globA, ErasedChart.cpE]
  -- the phase sum split
  set Hs := ∑ v ∈ univ.filter (fun v : Lab d => v.1 = false), (if C.Hole v then (sg v : ℝ) else 0)
  have hph' : ∑ v ∈ univ.filter (fun v : Lab d => v.1 = false),
      ((if C.Act v ∧ C.Cov v then (sg v : ℝ) *
        pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v)) else 0) +
      (if C.Hole v then (sg v : ℝ) else 0)) =
      ∑ v ∈ Sc, (sg v : ℝ) * pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v)) + Hs := by
    rw [sum_add_distrib]
    congr 1
    rw [← sum_filter]
    congr 1; ext v; simp only [Sc, Finset.mem_filter, mem_univ, true_and]; tauto
  -- the budget sum
  have hfS : ((∑ v ∈ S, f v : ℤ) : ℝ) =
      ∑ v ∈ Sc, (sg v : ℝ) * (if F.expo L ω (ErasedChart.cp v) then 1 else 0) + Hs := by
    push_cast
    have hpt : ∀ v ∈ S, ((f v : ℤ) : ℝ) = (if C.Act v ∧ C.Cov v then (sg v : ℝ) *
        (if F.expo L ω (ErasedChart.cp v) then 1 else 0) else 0) + (if C.Hole v then (sg v : ℝ) else 0) := by
      intro v hv
      have ha : C.Act v := (Finset.mem_filter.mp hv).2.2
      simp only [f]
      by_cases hc : C.Cov v
      · have hnh : ¬ C.Hole v := fun h => h.2 hc
        simp only [hc, not_true_eq_false, ↓reduceIte, ha, and_self, hnh, add_zero]
        rw [F.expo_iff]
        by_cases hcv : F.covered L ω (ErasedChart.cp v) <;> simp [hcv]
      · have hh : C.Hole v := ⟨ha, hc⟩
        simp [hc, hh, ha]
    rw [sum_congr rfl hpt, sum_add_distrib]
    congr 1
    · rw [← sum_filter]; congr 1; ext v; simp only [S, Sc, Finset.mem_filter, mem_univ, true_and]; tauto
    · simp only [Hs]
      rw [← sum_filter, ← sum_filter]; congr 1; ext v
      simp only [S, Finset.mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.1⟩, h2⟩
  rw [hS1, Int.cast_abs, hfS]
  rw [htest, hmean] at hglob
  rw [hph'] at hph
  calc |∑ v ∈ Sc, (sg v : ℝ) * (if F.expo L ω (ErasedChart.cp v) then 1 else 0) + Hs|
      ≤ |∑ v ∈ Sc, (sg v : ℝ) * (if F.expo L ω (ErasedChart.cp v) then 1 else 0) -
          ∑ v ∈ Sc, (sg v : ℝ) * pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v))| +
        |∑ v ∈ Sc, (sg v : ℝ) * pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v)) + Hs| := by
        rw [show ∑ v ∈ Sc, (sg v : ℝ) * (if F.expo L ω (ErasedChart.cp v) then 1 else 0) + Hs =
          (∑ v ∈ Sc, (sg v : ℝ) * (if F.expo L ω (ErasedChart.cp v) then 1 else 0) -
            ∑ v ∈ Sc, (sg v : ℝ) * pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v))) +
          (∑ v ∈ Sc, (sg v : ℝ) * pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v)) + Hs) by ring]
        exact abs_add_le _ _
    _ ≤ tg + 2 / q := add_le_add hglob hph

end X1362
