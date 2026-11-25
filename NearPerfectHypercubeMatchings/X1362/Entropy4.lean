import X1362.Entropy3

/-!
# Comparing predictors through relative entropy

`X1362-proof.md` l. 1993–2018. For laws `μ ≤ m ν` (a component of a mixture
of `m` laws):

* `kl_chain`: `KL(μ ‖ ν) = Σ_i E_μ kl(pred_μ i ‖ pred_ν i)` (natural
  logarithms);
* `kl_le_log`: `KL(μ ‖ ν) ≤ log m`;
* `bkl_hellinger`, `abs_sub_le_bkl`: `|p - q| ≤ 2 √kl(p ‖ q)`;
* **`pred_compare`**: `E_μ Σ_i √|pred_μ i - pred_ν i| ≤ √2 · √d · √(√d · √(log m))`,
  i.e. `√2 d^{3/4} (log m)^{1/4}`, by Cauchy–Schwarz twice.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- Bernoulli relative entropy, in the difference-of-logarithms form. -/
noncomputable def bkl (p q : ℝ) : ℝ := p * (log p - log q) + (1 - p) * (log (1 - p) - log (1 - q))

/-- Relative entropy of laws. -/
noncomputable def kl (μ ν : Cube d → ℝ) : ℝ := ∑ x, μ x * (log (μ x) - log (ν x))

/-- One term of the Hellinger bound. -/
lemma term_hellinger {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hac : q = 0 → p = 0) :
    2 * p - 2 * (√p * √q) ≤ p * (log p - log q) := by
  rcases hp.eq_or_lt with rfl | hp'
  · simp
  have hq' : 0 < q := by
    rcases hq.eq_or_lt with h | h
    · exact absurd (hac h.symm) hp'.ne'
    · exact h
  have hsp : 0 < √p := sqrt_pos.mpr hp'
  have hsq : 0 < √q := sqrt_pos.mpr hq'
  have hl := log_le_sub_one_of_pos (show 0 < √q / √p by positivity)
  have e : log p - log q = -2 * log (√q / √p) := by
    rw [log_div hsq.ne' hsp.ne', log_sqrt hq'.le, log_sqrt hp'.le]; ring
  rw [e]
  have h1 : p * (√q / √p) = √p * √q := by
    calc p * (√q / √p) = (√p * √p) * (√q / √p) := by rw [mul_self_sqrt hp]
      _ = √p * √q := by field_simp
  have : p * (√q / √p - 1) = √p * √q - p := by rw [mul_sub, mul_one, h1]
  nlinarith

/-- **Hellinger `≤` relative entropy.** -/
lemma bkl_hellinger {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hac0 : q = 0 → p = 0) (hac1 : q = 1 → p = 1) :
    (√p - √q) ^ 2 ≤ bkl p q := by
  have a := term_hellinger hp0 hq0 hac0
  have b := term_hellinger (show 0 ≤ 1 - p by linarith) (show 0 ≤ 1 - q by linarith)
    (fun h => by have := hac1 (by linarith); linarith)
  unfold bkl
  have hsp := sq_sqrt hp0; have hsq := sq_sqrt hq0
  have hsp' := sq_sqrt (show 0 ≤ 1 - p by linarith); have hsq' := sq_sqrt (show 0 ≤ 1 - q by linarith)
  have hsq2 : 0 ≤ (√(1 - p) - √(1 - q)) ^ 2 := sq_nonneg _
  nlinarith

lemma abs_sub_le_bkl {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hac0 : q = 0 → p = 0) (hac1 : q = 1 → p = 1) :
    |p - q| ≤ 2 * √(bkl p q) := by
  have h := bkl_hellinger hp0 hp1 hq0 hq1 hac0 hac1
  have h1 : |√p - √q| ≤ √(bkl p q) := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt h
  have e : p - q = (√p - √q) * (√p + √q) := by
    rw [show (√p - √q) * (√p + √q) = √p ^ 2 - √q ^ 2 by ring, sq_sqrt hp0, sq_sqrt hq0]
  have hs : √p + √q ≤ 2 := by
    have := sqrt_le_one.mpr hp1; have := sqrt_le_one.mpr hq1; linarith
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √p + √q)]
  calc |√p - √q| * (√p + √q) ≤ √(bkl p q) * 2 :=
        mul_le_mul h1 hs (by positivity) (sqrt_nonneg _)
    _ = 2 * √(bkl p q) := by ring

open Classical in
/-- Absolute continuity of the predictors. -/
lemma pred_ac {μ ν : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) {m : ℝ}
    (hle : ∀ x, μ x ≤ m * ν x) (i : Fin d) (x : Cube d) (hx : 0 < pmass μ i x) :
    (pred ν i x = 0 → pred μ i x = 0) ∧ (pred ν i x = 1 → pred μ i x = 1) := by
  have hmass : ∀ T ⊆ preCls i x, ∑ y ∈ T, ν y = 0 → ∑ y ∈ T, μ y = 0 := by
    intro T _ hT
    have h0 : ∀ y ∈ T, ν y = 0 := (sum_eq_zero_iff_of_nonneg fun y _ => hν y).mp hT
    apply sum_eq_zero; intro y hy
    exact le_antisymm (by have := hle y; rw [h0 y hy, mul_zero] at this; exact this) (hμ y)
  have hνpos : 0 < pmass ν i x := by
    by_contra h; push Not at h
    have := hmass (preCls i x) subset_rfl (le_antisymm h (pmass_nonneg hν i x))
    unfold pmass at hx; linarith
  constructor
  · intro h0
    unfold pred at h0 ⊢
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · rw [hmass _ (filter_subset _ _) h0, zero_div]
    · exact absurd h0 hνpos.ne'
  · intro h1
    unfold pred at h1 ⊢
    rw [div_eq_one_iff_eq hνpos.ne'] at h1
    rw [div_eq_one_iff_eq hx.ne']
    have e1 := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true) ν
    have e2 := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true) μ
    have hz := hmass ((preCls i x).filter fun y => ¬ y i = true) (filter_subset _ _) (by
      unfold pmass at h1; linarith)
    unfold pmass; linarith

lemma bkl_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hac0 : q = 0 → p = 0) (hac1 : q = 1 → p = 1) : 0 ≤ bkl p q :=
  (sq_nonneg _).trans (bkl_hellinger hp0 hp1 hq0 hq1 hac0 hac1)

open Classical in
/-- **The chain rule for relative entropy.** -/
theorem kl_chain {μ ν : Cube d → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) (hac : ∀ x, ν x = 0 → μ x = 0) :
    kl μ ν = ∑ i : Fin d, ∑ x, μ x * bkl (pred μ i x) (pred ν i x) := by
  have h1 : kl μ ν = ∑ i : Fin d, ∑ x, μ x * (log (cprob μ i x) - log (cprob ν i x)) := by
    unfold kl
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    rcases (hμ.nonneg x).eq_or_lt with h | h
    · rw [← h]; simp
    · have hνx : 0 < ν x := by
        rcases (hν.nonneg x).eq_or_lt with h' | h'
        · exact absurd (hac x h'.symm) h.ne'
        · exact h'
      rw [← mul_sum, sum_sub_distrib, ← log_eq_sum hμ h, ← log_eq_sum hν hνx]
  rw [h1]
  apply sum_congr rfl; intro i _
  rw [tower μ hμ.nonneg i]
  apply sum_congr rfl; intro x _
  rcases (pmass_nonneg hμ.nonneg i x).eq_or_lt with hm | hm
  · have : μ x = 0 := le_antisymm (hm ▸ le_pmass hμ.nonneg i x) (hμ.nonneg x)
    rw [this, zero_mul, zero_mul]
  · congr 1
    set p := pred μ i x
    set q := pred ν i x
    have hS1 : ∑ y ∈ (preCls i x).filter (fun y => y i = true), μ y = p * pmass μ i x := by
      simp only [p, pred]; rw [div_mul_cancel₀ _ hm.ne']
    have hS0 : ∑ y ∈ (preCls i x).filter (fun y => ¬ y i = true), μ y = (1 - p) * pmass μ i x := by
      have := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true) μ
      rw [sub_mul, one_mul, ← hS1]; unfold pmass; linarith
    have hsplit := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true)
      (fun y => μ y * (log (cprob μ i y) - log (cprob ν i y)))
    have hT : ∑ y ∈ (preCls i x).filter (fun y => y i = true), μ y * (log (cprob μ i y) - log (cprob ν i y)) =
        p * pmass μ i x * (log p - log q) := by
      rw [← hS1, sum_mul]; apply sum_congr rfl; intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      have e1 : cprob μ i y = p := by
        unfold cprob; rw [if_pos hy2]; exact pred_congr (pre_symm (mem_filter.mp hy1).2)
      have e2 : cprob ν i y = q := by
        unfold cprob; rw [if_pos hy2]; exact pred_congr (pre_symm (mem_filter.mp hy1).2)
      rw [e1, e2]
    have hF : ∑ y ∈ (preCls i x).filter (fun y => ¬ y i = true), μ y * (log (cprob μ i y) - log (cprob ν i y)) =
        (1 - p) * pmass μ i x * (log (1 - p) - log (1 - q)) := by
      rw [← hS0, sum_mul]; apply sum_congr rfl; intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      have e1 : cprob μ i y = 1 - p := by
        unfold cprob; rw [if_neg hy2]; congr 1; exact pred_congr (pre_symm (mem_filter.mp hy1).2)
      have e2 : cprob ν i y = 1 - q := by
        unfold cprob; rw [if_neg hy2]; congr 1; exact pred_congr (pre_symm (mem_filter.mp hy1).2)
      rw [e1, e2]
    rw [← hsplit, hT, hF]
    unfold bkl
    field_simp

/-- **The mixture bound.** -/
theorem kl_le_log {μ ν : Cube d → ℝ} (hμ : IsLaw μ) {m : ℝ} (hm : 0 < m) (hle : ∀ x, μ x ≤ m * ν x) :
    kl μ ν ≤ log m := by
  unfold kl
  calc ∑ x, μ x * (log (μ x) - log (ν x)) ≤ ∑ x, μ x * log m := by
        apply sum_le_sum; intro x _
        rcases (hμ.nonneg x).eq_or_lt with h | h
        · rw [← h]; simp
        · apply mul_le_mul_of_nonneg_left _ h.le
          have hν : 0 < ν x := by
            have := hle x
            by_contra hc; push Not at hc
            have : m * ν x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hm.le hc
            linarith
          rw [← log_div h.ne' hν.ne']
          apply log_le_log (by positivity)
          rw [div_le_iff₀ hν]; exact hle x
    _ = log m := by rw [← sum_mul, hμ.sum_one, one_mul]

/-- Cauchy–Schwarz for a weighted square root. -/
lemma cs_sqrt {ι : Type*} (s : Finset ι) (w c : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, 0 ≤ c i) :
    ∑ i ∈ s, w i * √(c i) ≤ √(∑ i ∈ s, w i) * √(∑ i ∈ s, w i * c i) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(w i)) (fun i => √(w i) * √(c i))
  have e1 : ∀ i ∈ s, √(w i) * (√(w i) * √(c i)) = w i * √(c i) := by
    intro i hi; rw [← mul_assoc, mul_self_sqrt (hw i hi)]
  have e2 : ∀ i ∈ s, √(w i) ^ 2 = w i := fun i hi => sq_sqrt (hw i hi)
  have e3 : ∀ i ∈ s, (√(w i) * √(c i)) ^ 2 = w i * c i := by
    intro i hi; rw [mul_pow, sq_sqrt (hw i hi), sq_sqrt (hc i hi)]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_congr rfl e3] at h
  have hnn : 0 ≤ ∑ i ∈ s, w i * √(c i) := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sqrt_nonneg _)
  rw [← sqrt_mul (sum_nonneg hw)]
  exact le_sqrt_of_sq_le h

/-- Cauchy–Schwarz twice: a weighted fourth root. -/
lemma cs_four {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, w i * √(√(a i)) ≤ √(∑ i ∈ s, w i) * √(√(∑ i ∈ s, w i) * √(∑ i ∈ s, w i * a i)) := by
  have h1 := cs_sqrt s w (fun i => √(a i)) hw (fun i _ => sqrt_nonneg _)
  have h2 := cs_sqrt s w a hw ha
  refine h1.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h2) (sqrt_nonneg _))

open Classical in
/-- **Comparing a law's predictor with that of a mixture.** -/
theorem pred_compare {μ ν : Cube d → ℝ} (hμ : IsLaw μ) (hν : IsLaw ν) {m : ℝ} (hm : 1 ≤ m)
    (hle : ∀ x, μ x ≤ m * ν x) :
    ∑ x, μ x * ∑ i : Fin d, √|pred μ i x - pred ν i x| ≤
      √2 * (√d * √(√d * √(log m))) := by
  have hm0 : 0 < m := by linarith
  have hac : ∀ x, ν x = 0 → μ x = 0 := by
    intro x h; have := hle x; rw [h, mul_zero] at this; exact le_antisymm this (hμ.nonneg x)
  set a : Cube d × Fin d → ℝ := fun p => max (bkl (pred μ p.2 p.1) (pred ν p.2 p.1)) 0
  set w : Cube d × Fin d → ℝ := fun p => μ p.1
  have hpt : ∀ x i, μ x * √|pred μ i x - pred ν i x| ≤ √2 * (w (x, i) * √(√(a (x, i)))) := by
    intro x i
    rcases (hμ.nonneg x).eq_or_lt with h | h
    · simp [w, ← h]
    · have hpm : 0 < pmass μ i x := lt_of_lt_of_le h (le_pmass hμ.nonneg i x)
      obtain ⟨h0, h1⟩ := pred_ac hμ.nonneg hν.nonneg hle i x hpm
      have hb := abs_sub_le_bkl (pred_nonneg hμ.nonneg i x) (pred_le_one hμ.nonneg i x)
        (pred_nonneg hν.nonneg i x) (pred_le_one hν.nonneg i x) h0 h1
      have hbn := bkl_nonneg (pred_nonneg hμ.nonneg i x) (pred_le_one hμ.nonneg i x)
        (pred_nonneg hν.nonneg i x) (pred_le_one hν.nonneg i x) h0 h1
      simp only [w, a, max_eq_left hbn]
      have : √|pred μ i x - pred ν i x| ≤ √2 * √(√(bkl (pred μ i x) (pred ν i x))) := by
        rw [← sqrt_mul (by norm_num)]; exact sqrt_le_sqrt hb
      nlinarith [sqrt_nonneg (√(bkl (pred μ i x) (pred ν i x)))]
  have hsum : ∑ x, μ x * ∑ i : Fin d, √|pred μ i x - pred ν i x| ≤
      √2 * ∑ p : Cube d × Fin d, w p * √(√(a p)) := by
    rw [mul_sum, Fintype.sum_prod_type]
    apply sum_le_sum; intro x _
    rw [mul_sum]; exact sum_le_sum fun i _ => hpt x i
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  have hcs := cs_four univ w a (fun p _ => hμ.nonneg p.1) (fun p _ => le_max_right _ _)
  have hw : ∑ p : Cube d × Fin d, w p = d := by
    simp only [w, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum, hμ.sum_one, mul_one]
  have hwa : ∑ p : Cube d × Fin d, w p * a p = kl μ ν := by
    rw [kl_chain hμ hν hac, Fintype.sum_prod_type, sum_comm]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro x _
    simp only [w, a]
    rcases (hμ.nonneg x).eq_or_lt with h | h
    · rw [← h]; simp
    · have hpm : 0 < pmass μ i x := lt_of_lt_of_le h (le_pmass hμ.nonneg i x)
      obtain ⟨h0, h1⟩ := pred_ac hμ.nonneg hν.nonneg hle i x hpm
      rw [max_eq_left (bkl_nonneg (pred_nonneg hμ.nonneg i x) (pred_le_one hμ.nonneg i x)
        (pred_nonneg hν.nonneg i x) (pred_le_one hν.nonneg i x) h0 h1)]
  rw [hw, hwa] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (kl_le_log hμ hm0 hle)) (sqrt_nonneg _))) (sqrt_nonneg _))

end X1362
