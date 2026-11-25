import X1362.T14CaseB2

/-!
# The mixed case: auxiliary bounds

* `logb_le_of_le'`: the logarithm condition passes to smaller sizes;
* `errZ7_le`: `errZ7 z ≤ z(1 + 32√2 R7 + θ d) + 3N` for `0 ≤ z ≤ N`;
* `Z_le` (`X1362-proof.md` l. 2324–2341 with `gamma_le`): the signed
  population `P + Q - T - U - 2G + X_H - Y_H` is at most `-h' + 2r`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

lemma logb_le_of_le' {x y c : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : logb 2 y ≤ c) (hc : 0 ≤ c) :
    logb 2 x ≤ c := by
  rcases hx.eq_or_lt with rfl | hx'
  · simpa using hc
  · exact (logb_le_logb_of_le (by norm_num) hx' hxy).trans hy

lemma R7_nonneg (d : ℕ) : 0 ≤ R7 d := by unfold R7; positivity

lemma sqrt2_le : 32 * √(2 : ℝ) ≤ 46 := by
  have : √(2 : ℝ) ≤ 1.42 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  linarith

lemma errZ7_le {θ N z : ℝ} (hz : 0 ≤ z) (hzN : z ≤ N) (hN : 0 < N) :
    errZ7 d θ N z ≤ z * (1 + 32 * √2 * R7 d + θ * d) + 3 * N := by
  unfold errZ7
  have := abs_mul_logb_le hz hN (by linarith)
  linarith

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
lemma act_split (e : ZMod 2) :
    ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = e).card : ℝ) =
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = e ∧ v.1 = false).card +
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = e ∧ v.1 = true).card := by
  have hdisj : Disjoint (univ.filter fun v : Lab d => C.Act v ∧ lpar v = e ∧ v.1 = false)
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = e ∧ v.1 = true) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (mem_filter.mp h1).2.2.2; have b := (mem_filter.mp h2).2.2.2
    rw [a] at b; exact absurd b (by decide)
  have : (univ.filter fun v : Lab d => C.Act v ∧ lpar v = e) =
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = e ∧ v.1 = false) ∪
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = e ∧ v.1 = true) := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_union]; cases v.1 <;> simp
  rw [this, card_union_of_disjoint hdisj]; push_cast; ring

open Classical in
/-- **The signed population is at most `-h' + 2r`.** -/
theorem Z_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((A.filter fun v => v.1 = true).card : ℝ) + (B.filter fun v => v.1 = true).card -
        ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card -
        ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card -
        2 * (A.filter fun a => C.Good B a).card + (X.filter fun x => ¬ C.Cov x).card -
        (Y.filter fun y => ¬ C.Cov y).card ≤
      -(((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) + 2 * C.Om.card := by
  set E0 := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false
  set O0 := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false
  have hA := card_decomp A E0 (fun v hv h => mem_filter.mpr ⟨mem_univ _, (hN.hA v hv).1, (hN.hA v hv).2, h⟩)
    (fun v hv => (mem_filter.mp hv).2.2.2)
  have hB := card_decomp B O0 (fun v hv h => mem_filter.mpr ⟨mem_univ _, (hN.hB v hv).1,
    (lpar_cases v).resolve_left (hN.hB v hv).2, h⟩) (fun v hv => (mem_filter.mp hv).2.2.2)
  have hg := gamma_le hN
  have hEv := act_split (C := C) 0
  have hE1 : ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = true).card : ℝ) = O0.card := by
    exact_mod_cast E1_eq_O0
  have horph : ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).card : ℝ) ≤
      2 * C.Om.card := by
    have h := card_orphans_le (C := C)
    have h2 : (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).card ≤
        (univ.filter fun v : Lab d => C.Act v ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).card :=
      card_le_card fun v hv => by
        simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact ⟨hv.1, hv.2.2⟩
    exact_mod_cast h2.trans h
  have hyh : (0 : ℝ) ≤ (Y.filter fun y => ¬ C.Cov y).card := Nat.cast_nonneg _
  linarith

end ErasedChart

end X1362
