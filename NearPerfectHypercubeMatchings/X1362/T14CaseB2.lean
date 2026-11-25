import X1362.T14CaseB1

/-!
# The mixed case: the hole surplus is large

`X1362-proof.md` l. 2349–2351. In the mixed orientation (slab zero nearly
full, slab one nearly empty), the lower bound `hprime_lower`, the global
reduced-deficit estimate `pd_global` and `|Δ₀| ≤ r` give, for
`β, θ ≤ (D/d)²/10⁴` and `r ≤ θ k_a`, a positive hole surplus with
`D k_a ≤ 3 d h'` (**`hp_large`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

set_option maxHeartbeats 1000000 in
open Classical in
theorem hp_large (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {θ β D : ℝ}
    (hd : 0 < d) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000) (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka)
    (hlogT : logb 2 ((((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ Y).card : ℝ) +
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ X).card) ≤ d - D / 2)
    (hlogP : logb 2 (((X.filter fun v => v.1 = true).card : ℝ) + (Y.filter fun v => v.1 = true).card) ≤ d - D / 2)
    (hpos : 0 < β * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) -
      (1 - β) * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
      β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)) - 4 * eF C X Y / d) :
    0 < ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card ∧
      D * ka ≤ 3 * d * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hkr : (0 : ℝ) < ka := by exact_mod_cast hka
  have hDd1 : D / d ≤ 1 := (div_le_one hdr).mpr hDd
  have hDd0 : 0 < D / d := div_pos hD0 hdr
  have hsq : (D / d) ^ 2 ≤ D / d := by
    rw [sq]; exact mul_le_of_le_one_left hDd0.le hDd1
  have hβ1 : β ≤ 1 / 10000 := by linarith
  have hθc : θ ≤ D / d / 10000 := by linarith
  have hpl := hprime_lower hN hd hD0.le hDd ka hka0 hka1 hlogT hlogP
  have hpd := pd_global hN hβ0 (by linarith) hd hpos
  have hsd := C.slab0_diff hd
  set hp : ℝ := ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card
  set S : ℝ := (B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card
  set Δ : ℝ := ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false).card : ℝ) -
    (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false).card
  set r : ℝ := (C.Om.card : ℝ)
  set q : ℝ := eF C X Y / d
  set c : ℝ := D / (2 * d)
  set M : ℝ := max hp 0
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hc0 : 0 < c := div_pos hD0 (by positivity)
  have hc1 : c ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hcD : D / d = 2 * c := by simp only [c]; field_simp
  have e4 : 4 * (eF C X Y : ℝ) / d = 4 * q := by simp only [q]; ring
  rw [e4] at hpl
  -- step 1: the deficit term
  have hS0 := abs_nonneg S
  have hΔS : -(r + |S|) ≤ Δ - S := by
    have := neg_abs_le S; have := (abs_le.mp hsd).1
    have := le_abs_self S; linarith
  have h1 : (1 + c) * (-(r + |S|)) ≤ (1 + c) * (Δ - S) := mul_le_mul_of_nonneg_left hΔS (by linarith)
  have h1' : (3 / 2) * (-(r + |S|)) ≤ (1 + c) * (-(r + |S|)) :=
    mul_le_mul_of_nonpos_right (by linarith) (by linarith)
  have h2 : c * (2 * r) ≤ 1 / 2 * (2 * r) := mul_le_mul_of_nonneg_right hc1 (by linarith)
  have e5 : c * ((ka : ℝ) - 2 * r) = c * ka - c * (2 * r) := by ring
  rw [e5] at hpl
  -- step 2: the erasure terms
  have h3 : θ * ka ≤ (2 * c / 10000) * ka := mul_le_mul_of_nonneg_right (by rw [← hcD]; exact hθc) hkr.le
  have hcka : 0 < c * ka := mul_pos hc0 hkr
  have hM0 : 0 ≤ M := le_max_right hp 0
  have h4 : β * M ≤ 1 / 10000 * M := mul_le_mul_of_nonneg_right hβ1 hM0
  have h5 : β * r ≤ 1 / 10000 * r := mul_le_mul_of_nonneg_right hβ1 hr0
  have key : 9913 / 10000 * (c * ka) - 12 * (β * M) ≤ hp := by
    have e6 : (2 * c / 10000) * (ka : ℝ) = 1 / 5000 * (c * ka) := by ring
    rw [e6] at h3
    linarith
  have hpos' : 0 < hp := by
    by_contra hneg
    rw [not_lt] at hneg
    have : M = 0 := max_eq_right hneg
    rw [this] at key; linarith
  have hMhp : M = hp := max_eq_left hpos'.le
  rw [hMhp] at h4 key
  refine ⟨hpos', ?_⟩
  have : D * ka = 2 * d * (c * ka) := by simp only [c]; field_simp
  rw [this]
  nlinarith
