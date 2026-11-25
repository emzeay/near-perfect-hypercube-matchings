import Mathlib

/-!
# The comparison weight of a predicted bit

`X1362-proof.md` l. 1962–2003. For a predicted probability `p` of a one,
with minority probability `t = min(p, 1 - p)`, put
`b(t) = (1 - H₂(t)) / (1 - 2t)` (and `b(1/2) = 0`). The majority bit gets
outward weight `b(t)`, the minority bit zero.

* `bw_nonneg`, `bw_le_one`: `0 ≤ b ≤ 1`, from `H₂(t) ≥ 2t` (concavity).
* `wt_net`: the expected net weight `p (w₁ - w₀) + (1 - p)(w₀ - w₁)` is
  `1 - H₂(p)`.
* `bw_holder`, `wt_holder`: `|b(s) - b(t)| ≤ 16 √|s - t|`, hence the same for
  the weights of either realized bit as functions of `p`. (This replaces the
  angle-Lipschitz bound of the manuscript; see PROGRESS.md.)
-/

namespace X1362

open Real

/-- Binary entropy in bits. -/
noncomputable def H2 (t : ℝ) : ℝ := binEntropy t / log 2

/-- The comparison weight. -/
noncomputable def bw (t : ℝ) : ℝ := if t < 1 / 2 then (1 - H2 t) / (1 - 2 * t) else 0

lemma log_two_pos' : 0 < log 2 := log_pos (by norm_num)

lemma H2_half : H2 (1 / 2) = 1 := by
  unfold H2; rw [one_div, binEntropy_two_inv, div_self log_two_pos'.ne']

lemma H2_one_sub (t : ℝ) : H2 (1 - t) = H2 t := by unfold H2; rw [binEntropy_one_sub]

lemma H2_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ H2 t :=
  div_nonneg (binEntropy_nonneg h0 h1) log_two_pos'.le

lemma H2_le_one (t : ℝ) : H2 t ≤ 1 := by
  unfold H2; rw [div_le_one log_two_pos']; exact binEntropy_le_log_two

/-- `H₂(t) ≥ 2t` on `[0, 1/2]`, by concavity. -/
lemma two_mul_le_H2 {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : 2 * t ≤ H2 t := by
  have hc := strictConcave_binEntropy.concaveOn
  have := hc.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show 0 ≤ 1 - 2 * t by linarith) (show 0 ≤ 2 * t by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, binEntropy_zero] at this
  have e : 2 * t * (1 / 2) = t := by ring
  rw [e, one_div, binEntropy_two_inv] at this
  unfold H2; rw [le_div_iff₀ log_two_pos']; linarith

lemma bw_nonneg {t : ℝ} (h0 : 0 ≤ t) : 0 ≤ bw t := by
  unfold bw; split_ifs with h
  · exact div_nonneg (by linarith [H2_le_one t]) (by linarith)
  · exact le_rfl

lemma bw_le_one {t : ℝ} (h0 : 0 ≤ t) : bw t ≤ 1 := by
  unfold bw; split_ifs with h
  · rw [div_le_one (by linarith)]; linarith [two_mul_le_H2 h0 h.le]
  · norm_num

/-- `t log (1/t) ≤ 2 √t` on `(0, 1]`. -/
lemma mul_log_inv_le {t : ℝ} (h0 : 0 < t) : t * log (1 / t) ≤ 2 * √t := by
  have hs : 0 < √t := sqrt_pos.mpr h0
  have e : log (1 / t) = 2 * log (1 / √t) := by
    rw [← log_rpow (by positivity), one_div, one_div, inv_rpow (sqrt_nonneg _)]
    congr 1; rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast, sq_sqrt h0.le]
  have hl := log_le_sub_one_of_pos (show 0 < 1 / √t by positivity)
  rw [e]
  have ht : t = √t * √t := (mul_self_sqrt h0.le).symm
  calc t * (2 * log (1 / √t)) ≤ t * (2 * (1 / √t - 1)) := by
        apply mul_le_mul_of_nonneg_left _ h0.le; linarith
    _ = 2 * (t / √t) - 2 * t := by ring
    _ = 2 * √t - 2 * t := by rw [div_sqrt]
    _ ≤ 2 * √t := by linarith

/-- `H₂(t) ≤ 5 √t` on `[0, 1]`. -/
lemma H2_le_sqrt {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : H2 t ≤ 5 * √t := by
  rcases h0.eq_or_lt with rfl | h0'
  · simp [H2]
  rcases h1.eq_or_lt with rfl | h1'
  · simp [H2]
  have hl2 := log_two_gt_d9
  unfold H2 binEntropy
  rw [div_le_iff₀ log_two_pos']
  have a1 : -t * log t ≤ 2 * √t := by
    have := mul_log_inv_le h0'
    rw [one_div, log_inv] at this; linarith
  have a2 : -(1 - t) * log (1 - t) ≤ t := by
    have := log_le_sub_one_of_pos (show 0 < 1 / (1 - t) by apply div_pos one_pos; linarith)
    rw [one_div, log_inv] at this
    have h3 : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp; ring
    rw [← one_div, h3] at this
    have h4 : 0 < 1 - t := by linarith
    have := mul_le_mul_of_nonneg_left this h4.le
    rw [mul_div_cancel₀ _ h4.ne'] at this
    linarith
  have hst : t ≤ √t := by
    have := sqrt_le_sqrt h1'.le
    rw [sqrt_one] at this
    calc t = √t * √t := (mul_self_sqrt h0).symm
      _ ≤ √t * 1 := mul_le_mul_of_nonneg_left this (sqrt_nonneg _)
      _ = √t := mul_one _
  have hsq : 0 ≤ √t := sqrt_nonneg _
  simp only [log_inv]
  have : 3 * √t ≤ 5 * √t * log 2 := by nlinarith
  nlinarith

/-- `1 - H₂` is convex on `[0, 1]`. -/
lemma convexOn_g : ConvexOn ℝ (Set.Icc 0 1) (fun t => 1 - H2 t) := by
  have hc := strictConcave_binEntropy.concaveOn
  have h2 : ConcaveOn ℝ (Set.Icc 0 1) (fun t => (log 2)⁻¹ • binEntropy t) :=
    hc.smul (inv_nonneg.mpr log_two_pos'.le)
  have h3 := (h2.neg).add (convexOn_const (1 : ℝ) (convex_Icc (0 : ℝ) 1))
  convert h3 using 1
  ext t; simp only [H2, Pi.add_apply, Pi.neg_apply, smul_eq_mul]; ring

lemma hasDerivAt_g {s : ℝ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    HasDerivAt (fun t => 1 - H2 t) (-((log (1 - s) - log s) / log 2)) s := by
  have := (hasDerivAt_binEntropy h0 h1).div_const (log 2)
  have h2 := this.const_sub 1
  simpa [H2] using h2

/-- `b(t) = -(1/2)` the slope of `1 - H₂` from `t` to `1/2`. -/
lemma bw_eq_slope {t : ℝ} (ht : t < 1 / 2) : bw t = -(1 / 2) * slope (fun t => 1 - H2 t) t (1 / 2) := by
  unfold bw; rw [if_pos ht, slope_def_field, H2_half]
  have : (1 : ℝ) / 2 - t ≠ 0 := by linarith
  have : 1 - 2 * t ≠ 0 := by linarith
  field_simp; ring

/-- Monotonicity: `b` is antitone on `[0, 1/2]`. -/
lemma bw_anti {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : bw t ≤ bw s := by
  rcases hst.eq_or_lt with rfl | hst'
  · exact le_rfl
  by_cases ht : t < 1 / 2
  · rw [bw_eq_slope ht, bw_eq_slope (hst'.trans ht)]
    have := convexOn_g.secant_mono (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      (show s ∈ Set.Icc 0 1 by constructor <;> linarith) (show t ∈ Set.Icc 0 1 by constructor <;> linarith)
      (by linarith) (by linarith) hst'.le
    simp only [slope_def_field]
    have e : ∀ x : ℝ, ((1 - H2 (1 / 2)) - (1 - H2 x)) / (1 / 2 - x) =
        ((1 - H2 x) - (1 - H2 (1 / 2))) / (x - 1 / 2) := by
      intro x; rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [e s, e t]
    linarith
  · unfold bw; rw [if_neg ht]; exact bw_nonneg hs

lemma three_slope (A B C a b c : ℝ) (h1 : b - a ≠ 0) (h2 : c - b ≠ 0) (h3 : c - a ≠ 0) :
    (C - A) / (c - a) = (b - a) / (c - a) * ((B - A) / (b - a)) + (c - b) / (c - a) * ((C - B) / (c - b)) := by
  field_simp; ring

lemma one_sub_ratio (a b c : ℝ) (h3 : c - a ≠ 0) : (c - b) / (c - a) = 1 - (b - a) / (c - a) := by
  field_simp; ring

/-- The slope estimate: `2 (b(s) - b(t)) ≤ λ L(s)`. -/
lemma bw_sub_le {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1 / 2) :
    2 * (bw s - bw t) ≤ (t - s) / (1 / 2 - s) * ((log (1 - s) - log s) / log 2) := by
  have hs2 : s < 1 / 2 := lt_of_lt_of_le hst ht
  have hmem : ∀ x, 0 ≤ x → x ≤ 1 → x ∈ Set.Icc (0 : ℝ) 1 := fun x a b => ⟨a, b⟩
  set g := fun t => 1 - H2 t
  have hd := hasDerivAt_g hs.ne' (by linarith)
  have hgs : -((log (1 - s) - log s) / log 2) ≤ slope g s t :=
    convexOn_g.le_slope_of_hasDerivAt (hmem s hs.le (by linarith)) (hmem t (by linarith) (by linarith)) hst hd
  have hd2 : HasDerivAt g 0 (1 / 2) := by
    have := hasDerivAt_g (s := 1 / 2) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  by_cases ht' : t < 1 / 2
  · have hgt : slope g t (1 / 2) ≤ 0 :=
      convexOn_g.slope_le_of_hasDerivAt (hmem t (by linarith) (by linarith)) (hmem _ (by norm_num) (by norm_num))
        ht' hd2
    rw [bw_eq_slope hs2, bw_eq_slope ht']
    -- the three-slope identity
    have hid : slope g s (1 / 2) = (t - s) / (1 / 2 - s) * slope g s t +
        (1 / 2 - t) / (1 / 2 - s) * slope g t (1 / 2) := by
      simp only [slope_def_field]
      exact three_slope _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
    have hlam : 0 ≤ (t - s) / (1 / 2 - s) := div_nonneg (by linarith) (by linarith)
    have hmu : (1 / 2 - t) / (1 / 2 - s) = 1 - (t - s) / (1 / 2 - s) :=
      one_sub_ratio _ _ _ (by linarith)
    rw [hmu] at hid
    have := mul_le_mul_of_nonneg_left (show slope g t (1 / 2) - slope g s t ≤
      0 + (log (1 - s) - log s) / log 2 by linarith) hlam
    nlinarith
  · have ht2 : t = 1 / 2 := le_antisymm ht (not_lt.mp ht')
    subst ht2
    have hbt : bw (1 / 2) = 0 := by unfold bw; simp
    rw [hbt, sub_zero, bw_eq_slope hs2, div_self (by linarith), one_mul]
    have : -((log (1 - s) - log s) / log 2) ≤ slope g s (1 / 2) := by
      convert hgs using 2
    linarith

/-- **½-Hölder continuity of `b`.** -/
theorem bw_holder {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    bw s - bw t ≤ 16 * √(t - s) := by
  rcases hst.eq_or_lt with rfl | hst'
  · simp
  set h := t - s with hh
  have hh0 : 0 < h := by linarith
  have hh1 : h ≤ 1 / 2 := by linarith
  have hsq : h ≤ √h := by
    have := sqrt_le_sqrt hh1
    calc h = √h * √h := (mul_self_sqrt hh0.le).symm
      _ ≤ √h * 1 := mul_le_mul_of_nonneg_left (this.trans (by
          rw [sqrt_le_one]; norm_num)) (sqrt_nonneg _)
      _ = √h := mul_one _
  have hl2 := log_two_gt_d9
  have hsqh : 0 ≤ √h := sqrt_nonneg _
  by_cases hcase : s < h
  · -- small `s`: compare with `b(0) = 1`
    have hb1 := bw_le_one hs
    by_cases ht4 : t < 1 / 4
    · have ht0 : 0 < t := by linarith
      have hbt : bw t = (1 - H2 t) / (1 - 2 * t) := by unfold bw; rw [if_pos (by linarith)]
      have h1 : 1 - bw t ≤ 2 * H2 t := by
        rw [hbt]
        have hpos : 0 < 1 - 2 * t := by linarith
        have : 1 - 2 * H2 t ≤ (1 - H2 t) / (1 - 2 * t) := by
          rw [le_div_iff₀ hpos]; nlinarith [H2_nonneg ht0.le (by linarith : t ≤ 1)]
        linarith
      have h2 := H2_le_sqrt ht0.le (by linarith : t ≤ 1)
      have h3 : √t ≤ √(2 * h) := sqrt_le_sqrt (by linarith)
      have h4 : √(2 * h) = √2 * √h := by rw [sqrt_mul (by norm_num)]
      have h5 : √2 ≤ 3 / 2 := by
        rw [sqrt_le_left (by norm_num)]; norm_num
      nlinarith [sqrt_nonneg t, sqrt_nonneg 2]
    · push Not at ht4
      have hh8 : 1 / 8 ≤ h := by linarith
      have : √(1 / 8) ≤ √h := sqrt_le_sqrt hh8
      have h8 : (1 : ℝ) / 3 ≤ √(1 / 8) := by
        rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith [bw_nonneg (show 0 ≤ t by linarith)]
  · push Not at hcase
    have hs0 : 0 < s := lt_of_lt_of_le hh0 hcase
    have key := bw_sub_le hs0 hst' ht
    rw [← hh] at key
    by_cases hs4 : 1 / 4 ≤ s
    · -- near the tie: `L(s) ≤ 4 (1 - 2s) / log 2`
      have hL : log (1 - s) - log s ≤ 4 * (1 - 2 * s) := by
        rw [← log_div (by linarith) hs0.ne']
        have := log_le_sub_one_of_pos (show 0 < (1 - s) / s by apply div_pos <;> linarith)
        have e : (1 - s) / s - 1 = (1 - 2 * s) / s := by field_simp; ring
        rw [e] at this
        have : (1 - 2 * s) / s ≤ 4 * (1 - 2 * s) := by
          rw [div_le_iff₀ hs0]; nlinarith
        linarith
      have hlam : 0 ≤ h / (1 / 2 - s) := div_nonneg hh0.le (by linarith)
      have e2 : h / (1 / 2 - s) * (4 * (1 - 2 * s) / log 2) = 8 * h / log 2 := by
        have : (1 : ℝ) / 2 - s ≠ 0 := by linarith
        have h4 : (1 : ℝ) - s * 2 ≠ 0 := by intro h; apply this; linarith
        have h5 : (1 : ℝ) - 2 * s ≠ 0 := by intro h; apply this; linarith
        field_simp; ring
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL log_two_pos'.le) hlam
      rw [e2] at this
      have h9 : 8 * h / log 2 ≤ 12 * h := by rw [div_le_iff₀ log_two_pos']; nlinarith
      linarith
    · push Not at hs4
      -- `L(s) ≤ log(1/h)/log 2`, `λ ≤ 4h`
      have hL : log (1 - s) - log s ≤ log (1 / h) := by
        have a : log (1 - s) ≤ 0 := log_nonpos (by linarith) (by linarith)
        have b : log (1 / h) ≥ -log s := by
          rw [one_div, log_inv]; exact neg_le_neg (log_le_log hh0 hcase)
        linarith
      have hlam : h / (1 / 2 - s) ≤ 4 * h := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hlh : 0 ≤ log (1 / h) := log_nonneg (by rw [le_div_iff₀ hh0]; linarith)
      have hLnn : 0 ≤ (log (1 - s) - log s) / log 2 := by
        apply div_nonneg _ log_two_pos'.le
        rw [← log_div (by linarith) hs0.ne']
        exact log_nonneg (by rw [le_div_iff₀ hs0]; linarith)
      have h1 : h / (1 / 2 - s) * ((log (1 - s) - log s) / log 2) ≤ 4 * h * (log (1 / h) / log 2) :=
        mul_le_mul hlam (div_le_div_of_nonneg_right hL log_two_pos'.le) hLnn (by positivity)
      have h2 := mul_log_inv_le hh0
      have h3 : 4 * h * (log (1 / h) / log 2) ≤ 8 * √h / log 2 := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right log_two_pos']; linarith
      have h4 : 8 * √h / log 2 ≤ 12 * √h := by rw [div_le_iff₀ log_two_pos']; nlinarith
      linarith

/-- The minority probability. -/
noncomputable def tmin (p : ℝ) : ℝ := min p (1 - p)

/-- The outward weight of a realized bit under prediction `p`. -/
noncomputable def wt (p : ℝ) (bit : Bool) : ℝ := if bit = decide (1 / 2 ≤ p) then bw (tmin p) else 0

lemma wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (bit : Bool) : 0 ≤ wt p bit := by
  unfold wt; split_ifs
  · exact bw_nonneg (le_min h0 (by linarith))
  · exact le_rfl

lemma wt_le_one {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (bit : Bool) : wt p bit ≤ 1 := by
  unfold wt; split_ifs
  · exact bw_le_one (le_min h0 (by linarith))
  · norm_num

/-- **The expected net weight.** -/
theorem wt_net {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    p * (wt p true - wt p false) + (1 - p) * (wt p false - wt p true) = 1 - H2 p := by
  unfold wt tmin
  by_cases hp : 1 / 2 ≤ p
  · simp only [hp, decide_true, if_true, Bool.false_eq_true, if_false, sub_zero, zero_sub]
    rw [min_eq_right (by linarith)]
    unfold bw
    by_cases hq : 1 - p < 1 / 2
    · rw [if_pos hq, H2_one_sub]
      have : 1 - 2 * (1 - p) ≠ 0 := by linarith
      have : -1 + p * 2 ≠ 0 := by intro h; apply this; linarith
      have : p * 2 - 1 ≠ 0 := by intro h; apply this; linarith
      field_simp; ring
    · rw [if_neg hq]
      have hp2 : p = 1 / 2 := by linarith
      rw [hp2, H2_half]; ring
  · push Not at hp
    have hd : decide (1 / 2 ≤ p) = false := by simp; linarith
    simp only [hd, Bool.true_eq_false, if_false, if_true, zero_sub, sub_zero]
    rw [min_eq_left (by linarith)]
    unfold bw; rw [if_pos hp]
    have : 1 - 2 * p ≠ 0 := by linarith
    have : 1 - p * 2 ≠ 0 := by intro h; apply this; linarith
    field_simp; ring

lemma tmin_le_half (p : ℝ) : tmin p ≤ 1 / 2 := by
  unfold tmin
  rcases le_total p (1 - p) with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

lemma abs_tmin_sub (p q : ℝ) : |tmin p - tmin q| ≤ |p - q| := by
  unfold tmin
  have := abs_min_sub_min_le_max p (1 - p) q (1 - q)
  refine this.trans ?_
  rw [max_le_iff]; constructor
  · exact le_rfl
  · rw [show 1 - p - (1 - q) = -(p - q) by ring, abs_neg]

/-- `|b(s) - b(t)| ≤ 16 √|s - t|` on `[0, 1/2]`. -/
lemma abs_bw_sub {s t : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1 / 2) (ht : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    |bw s - bw t| ≤ 16 * √|s - t| := by
  rcases le_total s t with h | h
  · rw [abs_of_nonneg (by linarith [bw_anti hs h]), abs_of_nonpos (by linarith)]
    rw [show -(s - t) = t - s by ring]
    exact bw_holder hs h ht1
  · rw [abs_of_nonpos (by linarith [bw_anti ht h]), abs_of_nonneg (by linarith)]
    rw [show -(bw s - bw t) = bw t - bw s by ring]
    exact bw_holder ht h hs1

/-- **½-Hölder continuity of the weights in the prediction.** -/
theorem wt_holder {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (bit : Bool) :
    |wt p bit - wt q bit| ≤ 16 * √|p - q| := by
  have htp : 0 ≤ tmin p := le_min hp0 (by linarith)
  have htq : 0 ≤ tmin q := le_min hq0 (by linarith)
  have hsq := sqrt_le_sqrt (abs_tmin_sub p q)
  by_cases hm : decide (1 / 2 ≤ p) = decide (1 / 2 ≤ q)
  · unfold wt; rw [hm]
    split_ifs
    · exact (abs_bw_sub htp (tmin_le_half p) htq (tmin_le_half q)).trans
        (mul_le_mul_of_nonneg_left hsq (by norm_num))
    · simp
  · -- the majority bit changes between `p` and `q`: both are close to the tie
    have hb : bw (1 / 2) = 0 := by unfold bw; simp
    have key : ∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 1 / 2 ≤ x → y < 1 / 2 →
        bw (tmin x) ≤ 16 * √|x - y| ∧ bw (tmin y) ≤ 16 * √|x - y| := by
      intro x y hx0 hx1 hy0 hy1 hx hy
      have hx' : tmin x = 1 - x := by unfold tmin; rw [min_eq_right (by linarith)]
      have hy' : tmin y = y := by unfold tmin; rw [min_eq_left (by linarith)]
      constructor
      · have := bw_holder (show 0 ≤ tmin x by rw [hx']; linarith) (show tmin x ≤ 1 / 2 by rw [hx']; linarith)
          (le_refl (1 / 2 : ℝ))
        rw [hb, sub_zero] at this
        refine this.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by norm_num))
        rw [hx', abs_of_nonneg (by linarith)]; linarith
      · have := bw_holder (show 0 ≤ tmin y by rw [hy']; linarith) (show tmin y ≤ 1 / 2 by rw [hy']; linarith)
          (le_refl (1 / 2 : ℝ))
        rw [hb, sub_zero] at this
        refine this.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by norm_num))
        rw [hy', abs_of_nonneg (by linarith)]; linarith
    have hw0p := wt_nonneg hp0 hp1 bit
    have hw0q := wt_nonneg hq0 hq1 bit
    have hwp : wt p bit ≤ bw (tmin p) := by
      unfold wt; split_ifs
      · exact le_rfl
      · exact bw_nonneg htp
    have hwq : wt q bit ≤ bw (tmin q) := by
      unfold wt; split_ifs
      · exact le_rfl
      · exact bw_nonneg htq
    by_cases hp : 1 / 2 ≤ p
    · have hq : q < 1 / 2 := by
        by_contra h; push Not at h
        exact hm (by rw [decide_eq_decide]; exact ⟨fun _ => h, fun _ => hp⟩)
      obtain ⟨k1, k2⟩ := key p q hp0 hp1 hq0 hq1 hp hq
      rw [abs_le]; constructor <;> linarith
    · push Not at hp
      have hq : 1 / 2 ≤ q := by
        by_contra h; push Not at h
        exact hm (by rw [decide_eq_decide]; exact ⟨fun h' => absurd h' (not_le.mpr hp),
          fun h' => absurd h' (not_le.mpr h)⟩)
      obtain ⟨k1, k2⟩ := key q p hq0 hq1 hp0 hp1 hq hp
      rw [abs_sub_comm] at k1 k2
      rw [abs_le]; constructor <;> linarith

end X1362
