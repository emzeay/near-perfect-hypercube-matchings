import X1362.Separator4
import Mathlib.Analysis.MeanInequalities

/-!
# Lemma 8, part 5: the late-time bound

`packet-transport.md` l. 51–68. For `t ≥ τ` the removed `S`–`T` edges are
controlled with Bonami–Beckner (a published theorem, stated here as the
named hypothesis `BonamiBeckner`), Hölder, and Cauchy–Schwarz.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- The normalized `L^p` norm on the uniform cube. -/
noncomputable def lpn (p : ℝ) (h : Cube d → ℝ) : ℝ := (expect fun x => |h x| ^ p) ^ (1 / p)

/-- **Bonami–Beckner hypercontractivity** (published; Bonami, *Ann. Inst.
Fourier* 20 (1970), Ch. III, Thm. 3; Beckner, *Ann. of Math.* 102 (1975)). For
`1 < p ≤ q` and `0 ≤ ρ` with `(q-1)ρ² ≤ p-1`, the noise operator is a
contraction from `L^p` to `L^q` of the uniform cube. Here `noise ρ` is the
standard noise operator `T_ρ` (see `noise_eq_kernel`). -/
def BonamiBeckner : Prop :=
  ∀ (d : ℕ) (p q ρ : ℝ), 1 < p → p ≤ q → 0 ≤ ρ → (q - 1) * ρ ^ 2 ≤ p - 1 →
    ∀ f : Cube d → ℝ, lpn q (noise ρ f) ≤ lpn p f

/-! ## Spectral identities -/

lemma eq_of_fhat_eq {f g : Cube d → ℝ} (h : ∀ I, fhat f I = fhat g I) : f = g := by
  funext x; rw [fourier_inversion f x, fourier_inversion g x]; simp_rw [h]

lemma noise_noise (a b : ℝ) (f : Cube d → ℝ) : noise a (noise b f) = noise (a * b) f := by
  apply eq_of_fhat_eq; intro I
  rw [fhat_noise, fhat_noise, fhat_noise, mul_pow]; ring

lemma cderiv_noise_comm (i : Fin d) (a : ℝ) (h : Cube d → ℝ) :
    cderiv i (noise a h) = noise a (cderiv i h) := by
  apply eq_of_fhat_eq; intro I
  rw [fhat_cderiv, fhat_noise, fhat_noise, fhat_cderiv]
  split_ifs <;> simp

lemma sum_expect_sq_cderiv_noise (c : ℝ) (f : Cube d → ℝ) :
    ∑ i : Fin d, expect (fun x => cderiv i (noise c f) x * cderiv i (noise c f) x) =
      ∑ I : Finset (Fin d), (I.card : ℝ) * (c ^ I.card) ^ 2 * fhat f I ^ 2 := by
  classical
  simp_rw [parseval, fhat_cderiv, fhat_noise]
  rw [sum_comm]
  apply sum_congr rfl; intro I _
  simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_ite_mem, univ_inter, sum_congr rfl (fun i hi => if_pos hi), sum_const, nsmul_eq_mul]
  ring

lemma expect_ind (S : Finset (Cube d)) : expect (ind S) = S.card / 2 ^ d := by
  classical
  unfold expect ind; rw [sum_boole]; simp

lemma sum_fhat_sq_ind (S : Finset (Cube d)) :
    ∑ I : Finset (Fin d), fhat (ind S) I ^ 2 = S.card / 2 ^ d := by
  rw [← expect_ind]
  have : expect (fun x => ind S x * ind S x) = expect (ind S) := by
    congr 1; funext x; unfold ind; split_ifs <;> simp
  rw [← this, parseval]; simp_rw [sq]

/-- `j e^{-t j} ≤ (2/t) e^{-t/2}` for `j ≥ 1`, `t > 0`. -/
lemma mul_exp_le {j t : ℝ} (hj : 1 ≤ j) (ht : 0 < t) :
    j * exp (-(t * j)) ≤ 2 / t * exp (-t / 2) := by
  have h1 : t * j / 2 ≤ exp (t * j / 2) := by
    have := Real.add_one_le_exp (t * j / 2); linarith
  have h2 : exp (-(t * j)) = exp (-(t * j / 2)) * exp (-(t * j / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : exp (-(t * j / 2)) ≤ exp (-t / 2) := exp_le_exp.mpr (by nlinarith)
  have h4 : j * exp (-(t * j / 2)) ≤ 2 / t := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) ht]
    nlinarith
  rw [h2, ← mul_assoc]
  calc j * exp (-(t * j / 2)) * exp (-(t * j / 2)) ≤ 2 / t * exp (-(t * j / 2)) :=
        mul_le_mul_of_nonneg_right h4 (exp_pos _).le
    _ ≤ 2 / t * exp (-t / 2) := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The energy of the half-time derivatives: for `2s ≥ t ≥ τ > 0`,
`Σ_i ‖D_i T_s 1_S‖₂² ≤ (2/τ) e^{-t/2} |S|/2^d`. -/
lemma sum_expect_sq_le (S : Finset (Cube d)) {s t τ : ℝ} (hτ : 0 < τ) (htτ : τ ≤ t)
    (hst : t ≤ 2 * s) :
    ∑ i : Fin d, expect (fun x => cderiv i (noise (exp (-s)) (ind S)) x *
      cderiv i (noise (exp (-s)) (ind S)) x) ≤ 2 / τ * exp (-t / 2) * (S.card / 2 ^ d) := by
  rw [sum_expect_sq_cderiv_noise, ← sum_fhat_sq_ind, mul_sum]
  apply sum_le_sum; intro I _
  have ht : 0 < t := lt_of_lt_of_le hτ htτ
  rcases Nat.eq_zero_or_pos I.card with h0 | hpos
  · rw [h0]; simp; positivity
  have hj : (1 : ℝ) ≤ I.card := by exact_mod_cast hpos
  have he : (exp (-s) ^ I.card) ^ 2 ≤ exp (-(t * I.card)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply exp_le_exp.mpr; push_cast; nlinarith
  have hm := mul_exp_le hj ht
  have hc : 2 / t * exp (-t / 2) ≤ 2 / τ * exp (-t / 2) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hτ htτ) (exp_pos _).le
  have hf := sq_nonneg (fhat (ind S) I)
  calc (I.card : ℝ) * (exp (-s) ^ I.card) ^ 2 * fhat (ind S) I ^ 2
      ≤ (I.card : ℝ) * exp (-(t * I.card)) * fhat (ind S) I ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hf
        exact mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ 2 / τ * exp (-t / 2) * fhat (ind S) I ^ 2 :=
        mul_le_mul_of_nonneg_right (hm.trans hc) hf

/-! ## Hölder on a subset -/

lemma holder_subset (B : Finset (Cube d)) (h : Cube d → ℝ) {p : ℝ} (hp : 1 < p) :
    ∑ x ∈ B, |h x| ≤ (B.card : ℝ) ^ (1 - 1 / p) * (∑ x, |h x| ^ p) ^ (1 / p) := by
  have hc : (conjExponent p).HolderConjugate p := (HolderConjugate.conjExponent hp).symm
  have h1 := inner_le_Lp_mul_Lq_of_nonneg B hc (f := fun _ => (1 : ℝ)) (g := fun x => |h x|)
    (fun _ _ => zero_le_one) (fun x _ => abs_nonneg _)
  simp only [one_mul, one_rpow, sum_const, nsmul_eq_mul, mul_one] at h1
  have hq : 1 / conjExponent p = 1 - 1 / p := by
    have := hc.one_div_add_one_div; linarith
  rw [hq] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply rpow_le_rpow (sum_nonneg fun _ _ => by positivity)
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
  · have : 0 < p := by linarith
    positivity

lemma lpn_eq (p : ℝ) (hp : 0 < p) (h : Cube d → ℝ) :
    lpn p h = (∑ x, |h x| ^ p) ^ (1 / p) / ((2 : ℝ) ^ d) ^ (1 / p) := by
  unfold lpn expect
  rw [div_rpow (sum_nonneg fun _ _ => by positivity) (by positivity)]

lemma lpn_two (h : Cube d → ℝ) : lpn 2 h = √(expect fun x => h x * h x) := by
  unfold lpn
  rw [Real.sqrt_eq_rpow]
  congr 2
  funext x
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast, sq_abs, sq]

/-- **The late-time bound** (l. 51–68): for `t ≥ τ`, with the removed
`S`–`T` edges at most `β 2^d` per direction and at most `k |S|` in total,
`|stSum| ≤ |S| √(2 k β^γ / τ) e^{-t/4}`, where `γ = 1 - 2/p`, `p = 1 + e^τ`. -/
theorem stSum_le_late (hBB : BonamiBeckner) (S T : Finset (Cube d)) (k : ℕ) {β : ℝ}
    (hβ : 0 ≤ β)
    (hdir : ∀ i : Fin d, ((S.filter fun x => flip i x ∈ T).card : ℝ) ≤ β * 2 ^ d)
    (htot : ∑ i : Fin d, ((S.filter fun x => flip i x ∈ T).card : ℝ) ≤ k * S.card)
    {τ t : ℝ} (hτ : 0 < τ) (htτ : τ ≤ t) :
    |stSum S T t| ≤ S.card * √(2 * k * β ^ (1 - 2 / (1 + exp τ)) / τ) * exp (-t / 4) := by
  classical
  set p : ℝ := 1 + exp τ with hp_def
  have hp1 : 2 < p := by have := one_lt_exp_iff.mpr hτ; linarith
  have hp0 : 0 < p := by linarith
  set γ : ℝ := 1 - 2 / p with hγ
  have hγ0 : 0 ≤ γ := by
    rw [hγ, sub_nonneg, div_le_one hp0]; linarith
  set W : ℝ := (2 : ℝ) ^ d with hW
  have hW0 : 0 < W := by positivity
  set s := t - τ / 2
  set σ := exp (-(τ / 2))
  set φ : Fin d → Cube d → ℝ := fun i => cderiv i (noise (exp (-s)) (ind S))
  set B : Fin d → Finset (Cube d) := fun i => S.filter fun x => flip i x ∈ T
  -- the derivative of the full-time noise is the short-time noise of `φ`
  have hφ : ∀ i, cderiv i (noise (exp (-t)) (ind S)) = noise σ (φ i) := by
    intro i
    simp only [φ, σ]
    rw [← cderiv_noise_comm, noise_noise, ← Real.exp_add,
      show -(τ / 2) + -s = -t by simp only [s]; ring]
  -- step 1: the sum over removed edges
  have h1 : |stSum S T t| ≤ ∑ i, ∑ x ∈ B i, |noise σ (φ i) x| := by
    unfold stSum
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [show B i = univ.filter (fun x => x ∈ S ∧ flip i x ∈ T) by ext; simp [B], sum_filter]
    apply le_of_eq
    apply sum_congr rfl; intro x _
    rw [hφ i]
    split_ifs <;> simp
  -- step 2: Hölder and Bonami–Beckner, per direction
  have h2 : ∀ i, ∑ x ∈ B i, |noise σ (φ i) x| ≤
      ((B i).card : ℝ) ^ (1 - 1 / p) * W ^ (1 / p) * √(expect fun x => φ i x * φ i x) := by
    intro i
    refine (holder_subset (B i) (noise σ (φ i)) (p := p) (by linarith)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hbb := hBB d 2 p σ (by norm_num) hp1.le (exp_pos _).le (by
      simp only [σ, hp_def]
      rw [← Real.exp_nat_mul]
      have : exp (((2 : ℕ) : ℝ) * -(τ / 2)) = exp (-τ) := by congr 1; push_cast; ring
      rw [this, add_sub_cancel_left, ← Real.exp_add]; norm_num) (φ i)
    rw [lpn_eq p hp0, lpn_two, div_le_iff₀ (by positivity)] at hbb
    rw [mul_comm]; exact hbb
  -- step 3: Cauchy–Schwarz over directions
  have hb : ∀ i, (((B i).card : ℝ) ^ (1 - 1 / p)) ^ 2 ≤ (B i).card * (β * W) ^ γ := by
    intro i
    have hc0 : (0 : ℝ) ≤ (B i).card := Nat.cast_nonneg _
    rw [← rpow_natCast, ← rpow_mul hc0]
    have : (1 - 1 / p) * ((2 : ℕ) : ℝ) = 1 + γ := by rw [hγ]; push_cast; ring
    rw [this, rpow_add' hc0 (by linarith), rpow_one]
    apply mul_le_mul_of_nonneg_left _ hc0
    exact rpow_le_rpow hc0 (hdir i) hγ0
  have hE0 : ∀ i, 0 ≤ expect fun x => φ i x * φ i x := fun i => by
    unfold expect; exact div_nonneg (sum_nonneg fun x _ => mul_self_nonneg _) hW0.le
  have h3 : ∑ i, ((B i).card : ℝ) ^ (1 - 1 / p) * √(expect fun x => φ i x * φ i x) ≤
      √(k * S.card * (β * W) ^ γ) * √(∑ i, expect fun x => φ i x * φ i x) := by
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => ((B i).card : ℝ) ^ (1 - 1 / p))
      (fun i => √(expect fun x => φ i x * φ i x))
    have ha : ∑ i, (((B i).card : ℝ) ^ (1 - 1 / p)) ^ 2 ≤ k * S.card * (β * W) ^ γ := by
      calc ∑ i, (((B i).card : ℝ) ^ (1 - 1 / p)) ^ 2 ≤ ∑ i, (B i).card * (β * W) ^ γ :=
            sum_le_sum fun i _ => hb i
        _ = (∑ i, ((B i).card : ℝ)) * (β * W) ^ γ := by rw [sum_mul]
        _ ≤ k * S.card * (β * W) ^ γ :=
            mul_le_mul_of_nonneg_right htot (by positivity)
    have hc : ∑ i, √(expect fun x => φ i x * φ i x) ^ 2 = ∑ i, expect fun x => φ i x * φ i x :=
      sum_congr rfl fun i _ => Real.sq_sqrt (hE0 i)
    rw [hc] at hcs
    rw [← Real.sqrt_mul (by positivity)]
    calc _ ≤ |∑ i, ((B i).card : ℝ) ^ (1 - 1 / p) * √(expect fun x => φ i x * φ i x)| :=
          le_abs_self _
      _ = √((∑ i, ((B i).card : ℝ) ^ (1 - 1 / p) * √(expect fun x => φ i x * φ i x)) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
      _ ≤ _ := Real.sqrt_le_sqrt (hcs.trans (mul_le_mul_of_nonneg_right ha
          (sum_nonneg fun i _ => hE0 i)))
  have h4 : ∑ i, expect (fun x => φ i x * φ i x) ≤ 2 / τ * exp (-t / 2) * (S.card / W) :=
    sum_expect_sq_le S hτ htτ (by simp only [s]; linarith)
  -- assemble
  have hmain : |stSum S T t| ≤ W ^ (1 / p) * (√(k * S.card * (β * W) ^ γ) *
      √(2 / τ * exp (-t / 2) * (S.card / W))) := by
    refine h1.trans ((sum_le_sum fun i _ => h2 i).trans ?_)
    have : ∑ i, ((B i).card : ℝ) ^ (1 - 1 / p) * W ^ (1 / p) *
        √(expect fun x => φ i x * φ i x) =
        W ^ (1 / p) * ∑ i, ((B i).card : ℝ) ^ (1 - 1 / p) * √(expect fun x => φ i x * φ i x) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine h3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h4) (Real.sqrt_nonneg _))
  refine hmain.trans (le_of_eq ?_)
  -- the powers of `W` cancel
  have hcancel : W ^ (2 / p) * W ^ γ / W = 1 := by
    rw [← rpow_add hW0, div_eq_one_iff_eq hW0.ne']
    conv_rhs => rw [← rpow_one W]
    congr 1; rw [hγ]; ring
  have hL : 0 ≤ W ^ (1 / p) * (√(k * S.card * (β * W) ^ γ) *
      √(2 / τ * exp (-t / 2) * (S.card / W))) := by positivity
  have hR : 0 ≤ (S.card : ℝ) * √(2 * k * β ^ (1 - 2 / (1 + exp τ)) / τ) * exp (-t / 4) := by
    positivity
  rw [← pow_left_inj₀ hL hR two_ne_zero]
  have hA : 0 ≤ (k : ℝ) * S.card * (β * W) ^ γ := by positivity
  have hB : 0 ≤ 2 / τ * exp (-t / 2) * (S.card / W) := by positivity
  have hC : 0 ≤ 2 * (k : ℝ) * β ^ (1 - 2 / (1 + exp τ)) / τ := by positivity
  rw [mul_pow, mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB, mul_pow, mul_pow, Real.sq_sqrt hC,
    ← rpow_natCast (W ^ (1 / p)), ← rpow_mul hW0.le, ← Real.exp_nat_mul, mul_rpow hβ hW0.le]
  have he : ((2 : ℕ) : ℝ) * (-t / 4) = -t / 2 := by push_cast; ring
  rw [he, show 1 / p * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring]
  rw [← hγ]
  have : W ^ (2 / p) * (k * S.card * (β ^ γ * W ^ γ) * (2 / τ * exp (-t / 2) * (S.card / W))) =
      (W ^ (2 / p) * W ^ γ / W) * ((S.card : ℝ) ^ 2 * (2 * k * β ^ γ / τ) * exp (-t / 2)) := by
    field_simp
  rw [this, hcancel, one_mul]

end X1362
