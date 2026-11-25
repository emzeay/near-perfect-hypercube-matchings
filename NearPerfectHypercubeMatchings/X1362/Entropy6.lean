import X1362.Entropy5
import X1362.CubeTools

/-!
# Transferring weights through old pairs

`X1362-proof.md` l. 2037–2063. If a law `lw` is the translate of `λ` by
flipping coordinate `s`, its predictor at `flip s t` equals that of `λ` at
`t` in every direction `i ≠ s` (`pred_translate`): the prefix classes
correspond under the flip. Hence for old pairs of direction `s` the weights
transfer exactly from one endpoint (under its own law) to the other (under
the translated law), except in direction `s`, where the weights differ by at
most one. Replacing both own predictors by a common predictor `ν` that
dominates both laws costs the predictor-comparison error at each endpoint
(**`pair_transfer`**).

*Deviation.* The manuscript conditions the endpoint law of all transverse
pairs on the pair direction (paying `log₂ d` in relative entropy). Here each
conditional endpoint law is itself a component of the common mixture, which
costs `log` of the (slightly larger) number of components instead.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

lemma pre_flip_iff (i : ℕ) (s : Fin d) (t y : Cube d) : Pre i (flip s t) y ↔ Pre i t (flip s y) := by
  constructor
  · intro h j hj
    have := h j hj
    by_cases hjs : j = s
    · subst hjs; rw [flip_apply_self] at this; rw [flip_apply_self, ← this]; simp
    · rw [flip_apply_ne hjs] at this ⊢; exact this
  · intro h j hj
    have := h j hj
    by_cases hjs : j = s
    · subst hjs; rw [flip_apply_self] at this ⊢; rw [this]; simp
    · rw [flip_apply_ne hjs] at this ⊢; exact this

open Classical in
lemma preCls_flip (i : ℕ) (s : Fin d) (t : Cube d) : preCls i (flip s t) = (preCls i t).image (flip s) := by
  ext y
  simp only [preCls, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · intro h; exact ⟨flip s y, (pre_flip_iff i s t y).mp h, flip_flip s y⟩
  · rintro ⟨z, hz, rfl⟩; rw [pre_flip_iff, flip_flip]; exact hz

/-- The translate of a law by a flip. -/
def transl (lw : Cube d → ℝ) (s : Fin d) (t : Cube d) : ℝ := lw (flip s t)

lemma pmass_transl (lw : Cube d → ℝ) (s : Fin d) (i : ℕ) (t : Cube d) :
    pmass (transl lw s) i (flip s t) = pmass lw i t := by
  unfold pmass transl
  rw [preCls_flip, sum_image (fun a _ b _ h => flip_injective s h)]
  simp [flip_flip]

open Classical in
/-- **Predictors of a translate.** -/
theorem pred_transl (lw : Cube d → ℝ) {s i : Fin d} (hsi : i ≠ s) (t : Cube d) :
    pred (transl lw s) i (flip s t) = pred lw i t := by
  unfold pred
  rw [pmass_transl]
  congr 1
  unfold transl
  rw [preCls_flip, filter_image, sum_image (fun a _ b _ h => flip_injective s h)]
  · apply sum_congr
    · ext y; simp only [mem_filter, Function.comp, flip_apply_ne hsi]
    · intro y _; rw [flip_flip]

lemma transl_isLaw {lw : Cube d → ℝ} (h : IsLaw lw) (s : Fin d) : IsLaw (transl lw s) := by
  refine ⟨fun t => h.nonneg _, ?_⟩
  unfold transl
  rw [← h.sum_one]
  exact Fintype.sum_equiv ⟨flip s, flip s, flip_flip s, flip_flip s⟩ _ _ (fun _ => rfl)

/-- The outward weight of a tag in direction `i` under the predictor of `ν`. -/
noncomputable def outW (ν : Cube d → ℝ) (t : Cube d) (i : Fin d) : ℝ := wt (pred ν i t) (t i)

/-- The inward weight. -/
noncomputable def inW (ν : Cube d → ℝ) (t : Cube d) (i : Fin d) : ℝ := wt (pred ν i t) (!t i)

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
lemma setLaw_image (tag : α → Cube d) (Z : Finset α) (φ : α → α) (hφ : Set.InjOn φ Z) (s : Fin d)
    (htag : ∀ y ∈ Z, tag (φ y) = flip s (tag y)) :
    setLaw tag (Z.image φ) = transl (setLaw tag Z) s := by
  funext t
  unfold setLaw transl
  rw [card_image_of_injOn hφ]
  congr 2
  rw [filter_image, card_image_of_injOn (hφ.mono (filter_subset _ _))]
  congr 1; ext y
  simp only [mem_filter, Function.comp]
  constructor
  · rintro ⟨hy, h⟩; refine ⟨hy, ?_⟩; rw [htag y hy] at h; rw [← h, flip_flip]
  · rintro ⟨hy, h⟩; refine ⟨hy, ?_⟩; rw [htag y hy, h, flip_flip]

/-- Sums over `Z` against its law. -/
lemma sum_setLaw (tag : α → Cube d) {Z : Finset α} (hZ : Z.Nonempty) (F : Cube d → ℝ) :
    ∑ z ∈ Z, F (tag z) = Z.card * ∑ t, setLaw tag Z t * F t := by
  rw [sum_over_tags, mul_sum]
  apply sum_congr rfl; intro t _
  have hn : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  unfold setLaw; field_simp

open Classical in
/-- The predictor error of a set against a dominating common law. -/
lemma set_pred_err (tag : α → Cube d) {Z : Finset α} (hZ : Z.Nonempty) {ν : Cube d → ℝ} (hν : IsLaw ν)
    {m : ℝ} (hm : 1 ≤ m) (hle : ∀ t, setLaw tag Z t ≤ m * ν t) (b : Cube d → Fin d → Bool) :
    ∑ z ∈ Z, ∑ i : Fin d, |wt (pred ν i (tag z)) (b (tag z) i) - wt (pred (setLaw tag Z) i (tag z)) (b (tag z) i)| ≤
      16 * √2 * Z.card * (√d * √(√d * √(log m))) := by
  have hμ := setLaw_isLaw tag hZ
  rw [sum_setLaw tag hZ (fun t => ∑ i : Fin d, |wt (pred ν i t) (b t i) - wt (pred (setLaw tag Z) i t) (b t i)|)]
  have hpc := pred_compare hμ hν hm hle
  have h1 : ∑ t, setLaw tag Z t * ∑ i : Fin d, |wt (pred ν i t) (b t i) - wt (pred (setLaw tag Z) i t) (b t i)| ≤
      16 * ∑ t, setLaw tag Z t * ∑ i : Fin d, √|pred (setLaw tag Z) i t - pred ν i t| := by
    rw [mul_sum]
    apply sum_le_sum; intro t _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hμ.nonneg t)
    rw [mul_sum]
    apply sum_le_sum; intro i _
    have := wt_holder (pred_nonneg hν.nonneg i t) (pred_le_one hν.nonneg i t)
      (pred_nonneg hμ.nonneg i t) (pred_le_one hμ.nonneg i t) (b t i)
    rw [abs_sub_comm (pred ν i t)] at this; exact this
  have hn : (0 : ℝ) ≤ Z.card := by positivity
  calc (Z.card : ℝ) * ∑ t, setLaw tag Z t * _ ≤ Z.card * (16 * (√2 * (√d * √(√d * √(log m))))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hpc (by norm_num))) hn
    _ = _ := by ring

open Classical in
/-- **Transfer of weights through old pairs of direction `s`.** -/
theorem pair_transfer (tag : α → Cube d) {Z : Finset α} (hZ : Z.Nonempty) (φ : α → α) (hφ : Set.InjOn φ Z)
    (s : Fin d) (htag : ∀ y ∈ Z, tag (φ y) = flip s (tag y))
    {ν : Cube d → ℝ} (hν : IsLaw ν) {m : ℝ} (hm : 1 ≤ m)
    (hle1 : ∀ t, setLaw tag Z t ≤ m * ν t) (hle2 : ∀ t, setLaw tag (Z.image φ) t ≤ m * ν t)
    (inward : Bool) :
    ∑ y ∈ Z, ∑ i : Fin d, |wt (pred ν i (tag y)) (xor inward (tag y i)) -
        wt (pred ν i (tag (φ y))) (xor inward (tag (φ y) i))| ≤
      Z.card * (1 + 32 * √2 * (√d * √(√d * √(log m)))) := by
  set lw := setLaw tag Z
  have hZ' : (Z.image φ).Nonempty := hZ.image φ
  have hlw := setLaw_isLaw tag hZ
  have himg := setLaw_image tag Z φ hφ s htag
  have e1 := set_pred_err tag hZ hν hm hle1 (fun t i => xor inward (t i))
  have e2 := set_pred_err tag hZ' hν hm hle2 (fun t i => xor inward (t i))
  rw [sum_image hφ, card_image_of_injOn hφ, himg] at e2
  -- the exact transfer, up to direction `s`
  have hmid : ∀ y ∈ Z, ∑ i : Fin d, |wt (pred lw i (tag y)) (xor inward (tag y i)) -
      wt (pred (transl lw s) i (tag (φ y))) (xor inward (tag (φ y) i))| ≤ 1 := by
    intro y hy
    rw [← sum_erase_add _ _ (mem_univ s)]
    have hz : ∑ i ∈ univ.erase s, |wt (pred lw i (tag y)) (xor inward (tag y i)) -
        wt (pred (transl lw s) i (tag (φ y))) (xor inward (tag (φ y) i))| = 0 := by
      apply sum_eq_zero; intro i hi
      have hi' : i ≠ s := ne_of_mem_erase hi
      rw [htag y hy, pred_transl lw hi', flip_apply_ne hi', sub_self, abs_zero]
    rw [hz, zero_add]
    have h0 := wt_nonneg (pred_nonneg hlw.nonneg s (tag y)) (pred_le_one hlw.nonneg s (tag y)) (xor inward (tag y s))
    have h1 := wt_le_one (pred_nonneg hlw.nonneg s (tag y)) (pred_le_one hlw.nonneg s (tag y)) (xor inward (tag y s))
    have hl' := transl_isLaw hlw s
    have h2 := wt_nonneg (pred_nonneg hl'.nonneg s (tag (φ y))) (pred_le_one hl'.nonneg s (tag (φ y)))
      (xor inward (tag (φ y) s))
    have h3 := wt_le_one (pred_nonneg hl'.nonneg s (tag (φ y))) (pred_le_one hl'.nonneg s (tag (φ y)))
      (xor inward (tag (φ y) s))
    rw [abs_le]; constructor <;> linarith
  have htri : ∀ y ∈ Z, ∑ i : Fin d, |wt (pred ν i (tag y)) (xor inward (tag y i)) -
        wt (pred ν i (tag (φ y))) (xor inward (tag (φ y) i))| ≤
      ∑ i : Fin d, |wt (pred ν i (tag y)) (xor inward (tag y i)) - wt (pred lw i (tag y)) (xor inward (tag y i))| +
      ∑ i : Fin d, |wt (pred lw i (tag y)) (xor inward (tag y i)) -
        wt (pred (transl lw s) i (tag (φ y))) (xor inward (tag (φ y) i))| +
      ∑ i : Fin d, |wt (pred ν i (tag (φ y))) (xor inward (tag (φ y) i)) -
        wt (pred (transl lw s) i (tag (φ y))) (xor inward (tag (φ y) i))| := by
    intro y _
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum; intro i _
    have := abs_sub_le (wt (pred ν i (tag y)) (xor inward (tag y i))) (wt (pred lw i (tag y)) (xor inward (tag y i)))
      (wt (pred ν i (tag (φ y))) (xor inward (tag (φ y) i)))
    have := abs_sub_le (wt (pred lw i (tag y)) (xor inward (tag y i)))
      (wt (pred (transl lw s) i (tag (φ y))) (xor inward (tag (φ y) i)))
      (wt (pred ν i (tag (φ y))) (xor inward (tag (φ y) i)))
    rw [abs_sub_comm (wt (pred (transl lw s) i (tag (φ y))) _)] at this
    linarith
  calc _ ≤ ∑ y ∈ Z, (∑ i : Fin d, |wt (pred ν i (tag y)) (xor inward (tag y i)) -
          wt (pred lw i (tag y)) (xor inward (tag y i))| + 1 +
        ∑ i : Fin d, |wt (pred ν i (tag (φ y))) (xor inward (tag (φ y) i)) -
          wt (pred (transl lw s) i (tag (φ y))) (xor inward (tag (φ y) i))|) :=
        sum_le_sum fun y hy => (htri y hy).trans (by linarith [hmid y hy])
    _ = _ + _ + _ := by rw [sum_add_distrib, sum_add_distrib]
    _ ≤ 16 * √2 * Z.card * (√d * √(√d * √(log m))) + Z.card + 16 * √2 * Z.card * (√d * √(√d * √(log m))) := by
        rw [sum_const, nsmul_eq_mul, mul_one]
        linarith [e1, e2]
    _ = _ := by ring

end X1362
