import X1362.ProbLLL

/-!
# Conditioning on a set of coordinates

`clock-opening.md` l. 35–45 ("For label tests condition on its own path
variable … For a row test condition on all paths with an end in that row").
For a set `Q` of coordinates, `merge ω₀ ω Q` takes `ω₀` on `Q` and `ω`
elsewhere.
* `pE_merge`: the expectation is the `ω₀`-average of the expectations of the
  slices.
* `pPr_le_of_slices`: a uniform bound on slice probabilities bounds the
  probability.
* `pE_coord`: the expectation of a function of one coordinate is its
  marginal average.
-/

namespace X1362

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, DecidableEq (Ω i)]

/-- Values `ω₀` on `Q`, `ω` elsewhere. -/
def merge (ω₀ ω : ∀ i, Ω i) (Q : Finset ι) : ∀ i, Ω i := fun i => if i ∈ Q then ω₀ i else ω i

lemma pw_merge (p : ∀ i, Ω i → ℝ) (ω₀ ω : ∀ i, Ω i) (Q : Finset ι) :
    pw p ω₀ * pw p ω = pw p (merge ω₀ ω Q) * pw p (merge ω ω₀ Q) := by
  unfold pw merge
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  split_ifs <;> ring

/-- **Averaging over slices.** -/
theorem pE_merge {p : ∀ i, Ω i → ℝ} (hp1 : ∀ i, ∑ x, p i x = 1) (Q : Finset ι)
    (G : (∀ i, Ω i) → ℝ) :
    pE p G = ∑ ω₀, pw p ω₀ * pE p (fun ω => G (merge ω₀ ω Q)) := by
  classical
  unfold pE
  simp_rw [mul_sum]
  -- the swap `(ω₀, ω) ↦ (merge ω₀ ω Q, merge ω ω₀ Q)` is an involution
  let e : (∀ i, Ω i) × (∀ i, Ω i) ≃ (∀ i, Ω i) × (∀ i, Ω i) :=
    { toFun := fun t => (merge t.1 t.2 Q, merge t.2 t.1 Q)
      invFun := fun t => (merge t.1 t.2 Q, merge t.2 t.1 Q)
      left_inv := fun t => by ext <;> simp [merge] <;> split_ifs <;> rfl
      right_inv := fun t => by ext <;> simp [merge] <;> split_ifs <;> rfl }
  have hrhs : ∑ ω₀, ∑ ω, pw p ω₀ * (pw p ω * G (merge ω₀ ω Q)) =
      ∑ t : (∀ i, Ω i) × (∀ i, Ω i), pw p (e t).1 * pw p (e t).2 * G (e t).1 := by
    rw [← Fintype.sum_prod_type']
    apply sum_congr rfl; intro t _
    simp only [e, Equiv.coe_fn_mk]
    rw [← pw_merge]; ring
  have : ∀ α, ∑ β, pw p α * pw p β * G α = pw p α * G α := by
    intro α; rw [← sum_mul, ← mul_sum, sum_pw_eq_one hp1]; ring
  rw [hrhs, Equiv.sum_comp e (fun t => pw p t.1 * pw p t.2 * G t.1)]
  simp only [Fintype.sum_prod_type, this]

/-- **A uniform bound on the slices bounds the probability.** -/
theorem pPr_le_of_slices {p : ∀ i, Ω i → ℝ} (hp0 : ∀ i x, 0 ≤ p i x) (hp1 : ∀ i, ∑ x, p i x = 1)
    (Q : Finset ι) (F : (∀ i, Ω i) → Prop) {b : ℝ}
    (h : ∀ ω₀, pPr p (fun ω => F (merge ω₀ ω Q)) ≤ b) : pPr p F ≤ b := by
  classical
  unfold pPr
  rw [pE_merge hp1 Q]
  calc ∑ ω₀, pw p ω₀ * pE p (fun ω => if F (merge ω₀ ω Q) then (1 : ℝ) else 0)
      ≤ ∑ ω₀, pw p ω₀ * b := by
        apply sum_le_sum; intro ω₀ _
        apply mul_le_mul_of_nonneg_left _ (pw_nonneg hp0 ω₀)
        have := h ω₀; unfold pPr at this; convert this
    _ = b := by rw [← sum_mul, sum_pw_eq_one hp1, one_mul]

/-- **Expectation of a function of one coordinate.** -/
theorem pE_coord {p : ∀ i, Ω i → ℝ} (hp1 : ∀ i, ∑ x, p i x = 1) (a : ι) (h : Ω a → ℝ) :
    pE p (fun ω => h (ω a)) = ∑ x, p a x * h x := by
  classical
  rw [← pE_avgAt hp1 a]
  unfold avgAt
  simp only [Function.update_self]
  exact pE_const hp1 _

/-- Merged points agree with `ω₀` on `Q`. -/
lemma merge_of_mem {ω₀ ω : ∀ i, Ω i} {Q : Finset ι} {i : ι} (h : i ∈ Q) : merge ω₀ ω Q i = ω₀ i := by
  simp [merge, h]

lemma merge_of_notMem {ω₀ ω : ∀ i, Ω i} {Q : Finset ι} {i : ι} (h : i ∉ Q) : merge ω₀ ω Q i = ω i := by
  simp [merge, h]

lemma merge_update {ω₀ ω : ∀ i, Ω i} {Q : Finset ι} {a : ι} (x : Ω a) :
    merge ω₀ (Function.update ω a x) Q = if a ∈ Q then merge ω₀ ω Q else Function.update (merge ω₀ ω Q) a x := by
  funext i
  split_ifs with ha
  · unfold merge; split_ifs with hi
    · rfl
    · rw [Function.update_of_ne (fun h => hi (by rw [h]; exact ha))]
  · unfold merge
    by_cases hia : i = a
    · subst hia; simp [ha]
    · rw [Function.update_of_ne hia, Function.update_of_ne hia]

end X1362
