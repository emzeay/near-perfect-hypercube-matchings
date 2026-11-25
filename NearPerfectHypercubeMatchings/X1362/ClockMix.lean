import X1362.ClockBox1

/-!
# The mixture assignment of the clock opening

`X1362-proof.md` l. 3434–3458. The internal repair gives `w₀` with unit
outgoing weight at every live label of the erasure `U` and incoming weight at
most one, supported inside `U`. The survivor capacity gives the strict
outward assignment `w₁` with unit demand on the same labels and target cap
`1 - ε₁`. The mixture `w = (1 - 1/D_m) w₀ + (1/D_m) w₁`, `D_m = 2^m`, has
unit demand, incoming cap `1 - ε₁/D_m`, and total incoming mass at most one
at every row outside `U` (a row has `D_m` labels and `w₀` sends nothing
there). These are the weight fields of `ClockIn`.
-/

namespace X1362

open Finset SimpleGraph

variable {d m : ℕ}

open Classical in
/-- **The weight fields of the mixture.** -/
theorem mix_weights (P : SimpleGraph (Cube d × Cube m)) (W : Finset (Cube d × Cube m))
    (U Rv : Finset (Cube d)) (hUR : Disjoint U Rv) (J : Finset (Fin m))
    (w₀ w₁ : Cube d × Cube m → Cube d × Cube m → ℝ) {η ε₁ : ℝ}
    (h00 : ∀ a b, 0 ≤ w₀ a b) (h0η : ∀ a b, w₀ a b ≤ η)
    (h0supp : ∀ a b, w₀ a b ≠ 0 → a ∈ W ∧ a.1 ∈ U ∧ (boxHost d m).Adj a b ∧ ¬ P.Adj a b ∧ b ∈ W ∧
      b.1 ∈ U ∧ Transv J a b)
    (h0out : ∀ a ∈ W, a.1 ∈ U → ∑ b, w₀ a b = 1) (h0in : ∀ b, ∑ a, w₀ a b ≤ 1)
    (h10 : ∀ a b, 0 ≤ w₁ a b) (h1η : ∀ a b, w₁ a b ≤ η)
    (h1supp : ∀ a b, w₁ a b ≠ 0 → a ∈ W ∧ a.1 ∈ U ∧ (boxHost d m).Adj a b ∧ ¬ P.Adj a b ∧ b ∈ W ∧
      b.1 ∉ Rv ∧ Transv J a b)
    (h1out : ∀ a ∈ W, a.1 ∈ U → ∑ b, w₁ a b = 1) (h1in : ∀ b, ∑ a, w₁ a b ≤ 1 - ε₁)
    (hε₁ : 0 ≤ ε₁) :
    let w := fun a b => (1 - 1 / (2 ^ m : ℝ)) * w₀ a b + 1 / (2 ^ m : ℝ) * w₁ a b
    (∀ a b, 0 ≤ w a b) ∧ (∀ a b, w a b ≤ η) ∧
    (∀ a b, w a b ≠ 0 → a ∈ W ∧ a.1 ∈ U ∧ (boxHost d m).Adj a b ∧ ¬ P.Adj a b ∧ b ∈ W ∧
      b.1 ∉ Rv ∧ Transv J a b) ∧
    (∀ a ∈ W, a.1 ∈ U → ∑ b, w a b = 1) ∧
    (∀ b, ∑ a, w a b ≤ 1 - ε₁ / 2 ^ m) ∧
    (∀ y, y ∉ U → y ∉ Rv → ∑ q ∈ arcsTo w Prod.fst y, w q.1 q.2 ≤ 1) := by
  intro w
  have hD : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hD0 : (0 : ℝ) < 2 ^ m := by positivity
  have hθ0 : 0 ≤ 1 / (2 ^ m : ℝ) := by positivity
  have hθ1 : 1 / (2 ^ m : ℝ) ≤ 1 := by rw [div_le_one hD0]; exact hD
  have hθ' : 0 ≤ 1 - 1 / (2 ^ m : ℝ) := by linarith
  have hw0 : ∀ a b, 0 ≤ w a b := fun a b => add_nonneg (mul_nonneg hθ' (h00 a b)) (mul_nonneg hθ0 (h10 a b))
  -- the support of `w`
  have hsupp : ∀ a b, w a b ≠ 0 → a ∈ W ∧ a.1 ∈ U ∧ (boxHost d m).Adj a b ∧ ¬ P.Adj a b ∧ b ∈ W ∧
      b.1 ∉ Rv ∧ Transv J a b := by
    intro a b h
    by_cases h0 : w₀ a b = 0
    · have h1 : w₁ a b ≠ 0 := by
        intro h1; apply h; simp only [w, h0, h1, mul_zero, add_zero]
      exact h1supp a b h1
    · obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := h0supp a b h0
      exact ⟨x1, x2, x3, x4, x5, Finset.disjoint_left.mp hUR x6, x7⟩
  refine ⟨hw0, ?_, hsupp, ?_, ?_, ?_⟩
  · intro a b
    have := h0η a b; have := h1η a b
    calc w a b ≤ (1 - 1 / (2 ^ m : ℝ)) * η + 1 / (2 ^ m : ℝ) * η :=
          add_le_add (mul_le_mul_of_nonneg_left (h0η a b) hθ') (mul_le_mul_of_nonneg_left (h1η a b) hθ0)
      _ = η := by ring
  · intro a ha haU
    simp only [w, sum_add_distrib, ← mul_sum, h0out a ha haU, h1out a ha haU]; ring
  · intro b
    simp only [w, sum_add_distrib, ← mul_sum]
    by_cases hb : b.1 ∈ U
    · have e1 := mul_le_mul_of_nonneg_left (h0in b) hθ'
      have e2 := mul_le_mul_of_nonneg_left (h1in b) hθ0
      have e3 : (1 - 1 / (2 ^ m : ℝ)) * 1 + 1 / 2 ^ m * (1 - ε₁) = 1 - ε₁ / 2 ^ m := by ring
      linarith
    · have hz : ∑ a, w₀ a b = 0 := sum_eq_zero fun a _ => by
        by_contra h; exact hb (h0supp a b h).2.2.2.2.2.1
      rw [hz, mul_zero, zero_add]
      have e2 := mul_le_mul_of_nonneg_left (h1in b) hθ0
      have e3 : 1 / (2 ^ m : ℝ) * (1 - ε₁) ≤ 1 - ε₁ / 2 ^ m := by
        have : 1 / (2 ^ m : ℝ) * (1 - ε₁) = 1 / 2 ^ m - ε₁ / 2 ^ m := by ring
        rw [this]; linarith
      linarith
  · intro y hyU _
    -- only `w₁` reaches row `y`, and the row has `2^m` labels
    have hsub : ∑ q ∈ arcsTo w Prod.fst y, w q.1 q.2 ≤
        ∑ b ∈ univ.filter (fun b : Cube d × Cube m => b.1 = y), ∑ a, w a b := by
      have : ∑ q ∈ arcsTo w Prod.fst y, w q.1 q.2 ≤
          ∑ q ∈ (univ.filter fun b : Cube d × Cube m => b.1 = y) ×ˢ (univ : Finset (Cube d × Cube m)),
            w q.2 q.1 := by
        rw [show ∑ q ∈ arcsTo w Prod.fst y, w q.1 q.2 =
            ∑ q ∈ (arcsTo w Prod.fst y).image Prod.swap, w q.2 q.1 by
          rw [sum_image (fun x _ y _ h => Prod.swap_injective h)]; rfl]
        apply sum_le_sum_of_subset_of_nonneg
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
          simp only [arcsTo, mem_filter, mem_univ, true_and] at hp
          simp only [mem_product, mem_filter, mem_univ, true_and, Prod.fst_swap, and_true]
          exact hp.1
        · intro q _ _; exact hw0 _ _
      rw [sum_product] at this
      exact this
    have hrow : ∀ b : Cube d × Cube m, b.1 = y → ∑ a, w a b ≤ 1 / 2 ^ m := by
      intro b hb
      have hz : ∑ a, w₀ a b = 0 := sum_eq_zero fun a _ => by
        by_contra h; exact hyU (hb ▸ (h0supp a b h).2.2.2.2.2.1)
      simp only [w, sum_add_distrib, ← mul_sum, hz, mul_zero, zero_add]
      have := h1in b
      calc 1 / (2 ^ m : ℝ) * ∑ a, w₁ a b ≤ 1 / 2 ^ m * 1 :=
            mul_le_mul_of_nonneg_left (by linarith) hθ0
        _ = 1 / 2 ^ m := mul_one _
    have hcard : (univ.filter fun b : Cube d × Cube m => b.1 = y).card = 2 ^ m := by
      have : (univ.filter fun b : Cube d × Cube m => b.1 = y) = ({y} : Finset (Cube d)) ×ˢ univ := by
        ext b; simp [Prod.ext_iff, eq_comm]
      rw [this, card_product, card_singleton, one_mul, card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
    calc _ ≤ _ := hsub
      _ ≤ ∑ b ∈ univ.filter (fun b : Cube d × Cube m => b.1 = y), 1 / (2 ^ m : ℝ) :=
          sum_le_sum fun b hb => hrow b (mem_filter.mp hb).2
      _ = 1 := by rw [sum_const, hcard, nsmul_eq_mul]; push_cast; field_simp

end X1362
