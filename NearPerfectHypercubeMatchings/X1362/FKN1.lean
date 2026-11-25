import X1362.RepairCert

/-!
# Near-minimal cuts are near coordinate halves (FKN type), part 1

`repair-and-row-closure.md` l. 113–131 (`X1362-proof.md` l. 3279–3297).
For `f : Q_d → ℝ`, its degree-one part is `g = Σ_i a_i χ_i` with
`a_i = f̂({i})`. This file computes `E g² = Σ a_i²` and
`E g⁴ = 3 (Σ a_i²)² - 2 Σ a_i⁴`, and expresses `E (f - g)²` spectrally.
-/

namespace X1362

open Finset

variable {d : ℕ}

lemma expect_add' (f g : Cube d → ℝ) : expect (fun x => f x + g x) = expect f + expect g := by
  unfold expect; rw [sum_add_distrib, add_div]

lemma expect_const_mul (c : ℝ) (f : Cube d → ℝ) : expect (fun x => c * f x) = c * expect f := by
  unfold expect; rw [← mul_sum, mul_div_assoc]

lemma expect_sum' {ι : Type*} (s : Finset ι) (F : ι → Cube d → ℝ) :
    expect (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, expect (F i) := by
  unfold expect; rw [sum_comm, sum_div]

lemma expect_mono' {f g : Cube d → ℝ} (h : ∀ x, f x ≤ g x) : expect f ≤ expect g := by
  unfold expect; exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma expect_const' (c : ℝ) : expect (fun _ : Cube d => c) = c := by
  unfold expect; rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul]; push_cast; field_simp

lemma walsh_singleton (i : Fin d) (x : Cube d) : walsh {i} x = sgn (x i) := by
  simp [walsh]

lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

/-- The degree-one part. -/
noncomputable def deg1 (f : Cube d → ℝ) (x : Cube d) : ℝ := ∑ i, fhat f {i} * sgn (x i)

lemma fhat_deg1 (f : Cube d → ℝ) (J : Finset (Fin d)) :
    fhat (deg1 f) J = ∑ i, if J = {i} then fhat f {i} else 0 := by
  classical
  unfold fhat deg1
  have : (fun x => (∑ i, fhat f {i} * sgn (x i)) * walsh J x) =
      fun x => ∑ i, fhat f {i} * (walsh {i} x * walsh J x) := by
    funext x; rw [sum_mul]; apply sum_congr rfl; intro i _; rw [walsh_singleton]; ring
  rw [this, expect_sum']
  apply sum_congr rfl; intro i _
  rw [expect_const_mul, expect_walsh_mul]
  by_cases h : J = {i}
  · rw [if_pos h.symm, if_pos h, mul_one]; subst h; rfl
  · rw [if_neg (Ne.symm h), if_neg h]; ring

lemma fhat_deg1' (f : Cube d → ℝ) (J : Finset (Fin d)) :
    fhat (deg1 f) J = if J.card = 1 then fhat f J else 0 := by
  classical
  rw [fhat_deg1]
  split_ifs with h
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    rw [sum_eq_single i]
    · simp
    · intro j _ hj; rw [if_neg]; intro h'; exact hj (singleton_injective h'.symm)
    · simp
  · apply sum_eq_zero; intro i _; rw [if_neg]; rintro rfl; exact h (card_singleton i)

/-- `E g² = Σ a_i²`. -/
lemma expect_deg1_sq (f : Cube d → ℝ) :
    expect (fun x => deg1 f x * deg1 f x) = ∑ i, fhat f {i} ^ 2 := by
  classical
  rw [parseval]
  simp_rw [fhat_deg1']
  rw [← sum_filter_add_sum_filter_not univ (fun J : Finset (Fin d) => J.card = 1)]
  rw [sum_eq_zero (s := univ.filter fun J : Finset (Fin d) => ¬ J.card = 1) (fun J hJ => by
    rw [if_neg (mem_filter.mp hJ).2]; ring), add_zero]
  rw [sum_congr rfl (fun J hJ => by rw [if_pos (mem_filter.mp hJ).2]) ]
  symm
  apply sum_bij (fun i _ => ({i} : Finset (Fin d)))
  · intro i _; exact mem_filter.mpr ⟨mem_univ _, card_singleton i⟩
  · intro i _ j _ h; exact singleton_injective h
  · intro J hJ; obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_filter.mp hJ).2; exact ⟨i, mem_univ _, rfl⟩
  · intro i _; ring

/-- `E (f - g)²` is the weight off level one. -/
lemma expect_sub_deg1_sq (f : Cube d → ℝ) :
    expect (fun x => (f x - deg1 f x) * (f x - deg1 f x)) =
      ∑ J ∈ univ.filter (fun J : Finset (Fin d) => J.card ≠ 1), fhat f J ^ 2 := by
  classical
  rw [parseval]
  have hlin : ∀ J, fhat (fun x => f x - deg1 f x) J = fhat f J - fhat (deg1 f) J := by
    intro J; unfold fhat
    have : (fun x => (f x - deg1 f x) * walsh J x) = fun x => f x * walsh J x + (-1) * (deg1 f x * walsh J x) := by
      funext x; ring
    rw [this, expect_add', expect_const_mul]; ring
  simp_rw [hlin, fhat_deg1']
  rw [sum_filter]
  apply sum_congr rfl; intro J _
  split_ifs <;> simp_all <;> ring

lemma expect_flip_neg {F : Cube d → ℝ} (t : Fin d) (h : ∀ x, F (flip t x) = - F x) : expect F = 0 := by
  classical
  unfold expect
  have : ∑ x, F x = 0 := by
    have e := Fintype.sum_equiv (flipEquiv t) (fun x => F (flip t x)) F (fun x => rfl)
    simp_rw [h, sum_neg_distrib] at e
    linarith
  rw [this, zero_div]

lemma sgn_flip_self (t : Fin d) (x : Cube d) : sgn (flip t x t) = - sgn (x t) := by
  rw [flip_apply_self]; cases x t <;> simp [sgn]

lemma sgn_flip_ne {t k : Fin d} (h : k ≠ t) (x : Cube d) : sgn (flip t x k) = sgn (x k) := by
  rw [flip_apply_ne h]

lemma expect_sgn2 (k l : Fin d) : expect (fun x => sgn (x k) * sgn (x l)) = if k = l then 1 else 0 := by
  have := expect_walsh_mul (d := d) {k} {l}
  simp only [walsh_singleton] at this
  rw [this]
  by_cases h : k = l
  · simp [h]
  · rw [if_neg (fun h' => h (singleton_injective h')), if_neg h]

lemma expect_sgn4 {i j : Fin d} (hij : i ≠ j) (k l : Fin d) :
    expect (fun x => sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l))) =
      if k = i then (if j = l then 1 else 0) else if k = j then (if i = l then 1 else 0) else 0 := by
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, ← expect_sgn2]
    congr 1; funext x
    have := sgn_sq (x k); linear_combination (sgn (x j) * sgn (x l)) * this
  · rw [if_neg hki]
    by_cases hkj : k = j
    · subst hkj
      rw [if_pos rfl, ← expect_sgn2]
      congr 1; funext x
      have := sgn_sq (x k); linear_combination (sgn (x i) * sgn (x l)) * this
    · rw [if_neg hkj]
      by_cases hlk : l = k
      · subst hlk
        have : (fun x : Cube d => sgn (x i) * sgn (x j) * (sgn (x l) * sgn (x l))) =
            fun x => sgn (x i) * sgn (x j) := by funext x; rw [sgn_sq]; ring
        rw [this, expect_sgn2, if_neg hij]
      · apply expect_flip_neg k
        intro x
        rw [sgn_flip_ne (Ne.symm hki), sgn_flip_ne (Ne.symm hkj), sgn_flip_self, sgn_flip_ne hlk]
        ring

lemma deg1_four_eq (f : Cube d → ℝ) (x : Cube d) :
    (deg1 f x * deg1 f x) * (deg1 f x * deg1 f x) =
      ∑ i, ∑ j, ∑ k, ∑ l, (fhat f {i} * fhat f {j} * (fhat f {k} * fhat f {l})) *
        (sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l))) := by
  unfold deg1
  rw [sum_mul_sum]
  simp_rw [sum_mul, mul_sum]
  apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _; apply sum_congr rfl; intro l _
  ring

lemma four_sum (a : Fin d → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, a i * a j * (a k * a l) *
      expect (fun x => sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l))) =
      3 * (∑ i, a i ^ 2) ^ 2 - 2 * ∑ i, a i ^ 4 := by
  classical
  have inner : ∀ i j, (∑ k, ∑ l, a i * a j * (a k * a l) *
      expect (fun x => sgn (x i) * sgn (x j) * (sgn (x k) * sgn (x l)))) =
      if i = j then a i * a j * ∑ k, a k ^ 2 else 2 * (a i * a j) ^ 2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, mul_sum]
      apply sum_congr rfl; intro k _
      have e : ∀ l, expect (fun x => sgn (x i) * sgn (x i) * (sgn (x k) * sgn (x l))) =
          if k = l then 1 else 0 := by
        intro l; rw [← expect_sgn2]; congr 1; funext x; rw [sgn_sq, one_mul]
      simp_rw [e, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
      ring
    · rw [if_neg hij]
      simp_rw [expect_sgn4 hij]
      rw [← add_sum_erase _ _ (mem_univ i)]
      rw [← add_sum_erase _ _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
      rw [sum_eq_zero (s := (univ.erase i).erase j) (fun k hk => by
        have hk' : k ≠ i ∧ k ≠ j := ⟨ne_of_mem_erase (mem_of_mem_erase hk), ne_of_mem_erase hk⟩
        apply sum_eq_zero; intro l _; rw [if_neg hk'.1, if_neg hk'.2]; ring)]
      simp only [if_true, Ne.symm hij, if_false, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ]
      ring
  simp_rw [inner]
  have e2 : ∀ i, ∑ j, (if i = j then a i * a j * ∑ k, a k ^ 2 else 2 * (a i * a j) ^ 2) =
      a i ^ 2 * ∑ k, a k ^ 2 + 2 * (a i ^ 2 * ∑ j, a j ^ 2 - a i ^ 4) := by
    intro i
    rw [sum_ite, filter_eq univ i, if_pos (mem_univ _), sum_singleton]
    have : ∑ j ∈ univ.filter (fun j => ¬ i = j), 2 * (a i * a j) ^ 2 =
        2 * (a i ^ 2 * ∑ j, a j ^ 2 - a i ^ 4) := by
      rw [← mul_sum]
      congr 1
      rw [mul_sum, ← sum_filter_add_sum_filter_not univ (fun j => i = j), filter_eq univ i, if_pos (mem_univ _),
        sum_singleton]
      have : ∑ j ∈ univ.filter (fun j => ¬ i = j), a i ^ 2 * a j ^ 2 =
          ∑ j ∈ univ.filter (fun j => ¬ i = j), (a i * a j) ^ 2 := by
        apply sum_congr rfl; intro j _; ring
      rw [this]; ring
    rw [this]; ring
  simp_rw [e2]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, ← sum_mul]
  ring

/-- `E g⁴ = 3 (Σ a_i²)² - 2 Σ a_i⁴`. -/
lemma expect_deg1_four (f : Cube d → ℝ) :
    expect (fun x => (deg1 f x * deg1 f x) * (deg1 f x * deg1 f x)) =
      3 * (∑ i, fhat f {i} ^ 2) ^ 2 - 2 * ∑ i, fhat f {i} ^ 4 := by
  simp_rw [deg1_four_eq, expect_sum', expect_const_mul]
  exact four_sum (fun i => fhat f {i})

end X1362
