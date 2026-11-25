import X1362.Entropy1
import X1362.Cube

/-!
# Laws of tags, predictors and the entropy chain rule

`X1362-proof.md` l. 1962–1983. A law on tags is a probability mass function
`μ` on `Q_d`. With the coordinates in their natural order, the prefix class
of `x` at level `i` is the set of tags agreeing with `x` before `i`; its mass
is `pmass μ i x`, and the predicted probability of a one at `i` is
`pred μ i x`. The chain rule `H(μ) = Σ_i E_μ H₂(pred_i)` follows from the
tower identity `E_μ A = E_μ [E_μ(A | prefix)]` and the two-point computation
on each class.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- Agreement before `i`. -/
def Pre (i : ℕ) (x y : Cube d) : Prop := ∀ j : Fin d, (j : ℕ) < i → x j = y j

lemma pre_refl (i : ℕ) (x : Cube d) : Pre i x x := fun _ _ => rfl
lemma pre_symm {i : ℕ} {x y : Cube d} (h : Pre i x y) : Pre i y x := fun j hj => (h j hj).symm
lemma pre_trans {i : ℕ} {x y z : Cube d} (h1 : Pre i x y) (h2 : Pre i y z) : Pre i x z :=
  fun j hj => (h1 j hj).trans (h2 j hj)

open Classical in
/-- The prefix class of `x` at level `i`. -/
noncomputable def preCls (i : ℕ) (x : Cube d) : Finset (Cube d) := univ.filter fun y => Pre i x y

open Classical in
lemma preCls_eq {i : ℕ} {x y : Cube d} (h : Pre i x y) : preCls i x = preCls i y := by
  ext z; simp only [preCls, mem_filter, mem_univ, true_and]
  exact ⟨fun h' => pre_trans (pre_symm h) h', fun h' => pre_trans h h'⟩

/-- The mass of the prefix class. -/
noncomputable def pmass (μ : Cube d → ℝ) (i : ℕ) (x : Cube d) : ℝ := ∑ y ∈ preCls i x, μ y

open Classical in
/-- The predicted probability of a one at coordinate `i`. -/
noncomputable def pred (μ : Cube d → ℝ) (i : Fin d) (x : Cube d) : ℝ :=
  (∑ y ∈ (preCls i x).filter (fun y => y i = true), μ y) / pmass μ i x

/-- A law: a probability mass function. -/
structure IsLaw (μ : Cube d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_one : ∑ x, μ x = 1

lemma pmass_nonneg {μ : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) (i : ℕ) (x : Cube d) : 0 ≤ pmass μ i x :=
  sum_nonneg fun y _ => hμ y

lemma le_pmass {μ : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) (i : ℕ) (x : Cube d) : μ x ≤ pmass μ i x := by
  unfold pmass
  exact single_le_sum (fun y _ => hμ y) (by simp [preCls, pre_refl])

lemma pred_nonneg {μ : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) (i : Fin d) (x : Cube d) : 0 ≤ pred μ i x :=
  div_nonneg (sum_nonneg fun y _ => hμ y) (pmass_nonneg hμ _ _)

lemma pred_le_one {μ : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) (i : Fin d) (x : Cube d) : pred μ i x ≤ 1 := by
  unfold pred
  rcases (pmass_nonneg hμ i x).eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · rw [div_le_one h]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => hμ y)

lemma pmass_congr {μ : Cube d → ℝ} {i : ℕ} {x y : Cube d} (h : Pre i x y) : pmass μ i x = pmass μ i y := by
  unfold pmass; rw [preCls_eq h]

lemma pred_congr {μ : Cube d → ℝ} {i : Fin d} {x y : Cube d} (h : Pre i x y) : pred μ i x = pred μ i y := by
  unfold pred; rw [preCls_eq h, pmass_congr h]

open Classical in
/-- **The tower identity.** -/
theorem tower (μ : Cube d → ℝ) (hμ : ∀ x, 0 ≤ μ x) (i : ℕ) (A : Cube d → ℝ) :
    ∑ x, μ x * A x = ∑ x, μ x * ((∑ y ∈ preCls i x, μ y * A y) / pmass μ i x) := by
  have h1 : ∑ x, μ x * ((∑ y ∈ preCls i x, μ y * A y) / pmass μ i x) =
      ∑ y, μ y * A y * ∑ x ∈ preCls i y, μ x / pmass μ i y := by
    simp only [mul_div_assoc', sum_div, mul_sum]
    rw [sum_comm' (t' := univ) (s' := fun y => preCls i y)]
    · apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x hx
      have hxy : Pre i y x := (mem_filter.mp hx).2
      rw [pmass_congr hxy]; ring
    · intro x y; simp only [preCls, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨pre_symm h, trivial⟩, fun h => pre_symm h.1⟩
  rw [h1]
  apply sum_congr rfl; intro y _
  rcases (pmass_nonneg hμ i y).eq_or_lt with h | h
  · have : μ y = 0 := le_antisymm (h ▸ le_pmass hμ i y) (hμ y)
    simp [this]
  · rw [← sum_div]
    have : ∑ x ∈ preCls i y, μ x = pmass μ i y := rfl
    rw [this, div_self h.ne', mul_one]

/-- Entropy in bits. -/
noncomputable def ent (μ : Cube d → ℝ) : ℝ := ∑ x, negMulLog (μ x) / log 2

open Classical in
/-- The class above `i`: agreement before `i + 1`. -/
lemma preCls_succ_filter {i : Fin d} (x : Cube d) :
    preCls (i + 1) x = (preCls i x).filter fun y => y i = x i := by
  ext y; simp only [preCls, mem_filter, mem_univ, true_and]
  constructor
  · intro h; exact ⟨fun j hj => h j (by omega), (h i (by omega)).symm⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact h1 j h
    · rw [show j = i from Fin.ext h]; exact h2.symm

lemma pmass_succ {μ : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) {i : Fin d} (x : Cube d) :
    pmass μ (i + 1) x = if x i = true then pred μ i x * pmass μ i x
      else (1 - pred μ i x) * pmass μ i x := by
  classical
  unfold pred
  by_cases hm : pmass μ i x = 0
  · rw [hm]; simp only [mul_zero, ite_self]
    apply le_antisymm _ (pmass_nonneg hμ _ _)
    rw [← hm]; unfold pmass; rw [preCls_succ_filter]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun y _ _ => hμ y)
  · unfold pmass; rw [preCls_succ_filter]
    unfold pmass at hm
    split_ifs with hx
    · rw [div_mul_cancel₀ _ hm]; congr 1; ext y; simp [hx]
    · rw [sub_mul, one_mul, div_mul_cancel₀ _ hm]
      have := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true) μ
      have e : (preCls i x).filter (fun y => y i = x i) = (preCls i x).filter (fun y => ¬ y i = true) := by
        ext y; simp only [mem_filter]; simp only [Bool.not_eq_true] at hx; rw [hx]; simp
      rw [e]; linarith

/-- The conditional probability of the realized bit. -/
noncomputable def cprob (μ : Cube d → ℝ) (i : Fin d) (x : Cube d) : ℝ :=
  if x i = true then pred μ i x else 1 - pred μ i x

open Classical in
lemma preCls_zero (x : Cube d) : preCls 0 x = univ := by
  ext y; simp [preCls, Pre]

open Classical in
lemma preCls_last (x : Cube d) : preCls d x = {x} := by
  ext y; simp only [preCls, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h; funext j; exact (h j j.2).symm
  · rintro rfl; exact pre_refl _ _

lemma pmass_zero {μ : Cube d → ℝ} (hμ : IsLaw μ) (x : Cube d) : pmass μ 0 x = 1 := by
  unfold pmass; rw [preCls_zero]; exact hμ.sum_one

lemma pmass_last (μ : Cube d → ℝ) (x : Cube d) : pmass μ d x = μ x := by
  unfold pmass; rw [preCls_last, sum_singleton]

lemma pmass_succ' {μ : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) (i : Fin d) (x : Cube d) :
    pmass μ (i + 1) x = cprob μ i x * pmass μ i x := by
  rw [pmass_succ hμ]; unfold cprob; split_ifs <;> rfl

lemma pmass_anti {μ : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) {i j : ℕ} (hij : i ≤ j) (x : Cube d) :
    pmass μ j x ≤ pmass μ i x := by
  classical
  unfold pmass
  apply sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => hμ y)
  intro y hy
  simp only [preCls, mem_filter, mem_univ, true_and] at hy ⊢
  exact fun k hk => hy k (by omega)

open Classical in
/-- The telescoping identity `log μ(x) = Σ_i log P_i(x)`. -/
lemma log_eq_sum {μ : Cube d → ℝ} (hμ : IsLaw μ) {x : Cube d} (hx : 0 < μ x) :
    log (μ x) = ∑ i : Fin d, log (cprob μ i x) := by
  have key : ∀ k ≤ d, log (pmass μ k x) = ∑ i ∈ univ.filter (fun i : Fin d => (i : ℕ) < k),
      log (cprob μ i x) := by
    intro k hk
    induction k with
    | zero => simp [pmass_zero hμ]
    | succ k ih =>
      have hk' : k < d := by omega
      have h1 := pmass_succ' hμ.nonneg ⟨k, hk'⟩ x
      have hpos : 0 < pmass μ k x :=
        lt_of_lt_of_le hx (by rw [← pmass_last μ x]; exact pmass_anti hμ.nonneg (by omega) x)
      have hpos' : 0 < pmass μ (k + 1) x :=
        lt_of_lt_of_le hx (by rw [← pmass_last μ x]; exact pmass_anti hμ.nonneg (by omega) x)
      simp only [Fin.val_mk] at h1
      have hc : 0 < cprob μ ⟨k, hk'⟩ x := by
        rw [h1] at hpos'; exact pos_of_mul_pos_left hpos' hpos.le
      rw [h1, log_mul hc.ne' hpos.ne', ih (by omega)]
      have e : univ.filter (fun i : Fin d => (i : ℕ) < k + 1) =
          insert ⟨k, hk'⟩ (univ.filter fun i : Fin d => (i : ℕ) < k) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [e, sum_insert (by simp)]
  have := key d le_rfl
  rw [pmass_last] at this
  rw [this]; congr 1; ext i; simp

open Classical in
/-- **The entropy chain rule.** -/
theorem chain_rule {μ : Cube d → ℝ} (hμ : IsLaw μ) :
    ent μ = ∑ i : Fin d, ∑ x, μ x * H2 (pred μ i x) := by
  -- pointwise expansion
  have h1 : ent μ = ∑ i : Fin d, ∑ x, μ x * (-log (cprob μ i x) / log 2) := by
    unfold ent
    rw [sum_comm]
    apply sum_congr rfl; intro x _
    rcases (hμ.nonneg x).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [← mul_sum, ← sum_div, sum_neg_distrib, ← log_eq_sum hμ h, negMulLog]; ring
  rw [h1]
  apply sum_congr rfl; intro i _
  rw [tower μ hμ.nonneg i]
  apply sum_congr rfl; intro x _
  congr 1
  rcases (pmass_nonneg hμ.nonneg i x).eq_or_lt with hm | hm
  · -- zero mass: both sides vanish in the product, but we compute directly
    have hp : pred μ i x = 0 := by unfold pred; rw [← hm, div_zero]
    rw [hp, ← hm, div_zero]; simp [H2]
  · -- split the class by the bit at `i`
    set p := pred μ i x
    have hS1 : ∑ y ∈ (preCls i x).filter (fun y => y i = true), μ y = p * pmass μ i x := by
      simp only [p, pred]; rw [div_mul_cancel₀ _ hm.ne']
    have hsplit := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true)
      (fun y => μ y * (-log (cprob μ i y) / log 2))
    have hT : ∑ y ∈ (preCls i x).filter (fun y => y i = true), μ y * (-log (cprob μ i y) / log 2) =
        p * pmass μ i x * (-log p / log 2) := by
      rw [← hS1, sum_mul]; apply sum_congr rfl; intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      have : cprob μ i y = p := by
        unfold cprob; rw [if_pos hy2]; exact pred_congr (pre_symm (mem_filter.mp hy1).2)
      rw [this]
    have hF : ∑ y ∈ (preCls i x).filter (fun y => ¬ y i = true), μ y * (-log (cprob μ i y) / log 2) =
        (1 - p) * pmass μ i x * (-log (1 - p) / log 2) := by
      have hS0 : ∑ y ∈ (preCls i x).filter (fun y => ¬ y i = true), μ y = (1 - p) * pmass μ i x := by
        have := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true) μ
        rw [sub_mul, one_mul, ← hS1]; unfold pmass; linarith
      rw [← hS0, sum_mul]; apply sum_congr rfl; intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      have : cprob μ i y = 1 - p := by
        unfold cprob; rw [if_neg hy2]; congr 1; exact pred_congr (pre_symm (mem_filter.mp hy1).2)
      rw [this]
    rw [← hsplit, hT, hF]
    unfold H2 binEntropy
    rw [log_inv, log_inv]
    field_simp

end X1362
