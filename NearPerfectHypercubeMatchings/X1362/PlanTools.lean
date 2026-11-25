import X1362.CorrectionFlow

/-!
# Tools for planning the requests

`guarded-pure-deletions.md` l. 30–96.
* `exists_dist`: a total `S ≤ C·|R|` is spread over receivers `R` with at
  most `C` each.
* `selTags`: the tags of a correction unit from a source with marked axis
  `j` and deficit `δ`. Its effect is `-2·sign δ` on axis `j` and zero
  elsewhere (`unitEff_sel_*`).
* `resid`: the residual moments after the base flow, `μ_i - μ_∅ χ_i(z)`.
  They are even, bounded by `2n`, and sum to zero.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- **Spreading a total over receivers.** -/
theorem exists_dist {V : Type*} [Fintype V] [DecidableEq V] (R : Finset V) (C : ℕ) :
    ∀ S, S ≤ C * R.card → ∃ f : V → ℕ, (∀ x ∉ R, f x = 0) ∧ (∀ x, f x ≤ C) ∧ ∑ x, f x = S := by
  induction R using Finset.induction_on with
  | empty =>
    intro S hS
    simp at hS; subst hS
    exact ⟨0, fun _ _ => rfl, fun _ => Nat.zero_le _, by simp⟩
  | insert a R ha ih =>
    intro S hS
    rw [card_insert_of_notMem ha] at hS
    obtain ⟨f, hf0, hfC, hfS⟩ := ih (S - min C S) (by rw [mul_add, mul_one] at hS; omega)
    refine ⟨Function.update f a (min C S), ?_, ?_, ?_⟩
    · intro x hx
      rw [mem_insert, not_or] at hx
      rw [Function.update_of_ne hx.1]; exact hf0 x hx.2
    · intro x
      by_cases h : x = a
      · subst h; rw [Function.update_self]; exact min_le_left _ _
      · rw [Function.update_of_ne h]; exact hfC x
    · rw [sum_update_of_mem (mem_univ a), sdiff_singleton_eq_erase]
      have e := add_sum_erase univ f (mem_univ a)
      rw [hf0 a ha, zero_add] at e
      rw [e, hfS]; have := min_le_right C S; omega

/-- The support of a spread is at most its total. -/
lemma card_pos_le_sum {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℕ) :
    (univ.filter fun x => f x ≠ 0).card ≤ ∑ x, f x := by
  calc (univ.filter fun x => f x ≠ 0).card = ∑ x ∈ univ.filter (fun x => f x ≠ 0), 1 := by simp
    _ ≤ ∑ x ∈ univ.filter (fun x => f x ≠ 0), f x :=
        sum_le_sum fun x hx => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hx).2
    _ ≤ ∑ x, f x := sum_le_sum_of_subset (filter_subset _ _)

/-! ## Tags of correction units -/

/-- The forward and backward tags of a unit on axis `j`; `σ` says which
order. -/
def pairTags (z : Cube m) (j : Fin m) (σ : Bool) : Cube m × Cube m :=
  if σ then (z, flip j z) else (flip j z, z)

lemma pairTags_eff (z : Cube m) (j : Fin m) (σ : Bool) (k : Option (Fin m)) :
    unitMom (pairTags z j σ).1 k - unitMom (pairTags z j σ).2 k =
      if k = some j then (if σ then 2 * zsgn (z j) else -(2 * zsgn (z j))) else 0 := by
  unfold pairTags
  cases σ
  · simp only [Bool.false_eq_true, if_false]
    have := unitMom_sub_flip z j k
    split_ifs at this ⊢ <;> linarith
  · simp only [if_true]; exact unitMom_sub_flip z j k

lemma pairTags_mem (z : Cube m) (j : Fin m) (σ : Bool) :
    ((pairTags z j σ).1 = z ∨ ∃ i, (pairTags z j σ).1 = flip i z) ∧
      ((pairTags z j σ).2 = z ∨ ∃ i, (pairTags z j σ).2 = flip i z) := by
  unfold pairTags
  cases σ
  · exact ⟨Or.inr ⟨j, rfl⟩, Or.inl rfl⟩
  · exact ⟨Or.inl rfl, Or.inr ⟨j, rfl⟩⟩

/-- The tags of a correction unit from a source with marked axis `mk s` and
deficit `δ s`. -/
def selTags (z : Cube m) (mk : Cube d → Option (Fin m)) (δ : Cube d → ℤ) (s : Cube d) :
    Cube m × Cube m :=
  match mk s with
  | none => (z, z)
  | some j => pairTags z j (decide (0 < δ s ↔ z j = true))

lemma selTags_mem (z : Cube m) (mk : Cube d → Option (Fin m)) (δ : Cube d → ℤ) (s : Cube d) :
    ((selTags z mk δ s).1 = z ∨ ∃ i, (selTags z mk δ s).1 = flip i z) ∧
      ((selTags z mk δ s).2 = z ∨ ∃ i, (selTags z mk δ s).2 = flip i z) := by
  unfold selTags
  cases mk s with
  | none => exact ⟨Or.inl rfl, Or.inl rfl⟩
  | some j => exact pairTags_mem z j _

/-- The unit effect of the selected tags. -/
abbrev selEff (z : Cube m) (mk : Cube d → Option (Fin m)) (δ : Cube d → ℤ) :=
  unitEff (fun s => (selTags z mk δ s).1) (fun s => (selTags z mk δ s).2)

lemma selEff_eq (z : Cube m) (mk : Cube d → Option (Fin m)) (δ : Cube d → ℤ) (s : Cube d)
    (k : Option (Fin m)) :
    selEff z mk δ s k = match mk s with
      | none => 0
      | some j => if k = some j then
          (if decide (0 < δ s ↔ z j = true) then 2 * zsgn (z j) else -(2 * zsgn (z j))) else 0 := by
  unfold selEff unitEff selTags
  rcases h : mk s with _ | j
  · simp only [h, sub_self]
  · simp only [h]; exact pairTags_eff z j _ k

lemma selEff_none (z : Cube m) (mk : Cube d → Option (Fin m)) (δ : Cube d → ℤ) (s : Cube d) :
    selEff z mk δ s none = 0 := by
  rw [selEff_eq]; cases mk s <;> simp

lemma selEff_other (z : Cube m) (mk : Cube d → Option (Fin m)) (δ : Cube d → ℤ) (s : Cube d)
    {j : Fin m} (h : mk s ≠ some j) : selEff z mk δ s (some j) = 0 := by
  rw [selEff_eq]
  cases hs : mk s with
  | none => rfl
  | some j' =>
    rw [hs] at h
    have : (some j : Option (Fin m)) ≠ some j' := fun e => h (e ▸ rfl)
    simp only [this, if_false]

lemma selEff_axis (z : Cube m) (mk : Cube d → Option (Fin m)) (δ : Cube d → ℤ) (s : Cube d)
    {j : Fin m} (h : mk s = some j) :
    ((δ s).natAbs : ℤ) * selEff z mk δ s (some j) = -2 * δ s := by
  rw [selEff_eq, h]
  simp only [if_true]
  rcases lt_trichotomy (δ s) 0 with hn | h0 | hp
  · have : ((δ s).natAbs : ℤ) = - δ s := by omega
    have hp : ¬ 0 < δ s := by omega
    rw [this]
    cases hz : z j <;> simp [hz, zsgn, hp] <;> ring
  · rw [h0]; simp
  · have : ((δ s).natAbs : ℤ) = δ s := by omega
    rw [this]
    cases hz : z j <;> simp [hz, zsgn, hp] <;> ring

/-! ## Residual moments after the base flow -/

/-- The residual moments after the base flow at tag `z`. -/
def resid (mo : Cube d → Option (Fin m) → ℤ) (z : Cube m) (x : Cube d) (i : Fin m) : ℤ :=
  mo x (some i) - mo x none * zsgn (z i)

lemma resid_even {mo : Cube d → Option (Fin m) → ℤ} {n : Cube d → ℕ}
    (hev : ∀ x k, Even (mo x k + n x)) (z : Cube m) (x : Cube d) (i : Fin m) :
    Even (resid mo z x i) := by
  unfold resid
  obtain ⟨a, ha⟩ := hev x (some i)
  obtain ⟨b, hb⟩ := hev x none
  cases hz : z i
  · simp only [zsgn, Bool.false_eq_true, if_false, mul_one]; exact ⟨a - b, by linarith⟩
  · simp only [zsgn, if_true, mul_neg, mul_one, sub_neg_eq_add]
    exact ⟨a + b - n x, by linarith⟩

lemma resid_abs {mo : Cube d → Option (Fin m) → ℤ} {n : Cube d → ℕ}
    (hmo : ∀ x k, |mo x k| ≤ n x) (z : Cube m) (x : Cube d) (i : Fin m) :
    |resid mo z x i| ≤ 2 * n x := by
  unfold resid
  have h1 := hmo x (some i); have h2 := hmo x none
  have hz : |zsgn (z i)| = 1 := by cases z i <;> simp [zsgn]
  calc |mo x (some i) - mo x none * zsgn (z i)| ≤ |mo x (some i)| + |mo x none * zsgn (z i)| :=
        abs_sub _ _
    _ = |mo x (some i)| + |mo x none| := by rw [abs_mul, hz, mul_one]
    _ ≤ 2 * n x := by linarith

lemma resid_sum {mo : Cube d → Option (Fin m) → ℤ} (hsum : ∀ k, ∑ x, mo x k = 0) (z : Cube m)
    (i : Fin m) : ∑ x, resid mo z x i = 0 := by
  unfold resid; rw [sum_sub_distrib, ← sum_mul, hsum, hsum]; ring

lemma resid_zero {mo : Cube d → Option (Fin m) → ℤ} {n : Cube d → ℕ}
    (hmo : ∀ x k, |mo x k| ≤ n x) {x : Cube d} (hx : n x = 0) (z : Cube m) (i : Fin m) :
    resid mo z x i = 0 := by
  have := resid_abs hmo z x i; rw [hx] at this; simpa using this

/-- The marked deficit of a row: half its residual on the marked axis. -/
def deficit (mo : Cube d → Option (Fin m) → ℤ) (z : Cube m) (mk : Cube d → Option (Fin m))
    (x : Cube d) : ℤ :=
  match mk x with
  | none => 0
  | some j => resid mo z x j / 2

lemma deficit_two {mo : Cube d → Option (Fin m) → ℤ} {n : Cube d → ℕ}
    (hev : ∀ x k, Even (mo x k + n x)) (z : Cube m) (mk : Cube d → Option (Fin m)) {x : Cube d}
    {j : Fin m} (h : mk x = some j) : 2 * deficit mo z mk x = resid mo z x j := by
  unfold deficit; simp only [h]
  obtain ⟨a, ha⟩ := resid_even hev z x j
  rw [ha]; omega

lemma deficit_abs {mo : Cube d → Option (Fin m) → ℤ} {n : Cube d → ℕ}
    (hmo : ∀ x k, |mo x k| ≤ n x) (z : Cube m) (mk : Cube d → Option (Fin m)) (x : Cube d) :
    |deficit mo z mk x| ≤ n x := by
  unfold deficit
  rcases h : mk x with _ | j
  · simp only [h]; simp
  · simp only [h]
    have := resid_abs hmo z x j
    rw [abs_le] at this ⊢; constructor <;> omega

end X1362
