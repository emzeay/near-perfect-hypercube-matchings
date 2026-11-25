import X1362.GuardDesignate

/-!
# Moments of rows of the box

Componentwise forms of `phaseBal_iff_moment`, and the passage from phase
balance of `A ⊆ Q_d □ Q_m` (read in `Q_{d+m}`) to vanishing total row
moments.
-/

namespace X1362

open Finset

variable {d m : ℕ}

lemma psgn_ne_zero {k : ℕ} (w : Cube k) : psgn w ≠ 0 := by
  rcases psgn_cases w with h | h <;> rw [h] <;> norm_num

lemma rowMoment_none_iff (x : Cube d) (D : Finset (Cube m)) : rowMoment x D none = 0 ↔
    (D.filter fun w => IsEven w).card = (D.filter fun w => ¬ IsEven w).card := by
  classical
  unfold rowMoment moment
  rw [← mul_sum, mul_eq_zero, or_iff_right (psgn_ne_zero x),
    sum_sign_eq_zero_iff D psgn psgn_cases]
  simp_rw [psgn_eq_one_iff]

lemma rowMoment_some_iff (x : Cube d) (D : Finset (Cube m)) (j : Fin m) :
    rowMoment x D (some j) = 0 ↔
      (D.filter fun w => inPhase j true w).card = (D.filter fun w => inPhase j false w).card := by
  classical
  unfold rowMoment moment
  simp_rw [mul_assoc]
  rw [← mul_sum, mul_eq_zero, or_iff_right (psgn_ne_zero x)]
  simp_rw [← psgn_update_false]
  rw [sum_sign_eq_zero_iff D (fun w => psgn (Function.update w j false)) (fun w => psgn_cases _)]
  simp only [psgn_eq_one_iff, inPhase, outEven, Bool.false_eq_true, iff_false, iff_true]

/-- **Zero parity and axis moments give nonnegative reserves on that axis.** -/
lemma reserveOK_of_moments {x : Cube d} {D : Finset (Cube m)} {j : Fin m}
    (h0 : rowMoment x D none = 0) (hj : rowMoment x D (some j) = 0) (e : Bool) : ReserveOK D j e := by
  classical
  have hp := (rowMoment_none_iff x D).mp h0
  have hq := (rowMoment_some_iff x D j).mp hj
  have s1 := card_filter_add_card_filter_not (s := D) (fun w => IsEven w)
  have s2 := card_filter_add_card_filter_not (s := D) (fun w => inPhase j true w)
  have e2 : (D.filter fun w => ¬ inPhase j true w) = D.filter fun w => inPhase j false w := by
    congr 1; ext w; unfold inPhase; simp
  rw [e2] at s2
  unfold ReserveOK
  cases e
  · show (D.filter fun w => IsEven w).card ≤ (D.filter fun w => inPhase j false w).card; omega
  · show (D.filter fun w => IsEven w).card ≤ (D.filter fun w => inPhase j true w).card; omega

lemma abs_rowMoment_le (x : Cube d) (D : Finset (Cube m)) (k : Option (Fin m)) :
    |rowMoment x D k| ≤ D.card := by
  unfold rowMoment
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ w ∈ D, |moment x w k| ≤ 1 := by
    intro w _
    have hz : ∀ b, |zsgn b| = 1 := fun b => by cases b <;> simp [zsgn]
    have hp : ∀ {n} (u : Cube n), |psgn u| = 1 := fun u => by
      rcases psgn_cases u with h | h <;> rw [h] <;> simp
    cases k <;> simp [moment, abs_mul, hp, hz]
  calc ∑ w ∈ D, |moment x w k| ≤ ∑ _w ∈ D, (1 : ℤ) := sum_le_sum this
    _ = D.card := by simp

lemma even_rowMoment_add (x : Cube d) (D : Finset (Cube m)) (k : Option (Fin m)) :
    Even (rowMoment x D k + D.card) := by
  classical
  unfold rowMoment
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    have hpm : moment x a k = 1 ∨ moment x a k = -1 := by
      have hz : ∀ b, zsgn b = 1 ∨ zsgn b = -1 := fun b => by cases b <;> simp [zsgn]
      cases k with
      | none => rcases psgn_cases x with h | h <;> rcases psgn_cases a with h' | h' <;> simp [moment, h, h']
      | some i =>
        rcases psgn_cases x with h | h <;> rcases psgn_cases a with h' | h' <;>
          rcases hz (a i) with h'' | h'' <;> simp [moment, h, h', h'']
    obtain ⟨t, ht⟩ := ih
    rcases hpm with h | h
    · exact ⟨t + 1, by push_cast; rw [h]; linarith⟩
    · exact ⟨t, by push_cast; rw [h]; linarith⟩

/-! ## The rows of a box set -/

/-- The deleted labels of row `x`. -/
def rowSet (A : Finset (Cube d × Cube m)) (x : Cube d) : Finset (Cube m) := by
  classical exact univ.filter fun w => (x, w) ∈ A

lemma mem_rowSet {A : Finset (Cube d × Cube m)} {x : Cube d} {w : Cube m} :
    w ∈ rowSet A x ↔ (x, w) ∈ A := by
  classical simp [rowSet]

lemma liveSet_rowSet (A : Finset (Cube d × Cube m)) : liveSet (rowSet A) univ = univ \ A := by
  ext p
  rw [mem_liveSet, mem_sdiff, mem_rowSet]
  simp

lemma card_rowSet (A : Finset (Cube d × Cube m)) (x : Cube d) :
    (rowSet A x).card = (A.filter fun p => p.1 = x).card := by
  classical
  rw [← card_map (rowEmb x)]
  congr 1; ext ⟨y, w⟩
  simp only [mem_map, mem_rowSet, mem_filter, rowEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w', hw', he⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨hw', rfl⟩
  · rintro ⟨hA, rfl⟩; exact ⟨w, hA, rfl⟩

lemma psgn_boxSplit_symm (x : Cube d) (w : Cube m) :
    psgn (boxSplit.symm (x, w) : Cube (d + m)) = psgn x * psgn w := by
  unfold psgn
  rw [Fin.prod_univ_add]
  congr 1
  · apply prod_congr rfl; intro i _
    have := boxSplit_fst (boxSplit.symm (x, w) : Cube (d + m)) i
    rw [Equiv.apply_symm_apply] at this; rw [← this]
  · apply prod_congr rfl; intro i _
    have := boxSplit_snd (boxSplit.symm (x, w) : Cube (d + m)) i
    rw [Equiv.apply_symm_apply] at this; rw [← this]

lemma boxSplit_symm_natAdd (x : Cube d) (w : Cube m) (i : Fin m) :
    (boxSplit.symm (x, w) : Cube (d + m)) (Fin.natAdd d i) = w i := by
  have := boxSplit_snd (boxSplit.symm (x, w) : Cube (d + m)) i
  rw [Equiv.apply_symm_apply] at this; exact this.symm

/-- **Total row moments of a phase-balanced box set vanish.** -/
theorem sum_rowMoment_eq_zero {A : Finset (Cube d × Cube m)} (hbal : PhaseBalBox A)
    (k : Option (Fin m)) : ∑ x, rowMoment x (rowSet A x) k = 0 := by
  classical
  have hglob := (phaseBal_iff_moment (fun i : Fin 0 => i.elim0) (A.map boxSplit.symm.toEmbedding)).mp hbal
  have hx0 : psgn (fun i : Fin 0 => i.elim0) = 1 := by simp [psgn]
  -- the sum over rows is the sum over `A`
  have hfib : ∀ f : Cube d → Cube m → ℤ, ∑ x, ∑ w ∈ rowSet A x, f x w = ∑ p ∈ A, f p.1 p.2 := by
    intro f
    simp only [rowSet, sum_filter]
    rw [← Fintype.sum_prod_type' (fun x w => if (x, w) ∈ A then f x w else 0)]
    rw [← sum_filter]; congr 1; ext p; simp
  unfold rowMoment
  rw [hfib]
  cases k with
  | none =>
    have h := hglob none
    unfold rowMoment at h
    rw [sum_map] at h
    simp only [Equiv.toEmbedding_apply, moment, hx0, one_mul] at h
    simp only [moment]
    rw [← h]; apply sum_congr rfl; intro p _
    rw [psgn_boxSplit_symm]
  | some i =>
    have h := hglob (some (Fin.natAdd d i))
    unfold rowMoment at h
    rw [sum_map] at h
    simp only [Equiv.toEmbedding_apply, moment, hx0, one_mul] at h
    simp only [moment]
    rw [← h]; apply sum_congr rfl; intro p _
    rw [psgn_boxSplit_symm, boxSplit_symm_natAdd]

end X1362
