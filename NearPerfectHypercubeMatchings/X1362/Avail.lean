import X1362.ClockCorrect

/-!
# Rows with an available rung

`X1362-proof.md` l. 3582–3620 (exact correction of the other inner phases).
A row outside the erasure lacks an available rung of axis `i` and sign `s`
only if all `2^{m-1}` labels of that sign in the row are paired along `i`.
So the rows outside `U` without an available rung number at most
`2^{1-m}` times the number of labels of sign `s` paired along `i`
(**`avail_count`**).
-/

namespace X1362

open Finset

variable {d m : ℕ}

open Classical in
lemma card_moment_sign (hm : 2 ≤ m) (x : Cube d) (i : Fin m) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    2 * (univ.filter fun w : Cube m => moment x w (some i) = s).card = 2 ^ m := by
  -- a flip at another coordinate exchanges the two signs
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
  have hk : (some i : Option (Fin m)) ≠ some j := fun e => hj (Option.some_injective _ e).symm
  have hsw : (univ.filter fun w : Cube m => moment x w (some i) = s).card =
      (univ.filter fun w : Cube m => moment x w (some i) = -s).card := by
    apply card_bij (fun w _ => flip j w)
    · intro w hw
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [moment_flip_inner x w hk, (Finset.mem_filter.mp hw).2]
    · intro a _ b _ h; exact flip_injective j h
    · intro w hw
      refine ⟨flip j w, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, flip_flip j w⟩
      rw [moment_flip_inner x w hk, (Finset.mem_filter.mp hw).2, neg_neg]
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Cube m)))
    (fun w => moment x w (some i) = s)
  have hnot : (univ.filter fun w : Cube m => ¬ moment x w (some i) = s) =
      univ.filter fun w : Cube m => moment x w (some i) = -s := by
    ext w; simp only [Finset.mem_filter, mem_univ, true_and]
    rcases moment_cases x w (some i) with h | h <;> rcases hs with rfl | rfl <;> simp [h]
  rw [hnot, ← hsw, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
  omega

open Classical in
/-- **Rows with an available rung.** -/
theorem avail_count (hm : 2 ≤ m) (P : SimpleGraph (Cube d × Cube m)) (U : Finset (Cube d)) (i : Fin m)
    {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (2 : ℝ) ^ d ≤ (rowsAvail P U i s).card + U.card +
      2 / 2 ^ m * (univ.filter fun q : Cube d × Cube m =>
        moment q.1 q.2 (some i) = s ∧ P.Adj q (q.1, flip i q.2)).card := by
  set Bad := univ.filter fun x : Cube d => x ∉ U ∧ x ∉ rowsAvail P U i s
  set Q := univ.filter fun q : Cube d × Cube m => moment q.1 q.2 (some i) = s ∧ P.Adj q (q.1, flip i q.2)
  have hcov : (univ : Finset (Cube d)) ⊆ rowsAvail P U i s ∪ U ∪ Bad := by
    intro x _
    by_cases h1 : x ∈ rowsAvail P U i s
    · exact mem_union_left _ (mem_union_left _ h1)
    · by_cases h2 : x ∈ U
      · exact mem_union_left _ (mem_union_right _ h2)
      · exact mem_union_right _ (Finset.mem_filter.mpr ⟨mem_univ _, h2, h1⟩)
  have hc1 : 2 ^ d ≤ (rowsAvail P U i s).card + U.card + Bad.card := by
    have := card_le_card hcov
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
    exact this.trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  -- every bad row contributes `2^{m-1}` labels to `Q`
  have hbad : Bad.card * 2 ^ m ≤ 2 * Q.card := by
    have hsub : (Bad ×ˢ (univ : Finset (Cube m))).filter (fun q => moment q.1 q.2 (some i) = s) ⊆ Q := by
      intro q hq
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hx, -⟩ := mem_product.mp hq1
      obtain ⟨-, hxU, hxA⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨mem_univ _, hq2, ?_⟩
      by_contra hP
      apply hxA
      exact Finset.mem_filter.mpr ⟨mem_univ _, hxU, q.2, hq2, hP⟩
    have hcount : ((Bad ×ˢ (univ : Finset (Cube m))).filter (fun q => moment q.1 q.2 (some i) = s)).card =
        ∑ x ∈ Bad, (univ.filter fun w : Cube m => moment x w (some i) = s).card := by
      rw [card_filter, sum_product]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    have := card_le_card hsub
    have hrow : ∀ x ∈ Bad, 2 * (univ.filter fun w : Cube m => moment x w (some i) = s).card = 2 ^ m :=
      fun x _ => card_moment_sign hm x i hs
    have : 2 * ∑ x ∈ Bad, (univ.filter fun w : Cube m => moment x w (some i) = s).card = Bad.card * 2 ^ m := by
      rw [mul_sum, sum_congr rfl hrow, sum_const, smul_eq_mul]
    omega
  have hpos : (0 : ℝ) < 2 ^ m := by positivity
  have h1 : (2 : ℝ) ^ d ≤ (rowsAvail P U i s).card + U.card + Bad.card := by exact_mod_cast hc1
  have h2 : (Bad.card : ℝ) ≤ 2 / 2 ^ m * Q.card := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    have : (Bad.card : ℝ) * 2 ^ m ≤ 2 * Q.card := by exact_mod_cast hbad
    linarith
  linarith

end X1362
