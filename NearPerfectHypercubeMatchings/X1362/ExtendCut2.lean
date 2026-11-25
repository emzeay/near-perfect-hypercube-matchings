import X1362.ExtendCut1

/-!
# Extending a nonreserve cut, part 2: the decomposition of the variation

The total variation of the extension `p = extF F f` splits by the flags of
the two ends. Edges between unflagged addresses give the base variation.
An edge from a flagged centre to an unflagged neighbour is bounded by
comparisons of two unflagged neighbours of the centre. An edge between two
flagged centres is bounded by comparisons at both centres plus aligned
translated edges through the common unflagged directions.
-/

namespace X1362

open Finset

variable {D : ℕ}

/-- Total variation (edges counted in both directions). -/
noncomputable def tvar (g : Cube D → ℝ) : ℝ := ∑ b, ∑ i : Fin D, |g b - g (flip i b)|

open Classical in
/-- Variation over unflagged edges (both directions). -/
noncomputable def nvar (F : Finset (Cube D)) (f : Cube D → ℝ) : ℝ :=
  ∑ b ∈ Fᶜ, ∑ i ∈ freeD F b, |f b - f (flip i b)|

open Classical in
/-- The flagged directions at `b`. -/
noncomputable def flagD (F : Finset (Cube D)) (b : Cube D) : Finset (Fin D) :=
  univ.filter fun i => flip i b ∈ F

/-- The common unflagged directions of `b` and `flip i b`, other than `i`. -/
noncomputable def comD (F : Finset (Cube D)) (b : Cube D) (i : Fin D) : Finset (Fin D) :=
  (freeD F b ∩ freeD F (flip i b)).erase i

lemma flip_comm' {n : ℕ} (i j : Fin n) (x : Cube n) : flip i (flip j x) = flip j (flip i x) := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; rfl
  · subst hi; rw [flip_apply_self, flip_apply_ne hj, flip_apply_ne hj, flip_apply_self]
  · subst hj; rw [flip_apply_ne hi, flip_apply_self, flip_apply_self, flip_apply_ne hi]
  · rw [flip_apply_ne hi, flip_apply_ne hj, flip_apply_ne hj, flip_apply_ne hi]

lemma comD_symm (F : Finset (Cube D)) (b : Cube D) (i : Fin D) :
    comD F (flip i b) i = comD F b i := by
  unfold comD; rw [flip_flip, inter_comm]

open Classical in
/-- The bound at a flagged centre with an unflagged neighbour. -/
lemma fa_le (F : Finset (Cube D)) (f : Cube D → ℝ) {b : Cube D} (hb : b ∈ F) {i : Fin D}
    (hi : flip i b ∉ F) (hne : (freeD F b).Nonempty) :
    |extF F f b - f (flip i b)| ≤
      (∑ j ∈ freeD F b, |f (flip j b) - f (flip i b)|) / (freeD F b).card := by
  unfold extF; rw [if_pos hb]
  exact abs_avg_sub_le _ _ _ hne

open Classical in
/-- The bound at two flagged centres. -/
lemma ff_le (F : Finset (Cube D)) (f : Cube D → ℝ) {b : Cube D} (hb : b ∈ F) {i : Fin D}
    (hi : flip i b ∈ F) (hne : (freeD F b).Nonempty) (hne' : (freeD F (flip i b)).Nonempty)
    (hC : (comD F b i).Nonempty) :
    |extF F f b - extF F f (flip i b)| ≤
      (∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)|) /
          ((freeD F b).card * (comD F b i).card) +
        (∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))|) / (comD F b i).card +
        (∑ j ∈ freeD F (flip i b), ∑ j' ∈ comD F (flip i b) i,
            |f (flip j (flip i b)) - f (flip j' (flip i b))|) /
          ((freeD F (flip i b)).card * (comD F (flip i b) i).card) := by
  unfold extF; rw [if_pos hb, if_pos hi]
  set A := freeD F b
  set A' := freeD F (flip i b)
  set C := comD F b i
  have hC' : comD F (flip i b) i = C := comD_symm F b i
  have h1 := abs_avg_sub_avg_le A C (fun j => f (flip j b)) hne hC
  have h3 := abs_avg_sub_avg_le A' C (fun j => f (flip j (flip i b))) hne' hC
  have h2 : |(∑ j ∈ C, f (flip j b)) / C.card - (∑ j ∈ C, f (flip j (flip i b))) / C.card| ≤
      (∑ j ∈ C, |f (flip j b) - f (flip i (flip j b))|) / C.card := by
    have hC0 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hC0]
    apply div_le_div_of_nonneg_right _ hC0.le
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply sum_congr rfl; intro j _; rw [flip_comm' j i]
  rw [hC']
  calc |(∑ j ∈ A, f (flip j b)) / A.card - (∑ j ∈ A', f (flip j (flip i b))) / A'.card|
      ≤ |(∑ j ∈ A, f (flip j b)) / A.card - (∑ j ∈ C, f (flip j b)) / C.card| +
        |(∑ j ∈ C, f (flip j b)) / C.card - (∑ j ∈ C, f (flip j (flip i b))) / C.card| +
        |(∑ j ∈ C, f (flip j (flip i b))) / C.card - (∑ j ∈ A', f (flip j (flip i b))) / A'.card| := by
        have := abs_sub_le ((∑ j ∈ A, f (flip j b)) / A.card) ((∑ j ∈ C, f (flip j b)) / C.card)
          ((∑ j ∈ A', f (flip j (flip i b))) / A'.card)
        have := abs_sub_le ((∑ j ∈ C, f (flip j b)) / C.card) ((∑ j ∈ C, f (flip j (flip i b))) / C.card)
          ((∑ j ∈ A', f (flip j (flip i b))) / A'.card)
        linarith
    _ ≤ _ := by
        rw [abs_sub_comm ((∑ j ∈ C, f (flip j (flip i b))) / C.card)]
        exact add_le_add (add_le_add h1 h2) h3

/-- Reindexing a double sum by the flips. -/
lemma sum_flip_reindex (Q : Cube D → Fin D → Prop) [∀ b i, Decidable (Q b i)] (g : Cube D → Fin D → ℝ) :
    ∑ b, ∑ i ∈ univ.filter (Q b), g b i =
      ∑ b, ∑ i ∈ univ.filter (fun i => Q (flip i b) i), g (flip i b) i := by
  simp_rw [sum_filter]
  rw [sum_comm, sum_comm (f := fun b i => if Q (flip i b) i then g (flip i b) i else 0)]
  apply sum_congr rfl; intro i _
  exact Fintype.sum_equiv (flipEquiv i) _ _ (fun b => by simp [flipEquiv, flip_flip])

open Classical in
/-- **The decomposition of the variation.** -/
theorem tvar_extF_le (F : Finset (Cube D)) (f : Cube D → ℝ)
    (hne : ∀ b, (freeD F b).Nonempty) (hC : ∀ b i, (comD F b i).Nonempty) :
    tvar (extF F f) ≤ nvar F f +
      2 * ∑ b ∈ F, ∑ i ∈ freeD F b,
        (∑ j ∈ freeD F b, |f (flip j b) - f (flip i b)|) / (freeD F b).card +
      ∑ b ∈ F, ∑ i ∈ flagD F b,
        (2 * ((∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)|) /
          ((freeD F b).card * (comD F b i).card)) +
         (∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))|) / (comD F b i).card) := by
  set p := extF F f
  have hsplit : tvar p = ∑ b, ∑ i ∈ univ.filter (fun i => b ∉ F ∧ flip i b ∉ F), |p b - p (flip i b)| +
      ∑ b, ∑ i ∈ univ.filter (fun i => b ∉ F ∧ flip i b ∈ F), |p b - p (flip i b)| +
      ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∉ F), |p b - p (flip i b)| +
      ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∈ F), |p b - p (flip i b)| := by
    unfold tvar
    simp_rw [sum_filter]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro b _
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    by_cases h1 : b ∈ F <;> by_cases h2 : flip i b ∈ F <;> simp [h1, h2]
  have e1 : ∑ b, ∑ i ∈ univ.filter (fun i => b ∉ F ∧ flip i b ∉ F), |p b - p (flip i b)| = nvar F f := by
    unfold nvar
    rw [← sum_filter_add_sum_filter_not univ (fun b => b ∈ F)]
    rw [sum_eq_zero (s := univ.filter fun b => b ∈ F) (fun b hb => by
      apply sum_eq_zero; intro i hi; exact absurd (mem_filter.mp hb).2 (mem_filter.mp hi).2.1)]
    rw [zero_add]
    have : (univ.filter fun b : Cube D => ¬ b ∈ F) = Fᶜ := by ext b; simp
    rw [this]
    apply sum_congr rfl; intro b hb
    have hbF : b ∉ F := mem_compl.mp hb
    have : (univ.filter fun i => b ∉ F ∧ flip i b ∉ F) = freeD F b := by
      ext i; simp [mem_freeD, hbF]
    rw [this]
    apply sum_congr rfl; intro i hi
    have hiF := mem_freeD.mp hi
    simp only [p, extF, if_neg hbF, if_neg hiF]
  have e2 : ∑ b, ∑ i ∈ univ.filter (fun i => b ∉ F ∧ flip i b ∈ F), |p b - p (flip i b)| =
      ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∉ F), |p b - p (flip i b)| := by
    have h := sum_flip_reindex (fun b i => b ∉ F ∧ flip i b ∈ F) (fun b i => |p b - p (flip i b)|)
    rw [h]
    apply sum_congr rfl; intro b _
    rw [show (univ.filter fun i => flip i b ∉ F ∧ flip i (flip i b) ∈ F) =
      univ.filter fun i => b ∈ F ∧ flip i b ∉ F by ext i; simp [flip_flip, and_comm]]
    apply sum_congr rfl; intro i _
    rw [flip_flip, abs_sub_comm]
  -- the flagged centres
  have hfa : ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∉ F), |p b - p (flip i b)| ≤
      ∑ b ∈ F, ∑ i ∈ freeD F b, (∑ j ∈ freeD F b, |f (flip j b) - f (flip i b)|) / (freeD F b).card := by
    rw [← sum_filter_add_sum_filter_not univ (fun b => b ∈ F)]
    rw [sum_eq_zero (s := univ.filter fun b => ¬ b ∈ F) (fun b hb => by
      apply sum_eq_zero; intro i hi; exact absurd (mem_filter.mp hi).2.1 (mem_filter.mp hb).2)]
    rw [add_zero, show (univ.filter fun b : Cube D => b ∈ F) = F by ext b; simp]
    apply sum_le_sum; intro b hb
    rw [show (univ.filter fun i => b ∈ F ∧ flip i b ∉ F) = freeD F b by ext i; simp [mem_freeD, hb]]
    apply sum_le_sum; intro i hi
    have hiF := mem_freeD.mp hi
    have := fa_le F f hb hiF (hne b)
    simp only [p, extF, if_neg hiF] at this ⊢
    exact this
  have hff : ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∈ F), |p b - p (flip i b)| ≤
      ∑ b ∈ F, ∑ i ∈ flagD F b,
        (2 * ((∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)|) /
          ((freeD F b).card * (comD F b i).card)) +
         (∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))|) / (comD F b i).card) := by
    set T1 : Cube D → Fin D → ℝ := fun b i =>
      (∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)|) /
        ((freeD F b).card * (comD F b i).card)
    set T2 : Cube D → Fin D → ℝ := fun b i =>
      (∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))|) / (comD F b i).card
    have hpt : ∀ b, ∀ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∈ F),
        |p b - p (flip i b)| ≤ T1 b i + T2 b i + T1 (flip i b) i := by
      intro b i hi
      obtain ⟨hb, hib⟩ := (mem_filter.mp hi).2
      exact ff_le F f hb hib (hne b) (hne _) (hC b i)
    have hre : ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∈ F), T1 (flip i b) i =
        ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∈ F), T1 b i := by
      have h := sum_flip_reindex (fun b i => b ∈ F ∧ flip i b ∈ F) (fun b i => T1 b i)
      rw [h]
      apply sum_congr rfl; intro b _
      rw [show (univ.filter fun i => flip i b ∈ F ∧ flip i (flip i b) ∈ F) =
        univ.filter fun i => b ∈ F ∧ flip i b ∈ F by ext i; simp [flip_flip, and_comm]]
    calc ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∈ F), |p b - p (flip i b)|
        ≤ ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∈ F), (T1 b i + T2 b i + T1 (flip i b) i) :=
          sum_le_sum fun b _ => sum_le_sum fun i hi => hpt b i hi
      _ = ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∈ F), (2 * T1 b i + T2 b i) := by
          simp_rw [sum_add_distrib]; rw [hre]
          rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
          apply sum_congr rfl; intro b _
          rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
          apply sum_congr rfl; intro i _; ring
      _ = _ := by
          rw [← sum_filter_add_sum_filter_not univ (fun b => b ∈ F)]
          rw [sum_eq_zero (s := univ.filter fun b => ¬ b ∈ F) (fun b hb => by
            apply sum_eq_zero; intro i hi; exact absurd (mem_filter.mp hi).2.1 (mem_filter.mp hb).2)]
          rw [add_zero, show (univ.filter fun b : Cube D => b ∈ F) = F by ext b; simp]
          apply sum_congr rfl; intro b hb
          rw [show (univ.filter fun i => b ∈ F ∧ flip i b ∈ F) = flagD F b by
            ext i; simp [flagD, hb]]
  rw [hsplit, e1, e2]
  linarith

end X1362
