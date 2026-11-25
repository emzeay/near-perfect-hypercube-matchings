import X1362.ExtendCut3

/-!
# Extending a nonreserve cut, part 4: the variation bound

**`extend_tv`**: if every address has at most `s` flagged neighbours and
`D ≥ 10 s + 10`, the extension has total variation at most
`(1 + 30 s / D)` times the variation over unflagged edges.
-/

namespace X1362

open Finset

variable {D : ℕ}

open Classical in
lemma card_freeD_add (F : Finset (Cube D)) (b : Cube D) :
    (freeD F b).card + (flagD F b).card = D := by
  unfold freeD flagD
  rw [add_comm, card_filter_add_card_filter_not]; simp

open Classical in
lemma card_comD_ge (F : Finset (Cube D)) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s) (b : Cube D)
    (i : Fin D) : D ≤ (comD F b i).card + 2 * s + 1 := by
  have hsub : (univ : Finset (Fin D)) ⊆ comD F b i ∪ ({i} ∪ (flagD F b ∪ flagD F (flip i b))) := by
    intro j _
    by_cases h1 : j = i
    · simp [h1]
    by_cases h2 : flip j b ∈ F
    · simp [flagD, h2]
    by_cases h3 : flip j (flip i b) ∈ F
    · simp [flagD, h3]
    apply mem_union_left
    simp [comD, freeD, h1, h2, h3]
  have := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at this
  have c1 := card_union_le (comD F b i) ({i} ∪ (flagD F b ∪ flagD F (flip i b)))
  have c2 := card_union_le ({i} : Finset (Fin D)) (flagD F b ∪ flagD F (flip i b))
  have c3 := card_union_le (flagD F b) (flagD F (flip i b))
  have := hs b; have := hs (flip i b)
  simp only [card_singleton] at c2
  omega

lemma comD_sub (F : Finset (Cube D)) (b : Cube D) (i : Fin D) : comD F b i ⊆ freeD F b :=
  fun j hj => (mem_inter.mp (mem_of_mem_erase hj)).1

open Classical in
/-- Aligned translated edges have fibres of size at most `s`. -/
lemma aligned_le (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s) :
    ∑ b ∈ F, ∑ i ∈ flagD F b, ∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))| ≤
      s * nvar F f := by
  rw [nvar_eq]
  set T := ((F ×ˢ univ) ×ˢ univ).filter fun t : (Cube D × Fin D) × Fin D =>
    t.1.2 ∈ flagD F t.1.1 ∧ t.2 ∈ comD F t.1.1 t.1.2
  have hT : ∑ b ∈ F, ∑ i ∈ flagD F b, ∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))| =
      ∑ t ∈ T, phiE f (flip t.2 t.1.1, t.1.2) := by
    rw [sum_filter, sum_product, sum_product]
    apply sum_congr rfl; intro b _
    rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ flagD F b)]
    rw [sum_eq_zero (s := univ.filter fun i => ¬ i ∈ flagD F b) (fun i hi => by
      apply sum_eq_zero; intro j _; rw [if_neg]; exact fun h => (mem_filter.mp hi).2 h.1)]
    rw [add_zero, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl; intro i hi
    rw [← sum_filter_add_sum_filter_not univ (fun j => j ∈ comD F b i)]
    rw [sum_eq_zero (s := univ.filter fun j => ¬ j ∈ comD F b i) (fun j hj => by
      rw [if_neg]; exact fun h => (mem_filter.mp hj).2 h.2)]
    rw [add_zero, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl; intro j hj
    rw [if_pos ⟨hi, hj⟩]; rfl
  rw [hT]
  have hphi : ∑ e ∈ uEdges F, phiE f e = ∑ e ∈ uEdges F, |f e.1 - f (flip e.2 e.1)| := rfl
  rw [← hphi]
  apply sum_le_fiber T (uEdges F) (fun t => (flip t.2 t.1.1, t.1.2)) _ (phiE f) (phiE_nonneg f) s
  · intro x _
    refine (card_le_card_of_injOn (fun t => t.2) (t := flagD F x.1) ?_ ?_).trans (hs x.1)
    · intro t ht
      obtain ⟨ht1, hte⟩ := mem_filter.mp (mem_coe.mp ht)
      have hb : t.1.1 ∈ F := (mem_product.mp (mem_product.mp (mem_filter.mp ht1).1).1).1
      rw [mem_coe, flagD_mem, ← hte]; simp only [flip_flip]; exact hb
    · intro t ht t' ht' hjj
      obtain ⟨-, hte⟩ := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨-, hte'⟩ := mem_filter.mp (mem_coe.mp ht')
      simp only at hjj
      simp only [Prod.ext_iff] at hte hte'
      have hb : t.1.1 = t'.1.1 := by
        rw [← flip_flip t.2 t.1.1, hte.1, hjj, ← hte'.1, flip_flip]
      exact Prod.ext (Prod.ext hb (hte.2.trans hte'.2.symm)) hjj
  · intro t ht
    obtain ⟨-, -, hj⟩ := mem_filter.mp ht
    have hj' := mem_erase.mp hj
    obtain ⟨h1, h2⟩ := mem_inter.mp hj'.2
    refine mem_uEdges.mpr ⟨mem_freeD.mp h1, ?_⟩
    have := mem_freeD.mp h2
    simp only; rw [flip_comm']; exact this

open Classical in
/-- **The cut extension.** -/
theorem extend_tv (F : Finset (Cube D)) (f : Cube D → ℝ) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s)
    (hD : 10 * s + 10 ≤ D) : tvar (extF F f) ≤ (1 + 30 * s / D) * nvar F f := by
  have hFr : ∀ b, (D : ℝ) - s ≤ (freeD F b).card := by
    intro b; have := card_freeD_add F b; have := hs b
    have : D ≤ (freeD F b).card + s := by omega
    have : (D : ℝ) ≤ (freeD F b).card + s := by exact_mod_cast this
    linarith
  have hCc : ∀ b i, (D : ℝ) - 2 * s - 1 ≤ (comD F b i).card := by
    intro b i; have := card_comD_ge F hs b i
    have : (D : ℝ) ≤ (comD F b i).card + 2 * s + 1 := by exact_mod_cast this
    linarith
  have hDs : (10 : ℝ) * s + 10 ≤ D := by exact_mod_cast hD
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hP1 : (0 : ℝ) < D - s := by linarith
  have hP2 : (0 : ℝ) < D - 2 * s - 1 := by linarith
  have hne : ∀ b, (freeD F b).Nonempty := fun b => card_pos.mp (by
    have := hFr b; exact_mod_cast (show (0 : ℝ) < (freeD F b).card by linarith))
  have hC : ∀ b i, (comD F b i).Nonempty := fun b i => card_pos.mp (by
    have := hCc b i; exact_mod_cast (show (0 : ℝ) < (comD F b i).card by linarith))
  have hauxne : ∀ b j j', (auxD F b j j').Nonempty := fun b j j' => card_pos.mp (by
    have := card_auxD_ge F hs b j j'; omega)
  have hnv0 : 0 ≤ nvar F f := by
    unfold nvar; exact sum_nonneg fun b _ => sum_nonneg fun i _ => abs_nonneg _
  have hR := rt_sum_le F f hs hD
  -- comparisons are bounded by routes
  set Comp : Cube D → ℝ := fun b => ∑ j ∈ freeD F b, ∑ j' ∈ freeD F b, |f (flip j b) - f (flip j' b)|
  have hComp0 : ∀ b, 0 ≤ Comp b := fun b => sum_nonneg fun j _ => sum_nonneg fun j' _ => abs_nonneg _
  have hCompR : ∑ b ∈ F, Comp b ≤ 10 * s * nvar F f :=
    (sum_le_sum fun b _ => sum_le_sum fun j _ => sum_le_sum fun j' _ =>
      abs_le_rtD F f b j j' (hauxne b j j')).trans hR
  -- the first term
  have hA : 2 * ∑ b ∈ F, ∑ i ∈ freeD F b,
      (∑ j ∈ freeD F b, |f (flip j b) - f (flip i b)|) / (freeD F b).card ≤
      2 / (D - s) * ∑ b ∈ F, Comp b := by
    rw [mul_sum, mul_sum]
    apply sum_le_sum; intro b _
    rw [← sum_div, div_eq_mul_inv, ← mul_assoc]
    have hcp : (0 : ℝ) < (freeD F b).card := by have := hFr b; linarith
    have hinv : ((freeD F b).card : ℝ)⁻¹ ≤ ((D : ℝ) - s)⁻¹ := inv_anti₀ hP1 (hFr b)
    have hsum0 : 0 ≤ ∑ i ∈ freeD F b, ∑ j ∈ freeD F b, |f (flip j b) - f (flip i b)| :=
      sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
    have hcomm : ∑ i ∈ freeD F b, ∑ j ∈ freeD F b, |f (flip j b) - f (flip i b)| = Comp b := by
      simp only [Comp]; rw [sum_comm]
    rw [hcomm]
    calc 2 * Comp b * ((freeD F b).card : ℝ)⁻¹ ≤ 2 * Comp b * ((D : ℝ) - s)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by have := hComp0 b; linarith)
      _ = 2 / (D - s) * Comp b := by field_simp
  -- the second term
  have hB : ∑ b ∈ F, ∑ i ∈ flagD F b,
      (2 * ((∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)|) /
        ((freeD F b).card * (comD F b i).card)) +
       (∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))|) / (comD F b i).card) ≤
      2 * s / ((D - s) * (D - 2 * s - 1)) * ∑ b ∈ F, Comp b + 1 / (D - 2 * s - 1) * (s * nvar F f) := by
    have hal := aligned_le F f hs
    have h1 : ∀ b ∈ F, ∀ i ∈ flagD F b,
        2 * ((∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)|) /
          ((freeD F b).card * (comD F b i).card)) ≤ 2 / ((D - s) * (D - 2 * s - 1)) * Comp b := by
      intro b _ i _
      have hcp : (0 : ℝ) < (freeD F b).card := by have := hFr b; linarith
      have hcc : (0 : ℝ) < (comD F b i).card := by have := hCc b i; linarith
      have hsub : ∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)| ≤ Comp b :=
        sum_le_sum fun j _ => sum_le_sum_of_subset_of_nonneg (comD_sub F b i) fun _ _ _ => abs_nonneg _
      have hden : (D - s) * (D - 2 * s - 1) ≤ ((freeD F b).card : ℝ) * (comD F b i).card :=
        mul_le_mul (hFr b) (hCc b i) hP2.le hcp.le
      have hnum0 : 0 ≤ ∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)| :=
        sum_nonneg fun j _ => sum_nonneg fun j' _ => abs_nonneg _
      calc 2 * ((∑ j ∈ freeD F b, ∑ j' ∈ comD F b i, |f (flip j b) - f (flip j' b)|) /
            ((freeD F b).card * (comD F b i).card))
          ≤ 2 * (Comp b / ((D - s) * (D - 2 * s - 1))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact div_le_div₀ (hComp0 b) hsub (mul_pos hP1 hP2) hden
        _ = 2 / ((D - s) * (D - 2 * s - 1)) * Comp b := by ring
    have h2 : ∀ b ∈ F, ∀ i ∈ flagD F b,
        (∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))|) / (comD F b i).card ≤
        1 / (D - 2 * s - 1) * ∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))| := by
      intro b _ i _
      have hcc : (0 : ℝ) < (comD F b i).card := by have := hCc b i; linarith
      rw [div_eq_mul_inv, mul_comm, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hP2 (hCc b i))
        (sum_nonneg fun j _ => abs_nonneg _)
    calc _ ≤ ∑ b ∈ F, ∑ i ∈ flagD F b, (2 / ((D - s) * (D - 2 * s - 1)) * Comp b +
          1 / (D - 2 * s - 1) * ∑ j ∈ comD F b i, |f (flip j b) - f (flip i (flip j b))|) :=
          sum_le_sum fun b hb => sum_le_sum fun i hi => add_le_add (h1 b hb i hi) (h2 b hb i hi)
      _ = ∑ b ∈ F, (flagD F b).card * (2 / ((D - s) * (D - 2 * s - 1)) * Comp b) +
          1 / (D - 2 * s - 1) * ∑ b ∈ F, ∑ i ∈ flagD F b, ∑ j ∈ comD F b i,
            |f (flip j b) - f (flip i (flip j b))| := by
          rw [sum_congr rfl (fun b _ => sum_add_distrib), sum_add_distrib]
          congr 1
          · apply sum_congr rfl; intro b _; rw [sum_const, nsmul_eq_mul]
          · rw [mul_sum]; apply sum_congr rfl; intro b _; rw [mul_sum]
      _ ≤ ∑ b ∈ F, s * (2 / ((D - s) * (D - 2 * s - 1)) * Comp b) +
          1 / (D - 2 * s - 1) * (s * nvar F f) := by
          apply add_le_add
          · apply sum_le_sum; intro b _
            apply mul_le_mul_of_nonneg_right _ (by have := hComp0 b; positivity)
            exact_mod_cast hs b
          · exact mul_le_mul_of_nonneg_left hal (by positivity)
      _ = _ := by
          congr 1
          rw [mul_sum]; apply sum_congr rfl; intro b _; ring
  have hT := tvar_extF_le F f hne hC
  -- numerics
  have hc1 : (2 : ℝ) / ((D : ℝ) - s) * (10 * s) ≤ 23 * s / D := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hP1 (by linarith)]; nlinarith
  have hc2 : (2 : ℝ) * s / (((D : ℝ) - s) * ((D : ℝ) - 2 * s - 1)) * (10 * s) ≤ 4 * s / D := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hP1 hP2) (by linarith)]
    have a1 : 9 * (D : ℝ) / 10 ≤ D - s := by linarith
    have a2 : 7 * (D : ℝ) / 10 ≤ D - 2 * s - 1 := by linarith
    have a3 : (s : ℝ) ≤ D / 10 := by linarith
    have a4 : (9 * (D : ℝ) / 10) * (7 * D / 10) ≤ (D - s) * (D - 2 * s - 1) :=
      mul_le_mul a1 a2 (by positivity) hP1.le
    have a5 : 5 * (s : ℝ) * D ≤ (D - s) * (D - 2 * s - 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left a5 (by positivity : (0 : ℝ) ≤ 4 * s)]
  have hc3 : (1 : ℝ) / ((D : ℝ) - 2 * s - 1) * s ≤ 2 * s / D := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ hP2 (by linarith)]; nlinarith
  have hCn : ∑ b ∈ F, Comp b ≤ 10 * s * nvar F f := hCompR
  calc tvar (extF F f) ≤ nvar F f + 2 / (D - s) * ∑ b ∈ F, Comp b +
        (2 * s / ((D - s) * (D - 2 * s - 1)) * ∑ b ∈ F, Comp b + 1 / (D - 2 * s - 1) * (s * nvar F f)) :=
        hT.trans (add_le_add (add_le_add le_rfl hA) hB)
    _ ≤ nvar F f + 2 / (D - s) * (10 * s * nvar F f) +
        (2 * s / ((D - s) * (D - 2 * s - 1)) * (10 * s * nvar F f) + 1 / (D - 2 * s - 1) * (s * nvar F f)) := by
        have p1 : (0 : ℝ) ≤ 2 / ((D : ℝ) - s) := by positivity
        have p2 : (0 : ℝ) ≤ 2 * s / (((D : ℝ) - s) * ((D : ℝ) - 2 * s - 1)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hCn p1, mul_le_mul_of_nonneg_left hCn p2]
    _ ≤ (1 + 30 * s / D) * nvar F f := by
        have e1 : 2 / (D - s) * (10 * s * nvar F f) = (2 / (D - s) * (10 * s)) * nvar F f := by ring
        have e2 : 2 * s / ((D - s) * (D - 2 * s - 1)) * (10 * s * nvar F f) =
            (2 * s / ((D - s) * (D - 2 * s - 1)) * (10 * s)) * nvar F f := by ring
        have e3 : 1 / (D - 2 * s - 1) * (s * nvar F f) = (1 / (D - 2 * s - 1) * s) * nvar F f := by ring
        rw [e1, e2, e3]
        have q1 := mul_le_mul_of_nonneg_right hc1 hnv0
        have q2 := mul_le_mul_of_nonneg_right hc2 hnv0
        have q3 := mul_le_mul_of_nonneg_right hc3 hnv0
        have : (1 + 30 * s / D) * nvar F f = nvar F f + (23 * s / D + 4 * s / D + 2 * s / D) * nvar F f +
            (s / D) * nvar F f := by ring
        have q4 : 0 ≤ (s / D) * nvar F f := by positivity
        nlinarith

end X1362
