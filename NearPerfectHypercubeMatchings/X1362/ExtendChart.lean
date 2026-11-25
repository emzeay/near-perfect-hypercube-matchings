import X1362.Coarea

/-!
# Extending a nonreserve cut on the chart

The chart is `Q_D □ Q_R` (background × rest), and the reserve consists of
the full flats over the flagged background addresses `F`. Extend `f` slice
by slice (`extF` in each `y`-slice). Background edges are bounded by
`extend_tv` in every slice; an edge inside a reserve flat compares two
averages over the same unflagged directions, so it is bounded by the
parallel unflagged edges, each used at most `s / (D - s)` times.
-/

namespace X1362

open Finset

variable {D R : ℕ}

/-- The slice-wise extension. -/
noncomputable def extC (F : Finset (Cube D)) (f : Cube D × Cube R → ℝ) (q : Cube D × Cube R) : ℝ :=
  extF F (fun b => f (b, q.2)) q.1

/-- Variation inside the flats (rest directions), both directions. -/
noncomputable def rvar (g : Cube D × Cube R → ℝ) : ℝ :=
  ∑ q : Cube D × Cube R, ∑ k : Fin R, |g q - g (q.1, flip k q.2)|

open Classical in
/-- Rest-direction variation over unflagged flats. -/
noncomputable def rvarN (F : Finset (Cube D)) (f : Cube D × Cube R → ℝ) : ℝ :=
  ∑ q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F), ∑ k : Fin R, |f q - f (q.1, flip k q.2)|

open Classical in
/-- **Edges inside the flats.** -/
theorem rvar_extC_le (F : Finset (Cube D)) (f : Cube D × Cube R → ℝ) {s : ℕ}
    (hs : ∀ b, (flagD F b).card ≤ s) (hD : 10 * s + 10 ≤ D) :
    rvar (extC F f) ≤ (1 + s / ((D : ℝ) - s)) * rvarN F f := by
  have hDs : (10 : ℝ) * s + 10 ≤ D := by exact_mod_cast hD
  have hP1 : (0 : ℝ) < D - s := by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hFr : ∀ b, (D : ℝ) - s ≤ (freeD F b).card := by
    intro b; have := card_freeD_add F b; have := hs b
    have : D ≤ (freeD F b).card + s := by omega
    have : (D : ℝ) ≤ (freeD F b).card + s := by exact_mod_cast this
    linarith
  set G : Cube D → ℝ := fun c => ∑ y : Cube R, ∑ k : Fin R, |f (c, y) - f (c, flip k y)|
  have hG0 : ∀ c, 0 ≤ G c := fun c => sum_nonneg fun y _ => sum_nonneg fun k _ => abs_nonneg _
  have hN : rvarN F f = ∑ c ∈ univ.filter (fun c : Cube D => c ∉ F), G c := by
    unfold rvarN
    rw [sum_filter, sum_filter, Fintype.sum_prod_type]
    apply sum_congr rfl; intro c _
    split_ifs <;> simp [G]
  have hR : rvar (extC F f) = ∑ b, ∑ y : Cube R, ∑ k : Fin R,
      |extF F (fun b' => f (b', y)) b - extF F (fun b' => f (b', flip k y)) b| := by
    unfold rvar extC; rw [Fintype.sum_prod_type]
  rw [hR, ← sum_filter_add_sum_filter_not univ (fun b : Cube D => b ∈ F)]
  -- unflagged flats
  have hU : ∑ b ∈ univ.filter (fun b : Cube D => ¬ b ∈ F), ∑ y : Cube R, ∑ k : Fin R,
      |extF F (fun b' => f (b', y)) b - extF F (fun b' => f (b', flip k y)) b| = rvarN F f := by
    rw [hN]
    apply sum_congr rfl; intro b hb
    have hbF := (mem_filter.mp hb).2
    simp only [G, extF, if_neg hbF]
  -- flagged flats
  have hF : ∑ b ∈ univ.filter (fun b : Cube D => b ∈ F), ∑ y : Cube R, ∑ k : Fin R,
      |extF F (fun b' => f (b', y)) b - extF F (fun b' => f (b', flip k y)) b| ≤
      s / ((D : ℝ) - s) * rvarN F f := by
    have hpt : ∀ b ∈ univ.filter (fun b : Cube D => b ∈ F), ∑ y : Cube R, ∑ k : Fin R,
        |extF F (fun b' => f (b', y)) b - extF F (fun b' => f (b', flip k y)) b| ≤
        (1 / ((D : ℝ) - s)) * ∑ i ∈ freeD F b, G (flip i b) := by
      intro b hb
      have hbF := (mem_filter.mp hb).2
      have hcp : (0 : ℝ) < (freeD F b).card := by have := hFr b; linarith
      simp only [extF, if_pos hbF]
      have : ∀ y : Cube R, ∀ k : Fin R,
          |(∑ i ∈ freeD F b, f (flip i b, y)) / (freeD F b).card -
            (∑ i ∈ freeD F b, f (flip i b, flip k y)) / (freeD F b).card| ≤
          (1 / ((D : ℝ) - s)) * ∑ i ∈ freeD F b, |f (flip i b, y) - f (flip i b, flip k y)| := by
        intro y k
        rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hcp]
        calc |∑ i ∈ freeD F b, (f (flip i b, y) - f (flip i b, flip k y))| / (freeD F b).card
            ≤ (∑ i ∈ freeD F b, |f (flip i b, y) - f (flip i b, flip k y)|) / (freeD F b).card :=
              div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hcp.le
          _ ≤ (∑ i ∈ freeD F b, |f (flip i b, y) - f (flip i b, flip k y)|) / ((D : ℝ) - s) :=
              div_le_div_of_nonneg_left (sum_nonneg fun i _ => abs_nonneg _) hP1 (hFr b)
          _ = _ := by ring
      calc ∑ y : Cube R, ∑ k : Fin R,
            |(∑ i ∈ freeD F b, f (flip i b, y)) / (freeD F b).card -
              (∑ i ∈ freeD F b, f (flip i b, flip k y)) / (freeD F b).card|
          ≤ ∑ y : Cube R, ∑ k : Fin R,
            (1 / ((D : ℝ) - s)) * ∑ i ∈ freeD F b, |f (flip i b, y) - f (flip i b, flip k y)| :=
            sum_le_sum fun y _ => sum_le_sum fun k _ => this y k
        _ = (1 / ((D : ℝ) - s)) * ∑ i ∈ freeD F b, G (flip i b) := by
            simp only [G]
            simp_rw [mul_sum]
            rw [sum_congr rfl (fun y _ => sum_comm), sum_comm]
    refine (sum_le_sum hpt).trans ?_
    rw [← mul_sum]
    -- reindex the flagged centres onto their unflagged neighbours
    have hre : ∑ b ∈ univ.filter (fun b : Cube D => b ∈ F), ∑ i ∈ freeD F b, G (flip i b) =
        ∑ c ∈ univ.filter (fun c : Cube D => c ∉ F), (flagD F c).card * G c := by
      have h1 : ∑ b ∈ univ.filter (fun b : Cube D => b ∈ F), ∑ i ∈ freeD F b, G (flip i b) =
          ∑ b, ∑ i ∈ univ.filter (fun i => b ∈ F ∧ flip i b ∉ F), G (flip i b) := by
        rw [sum_filter]; apply sum_congr rfl; intro b _
        split_ifs with hb
        · unfold freeD; congr 1; ext i; simp [hb]
        · symm; apply sum_eq_zero; intro i hi; exact absurd (mem_filter.mp hi).2.1 hb
      have h2 := sum_flip_reindex (fun b i => b ∈ F ∧ flip i b ∉ F) (fun b i => G (flip i b))
      rw [h1, h2]
      rw [← sum_filter_add_sum_filter_not univ (fun c : Cube D => c ∉ F)]
      rw [sum_eq_zero (s := univ.filter fun c : Cube D => ¬ c ∉ F) (fun c hc => by
        apply sum_eq_zero; intro i hi
        exact absurd (by simpa [flip_flip] using (mem_filter.mp hi).2.2) (mem_filter.mp hc).2)]
      rw [add_zero]
      apply sum_congr rfl; intro c hc
      have hcF := (mem_filter.mp hc).2
      have hfl : (univ.filter fun i => flip i c ∈ F ∧ flip i (flip i c) ∉ F) = flagD F c := by
        ext i; simp [flagD, flip_flip, hcF]
      rw [hfl]
      simp only [flip_flip]
      rw [sum_const, nsmul_eq_mul]
    rw [hre, hN]
    calc 1 / ((D : ℝ) - s) * ∑ c ∈ univ.filter (fun c : Cube D => c ∉ F), (flagD F c).card * G c
        ≤ 1 / ((D : ℝ) - s) * ∑ c ∈ univ.filter (fun c : Cube D => c ∉ F), (s : ℝ) * G c := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_le_sum; intro c _
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs c) (hG0 c)
      _ = s / ((D : ℝ) - s) * ∑ c ∈ univ.filter (fun c : Cube D => c ∉ F), G c := by
          rw [← mul_sum]; ring
  rw [add_comm]
  linarith [hU, hF]

end X1362
