import X1362.PhaseCount

/-!
# Extending a nonreserve cut to the whole chart

`X1362-proof.md` l. 3189–3241 (assembled). On the box `Q_D □ Q_R` with
reserve flats over the flagged addresses `F`, a cut `C` of the nonreserve
labels extends to a cut `C''` of the whole box with `C'' ∩ NR = C` and
boundary at most `((1 + 30 s / D) V_nr + 1) / 2`, where `V_nr` counts the
nonreserve boundary edges of `C` in both directions.
-/

namespace X1362

open Finset SimpleGraph

variable {D R : ℕ}

open Classical in
/-- Directed edges of the box. -/
noncomputable def boxEdges (D R : ℕ) : Finset ((Cube D × Cube R) × (Cube D × Cube R)) :=
  (univ ×ˢ univ).filter fun e => (boxHost D R).Adj e.1 e.2

open Classical in
lemma sum_boxEdges (g : Cube D × Cube R → Cube D × Cube R → ℝ) :
    ∑ e ∈ boxEdges D R, g e.1 e.2 =
      ∑ q : Cube D × Cube R, (∑ i : Fin D, g q (flip i q.1, q.2) + ∑ k : Fin R, g q (q.1, flip k q.2)) := by
  unfold boxEdges
  rw [sum_filter, sum_product]
  apply sum_congr rfl; intro q _
  rw [← sum_filter]
  have hnb : (univ.filter fun y => (boxHost D R).Adj q y) =
      ((univ : Finset (Fin D)).image fun i => (flip i q.1, q.2)) ∪
      ((univ : Finset (Fin R)).image fun k => (q.1, flip k q.2)) := by
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · intro h
      rcases box_adj_cases h with ⟨i, h1, h2⟩ | ⟨k, h1, h2⟩
      · exact Or.inl ⟨i, Prod.ext h1.symm h2.symm⟩
      · exact Or.inr ⟨k, Prod.ext h1.symm h2.symm⟩
    · rintro (⟨i, rfl⟩ | ⟨k, rfl⟩)
      · exact boxProd_adj.mpr (Or.inl ⟨cubeGraph_adj_iff_flip.mpr ⟨i, rfl⟩, rfl⟩)
      · exact boxProd_adj.mpr (Or.inr ⟨cubeGraph_adj_iff_flip.mpr ⟨k, rfl⟩, rfl⟩)
  rw [hnb, sum_union, sum_image, sum_image]
  · intro k _ l _ h; exact flip_inj_index (Prod.ext_iff.mp h).2
  · intro i _ j _ h; exact flip_inj_index (Prod.ext_iff.mp h).1
  · rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨i, -, rfl⟩ := mem_image.mp hy
    obtain ⟨k, -, he⟩ := mem_image.mp hy'
    have := (Prod.ext_iff.mp he).1
    exact flip_ne i q.1 this.symm

open Classical in
/-- Boundary edges of a box cut (counted at the inside end). -/
noncomputable def boxBdry (C : Finset (Cube D × Cube R)) : ℕ :=
  ((boxEdges D R).filter fun e => e.1 ∈ C ∧ e.2 ∉ C).card

open Classical in
lemma card_cross_eq (C : Finset (Cube D × Cube R)) :
    ((boxEdges D R).filter fun e => (e.1 ∈ C) ≠ (e.2 ∈ C)).card = 2 * boxBdry C := by
  unfold boxBdry
  have hsplit : ((boxEdges D R).filter fun e => (e.1 ∈ C) ≠ (e.2 ∈ C)) =
      ((boxEdges D R).filter fun e => e.1 ∈ C ∧ e.2 ∉ C) ∪
      ((boxEdges D R).filter fun e => e.1 ∉ C ∧ e.2 ∈ C) := by
    ext e; simp only [mem_filter, mem_union]; tauto
  rw [hsplit, card_union_of_disjoint]
  · have : ((boxEdges D R).filter fun e => e.1 ∉ C ∧ e.2 ∈ C).card =
        ((boxEdges D R).filter fun e => e.1 ∈ C ∧ e.2 ∉ C).card := by
      apply card_bij (fun e _ => (e.2, e.1))
      · intro e he
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨?_, h3, h2⟩
        unfold boxEdges at h1 ⊢
        obtain ⟨-, hadj⟩ := mem_filter.mp h1
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hadj.symm⟩
      · intro e _ e' _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro e he
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp he
        refine ⟨(e.2, e.1), mem_filter.mpr ⟨?_, h3, h2⟩, rfl⟩
        unfold boxEdges at h1 ⊢
        obtain ⟨-, hadj⟩ := mem_filter.mp h1
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hadj.symm⟩
    omega
  · rw [Finset.disjoint_left]; intro e h1 h2
    exact (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1

open Classical in
lemma extF_mem01 (F : Finset (Cube D)) (g : Cube D → ℝ) (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∀ b, g b ≤ 1)
    (hne : ∀ b, (freeD F b).Nonempty) (b : Cube D) : 0 ≤ extF F g b ∧ extF F g b ≤ 1 := by
  unfold extF
  split_ifs
  · have hc : (0 : ℝ) < (freeD F b).card := by exact_mod_cast (hne b).card_pos
    refine ⟨div_nonneg (sum_nonneg fun i _ => hg0 _) hc.le, ?_⟩
    rw [div_le_one hc]
    calc ∑ i ∈ freeD F b, g (flip i b) ≤ ∑ _i ∈ freeD F b, (1 : ℝ) := sum_le_sum fun i _ => hg1 _
      _ = (freeD F b).card := by simp
  · exact ⟨hg0 b, hg1 b⟩

open Classical in
/-- **The chart extension.** -/
theorem chart_extend (F : Finset (Cube D)) {s : ℕ} (hs : ∀ b, (flagD F b).card ≤ s)
    (hD : 10 * s + 10 ≤ D) (C : Finset (Cube D × Cube R)) :
    ∃ C'' : Finset (Cube D × Cube R), (∀ q, q.1 ∉ F → (q ∈ C'' ↔ q ∈ C)) ∧
      (2 * boxBdry C'' : ℝ) ≤ (1 + 30 * s / D) *
        (∑ y : Cube R, nvar F (fun b => if (b, y) ∈ C then (1 : ℝ) else 0) +
          rvarN F (fun q => if q ∈ C then (1 : ℝ) else 0)) + 1 := by
  set f : Cube D × Cube R → ℝ := fun q => if q ∈ C then 1 else 0
  set P := extC F f
  have hDs : (10 : ℝ) * s + 10 ≤ D := by exact_mod_cast hD
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hne : ∀ b, (freeD F b).Nonempty := fun b => card_pos.mp (by
    have := card_freeD_add F b; have := hs b; omega)
  have hP01 : ∀ q, 0 ≤ P q ∧ P q ≤ 1 := fun q =>
    extF_mem01 F _ (fun b => by simp only [f]; split_ifs <;> norm_num)
      (fun b => by simp only [f]; split_ifs <;> norm_num) hne q.1
  -- the variation of the extension
  have hvar : ∑ e ∈ boxEdges D R, |P e.1 - P e.2| ≤ (1 + 30 * s / D) *
      (∑ y : Cube R, nvar F (fun b => f (b, y)) + rvarN F f) := by
    rw [sum_boxEdges (fun u v => |P u - P v|), sum_add_distrib]
    have h1 : ∑ q : Cube D × Cube R, ∑ i : Fin D, |P q - P (flip i q.1, q.2)| =
        ∑ y : Cube R, tvar (extF F (fun b => f (b, y))) := by
      rw [Fintype.sum_prod_type, sum_comm]
      rfl
    have h2 : ∑ q : Cube D × Cube R, ∑ k : Fin R, |P q - P (q.1, flip k q.2)| = rvar P := rfl
    rw [h1, h2]
    have h3 : ∑ y : Cube R, tvar (extF F (fun b => f (b, y))) ≤
        ∑ y : Cube R, (1 + 30 * s / D) * nvar F (fun b => f (b, y)) :=
      sum_le_sum fun y _ => extend_tv F _ hs hD
    have h4 := rvar_extC_le (R := R) F f hs hD
    have h5 : (s : ℝ) / ((D : ℝ) - s) ≤ 30 * s / D := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h6 : 0 ≤ rvarN F f := sum_nonneg fun q _ => sum_nonneg fun k _ => abs_nonneg _
    have h7 : (1 + s / ((D : ℝ) - s)) * rvarN F f ≤ (1 + 30 * s / D) * rvarN F f :=
      mul_le_mul_of_nonneg_right (by linarith) h6
    rw [← mul_sum] at h3
    rw [mul_add]
    linarith
  -- the threshold
  set M := (boxEdges D R).card + 1
  obtain ⟨m, hm, hcut⟩ := coarea_grid (boxEdges D R) P (fun q => (hP01 q).1) (fun q => (hP01 q).2)
    (M := M) (by omega)
  set C'' := univ.filter fun q => (m : ℝ) / M < P q
  refine ⟨C'', fun q hq => ?_, ?_⟩
  · have hPq : P q = f q := by simp only [P, extC, extF, if_neg hq]
    simp only [C'', mem_filter, mem_univ, true_and, hPq, f]
    have hM0 : (0 : ℝ) < M := by positivity
    have hθ0 : (0 : ℝ) ≤ (m : ℝ) / M := by positivity
    have hθ1 : (m : ℝ) / M < 1 := by rw [div_lt_one hM0]; exact_mod_cast hm
    split_ifs with h
    · simp [h, hθ1]
    · simp [h]; exact hθ0
  · have hcross : ((boxEdges D R).filter fun e => ((m : ℝ) / M < P e.1) ≠ ((m : ℝ) / M < P e.2)) =
        (boxEdges D R).filter fun e => (e.1 ∈ C'') ≠ (e.2 ∈ C'') := by
      ext e; simp [C'']
    rw [hcross, card_cross_eq] at hcut
    have hE : ((boxEdges D R).card : ℝ) / M ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast [M]; linarith
    push_cast at hcut
    linarith

end X1362
