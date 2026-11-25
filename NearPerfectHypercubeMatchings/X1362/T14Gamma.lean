import X1362.T14Loc4

/-!
# The sum of the coefficients `γ` (Theorem 14, step 6)

`X1362-proof.md` l. 2132–2145. Group the active labels by old pairs: a
wholly active pair contributes `a + b - 2ab ≤ 1` to `|A| + |B| - 2|G|`, an
even hole `-1_A`, an odd hole `1_B`, an orphan at most one. Since the active
even labels are the even holes, the even orphans and the wholly active pairs,
`|A| + |B| - 2|G| + |X_H| ≤ |active even| - h' + (odd orphans)`
(**`gamma_le`**), valid at every normalized cut.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
theorem gamma_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    (A.card : ℝ) + B.card - 2 * (A.filter fun a => C.Good B a).card + (X.filter fun x => ¬ C.Cov x).card ≤
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0).card -
        (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) +
        (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).card := by
  set Ev := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0
  set Pe := Ev.filter fun x => C.Cov x ∧ C.Act (C.mate x)
  have hodd_mate : ∀ y, lpar y = 1 → C.Cov y → lpar (C.mate y) = 0 := by
    intro y hy hc
    rw [lpar_adj (C.hMle (C.mate_adj hc)), hy]; rfl
  -- the three parts of `A`, `B` and `G`
  have fA : (A.card : ℝ) = (A.filter fun a => ¬ C.Cov a).card +
      (A.filter fun a => C.Cov a ∧ ¬ C.Act (C.mate a)).card + (Pe.filter fun x => x ∈ A).card := by
    have e : Pe.filter (fun x => x ∈ A) = A.filter fun a => C.Cov a ∧ C.Act (C.mate a) := by
      ext a; simp only [Pe, Ev, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨-, h⟩, h2⟩; exact ⟨h2, h⟩
      · rintro ⟨h2, h⟩; exact ⟨⟨(hN.hA a h2), h⟩, h2⟩
    rw [e]
    have h1 := card_filter_add_card_filter_not (s := A) (fun a => C.Cov a)
    have h2 := card_filter_add_card_filter_not (s := A.filter fun a => C.Cov a) (fun a => C.Act (C.mate a))
    rw [filter_filter, filter_filter] at h2
    have e1 : (A.filter fun a => C.Cov a ∧ C.Act (C.mate a)) = A.filter fun a => C.Cov a ∧ C.Act (C.mate a) := rfl
    push_cast [← h1, ← h2]
    ring
  have fB : (B.card : ℝ) = (B.filter fun b => ¬ C.Cov b).card +
      (B.filter fun b => C.Cov b ∧ ¬ C.Act (C.mate b)).card + (Pe.filter fun x => C.mate x ∈ B).card := by
    have e : (Pe.filter fun x => C.mate x ∈ B).card = (B.filter fun b => C.Cov b ∧ C.Act (C.mate b)).card := by
      apply card_bij (fun x _ => C.mate x)
      · intro x hx
        simp only [Pe, Ev, mem_filter, mem_univ, true_and] at hx
        obtain ⟨⟨⟨hxa, -⟩, hc, -⟩, hB⟩ := hx
        exact mem_filter.mpr ⟨hB, C.cov_mate hc, by rw [C.mate_mate hc]; exact hxa⟩
      · intro x hx y hy h
        have hx' := (mem_filter.mp (mem_filter.mp hx).1).2.1
        have hy' := (mem_filter.mp (mem_filter.mp hy).1).2.1
        rw [← C.mate_mate hx', h, C.mate_mate hy']
      · intro y hy
        obtain ⟨hyB, hc, hm⟩ := mem_filter.mp hy
        refine ⟨C.mate y, ?_, C.mate_mate hc⟩
        have hy1 : lpar y = 1 := (lpar_cases y).resolve_left (hN.hB y hyB).2
        simp only [Pe, Ev, mem_filter, mem_univ, true_and]
        exact ⟨⟨⟨hm, hodd_mate y hy1 hc⟩, C.cov_mate hc, by rw [C.mate_mate hc]; exact (hN.hB y hyB).1⟩,
          by rw [C.mate_mate hc]; exact hyB⟩
    rw [e]
    have h1 := card_filter_add_card_filter_not (s := B) (fun a => C.Cov a)
    have h2 := card_filter_add_card_filter_not (s := B.filter fun a => C.Cov a) (fun a => C.Act (C.mate a))
    rw [filter_filter, filter_filter] at h2
    push_cast [← h1, ← h2]
    ring
  -- `G`
  have fG : ((A.filter fun a => C.Good B a).card : ℝ) = (A.filter fun a => ¬ C.Cov a).card +
      (Pe.filter fun x => x ∈ A ∧ C.mate x ∈ B).card := by
    rw [← Nat.cast_add]; congr 1
    rw [← card_union_of_disjoint]
    · congr 1; ext a
      rw [mem_union, mem_filter, mem_filter, mem_filter, mem_filter, mem_filter]
      simp only [Good, mem_univ, true_and]
      constructor
      · rintro ⟨hA, (hc | ⟨hm, hB⟩)⟩
        · exact Or.inl ⟨hA, hc⟩
        · by_cases hc : C.Cov a
          · exact Or.inr ⟨⟨⟨(hN.hA a hA).1, (hN.hA a hA).2⟩, hc, hm⟩, hA, hB⟩
          · exact Or.inl ⟨hA, hc⟩
      · rintro (⟨hA, hc⟩ | ⟨⟨-, -, hm⟩, hA, hB⟩)
        · exact ⟨hA, Or.inl hc⟩
        · exact ⟨hA, Or.inr ⟨hm, hB⟩⟩
    · rw [Finset.disjoint_left]; intro a h1 h2
      exact (mem_filter.mp h1).2 (mem_filter.mp (mem_filter.mp h2).1).2.1
  -- the active even labels
  have fE : (Ev.card : ℝ) = (Ev.filter fun v => ¬ C.Cov v).card +
      (Ev.filter fun v => C.Cov v ∧ ¬ C.Act (C.mate v)).card + Pe.card := by
    have h1 := card_filter_add_card_filter_not (s := Ev) (fun a => C.Cov a)
    have h2 := card_filter_add_card_filter_not (s := Ev.filter fun a => C.Cov a) (fun a => C.Act (C.mate a))
    have h3 : Ev.card = (Ev.filter fun v => ¬ C.Cov v).card +
        (Ev.filter fun v => C.Cov v ∧ ¬ C.Act (C.mate v)).card + Pe.card := by
      have e1 : Pe = (Ev.filter fun a => C.Cov a).filter fun a => C.Act (C.mate a) := by
        simp only [Pe, filter_filter]
      have e2 : (Ev.filter fun v => C.Cov v ∧ ¬ C.Act (C.mate v)) =
          (Ev.filter fun a => C.Cov a).filter fun a => ¬ C.Act (C.mate a) := by
        simp only [filter_filter]
      rw [e1, e2]; omega
    exact_mod_cast h3
  have i1 : ((X.filter fun x => ¬ C.Cov x).card : ℝ) ≤ (Ev.filter fun v => ¬ C.Cov v).card := by
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨hX, hc⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hN.hX x hX).1, (hN.hX x hX).2⟩, hc⟩
  have i2 : ((A.filter fun a => C.Cov a ∧ ¬ C.Act (C.mate a)).card : ℝ) ≤
      (Ev.filter fun v => C.Cov v ∧ ¬ C.Act (C.mate v)).card := by
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨hA, hc⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hN.hA x hA).1, (hN.hA x hA).2⟩, hc⟩
  have i3 : ((B.filter fun b => C.Cov b ∧ ¬ C.Act (C.mate b)).card : ℝ) ≤
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ C.Cov v ∧ ¬ C.Act (C.mate v)).card := by
    exact_mod_cast card_le_card fun x hx => by
      obtain ⟨hB, hc⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _, (hN.hB x hB).1, (lpar_cases x).resolve_left (hN.hB x hB).2, hc⟩
  -- inclusion–exclusion on the pairs
  have ie := card_union_add_card_inter (Pe.filter fun x => x ∈ A) (Pe.filter fun x => C.mate x ∈ B)
  have hsub : (Pe.filter fun x => x ∈ A) ∪ (Pe.filter fun x => C.mate x ∈ B) ⊆ Pe :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hint : (Pe.filter fun x => x ∈ A) ∩ (Pe.filter fun x => C.mate x ∈ B) =
      Pe.filter fun x => x ∈ A ∧ C.mate x ∈ B := by rw [filter_and]
  rw [hint] at ie
  have hc := card_le_card hsub
  have ie' : ((Pe.filter fun x => x ∈ A).card : ℝ) + (Pe.filter fun x => C.mate x ∈ B).card =
      ((Pe.filter fun x => x ∈ A) ∪ (Pe.filter fun x => C.mate x ∈ B)).card +
        (Pe.filter fun x => x ∈ A ∧ C.mate x ∈ B).card := by exact_mod_cast ie.symm
  have hc' : (((Pe.filter fun x => x ∈ A) ∪ (Pe.filter fun x => C.mate x ∈ B)).card : ℝ) ≤ Pe.card := by
    exact_mod_cast hc
  have h0 : (0 : ℝ) ≤ (Pe.filter fun x => x ∈ A ∧ C.mate x ∈ B).card := Nat.cast_nonneg _
  rw [fA, fB, fG, fE]
  linarith

end ErasedChart

end X1362
