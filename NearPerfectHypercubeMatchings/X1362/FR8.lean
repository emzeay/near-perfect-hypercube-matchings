import X1362.FR7
import X1362.RowCells

/-!
# Flat reserve, part 8: the exact weighted degree identity outside the reserve

`X1362-proof.md` l. 2819–2830. On the box chart `Q_D □ Q_R` (background
addresses `Q_D`, nonbackground directions `Q_R`, thickening directions
`T ⊆ Fin R`, `t = |T| > 0`), with reserve addresses `F` (full flats removed):
every nonreserve edge gets weight one, and each thickening edge above a
nonreserve address `x` gets an extra `r(x)/t`, `r(x) = |flagD F x|`.

**`reserve_weights`**: the weights are symmetric, supported on nonreserve
box edges, at least one on each of them, at most `1 + sF/t` when
`r ≤ sF`, and the weighted degree at every nonreserve label is exactly
`D + R` (`= N`). These are the fields `hsymm`, `hsupp`, `hw1`, `hwω`, `hdeg`
of `RepairHyp` with `Nw = D + R` and `ω = sF / t`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

open Finset SimpleGraph

variable {D R : ℕ}

open Classical in
/-- The reserve weights on the box chart. -/
noncomputable def resW (F : Finset (Cube D)) (T : Finset (Fin R)) (u v : Cube D × Cube R) : ℝ :=
  if u.1 ∉ F ∧ v.1 ∉ F then
    (∑ i : Fin D, if v.1 = flip i u.1 ∧ v.2 = u.2 then (1 : ℝ) else 0) +
    ∑ k : Fin R, if v.2 = flip k u.2 ∧ v.1 = u.1 then
      (1 + if k ∈ T then ((flagD F u.1).card : ℝ) / T.card else 0) else 0
  else 0

lemma boxHost_adj_iff {u v : Cube D × Cube R} :
    (boxHost D R).Adj u v ↔ (∃ i, v.1 = flip i u.1 ∧ v.2 = u.2) ∨ (∃ k, v.2 = flip k u.2 ∧ v.1 = u.1) := by
  simp only [boxHost, boxProd_adj, cubeGraph_adj_iff_flip]
  constructor
  · rintro (⟨⟨i, hi⟩, h2⟩ | ⟨⟨k, hk⟩, h1⟩)
    · exact Or.inl ⟨i, hi, h2.symm⟩
    · exact Or.inr ⟨k, hk, h1.symm⟩
  · rintro (⟨i, hi, h2⟩ | ⟨k, hk, h1⟩)
    · exact Or.inl ⟨⟨i, hi⟩, h2.symm⟩
    · exact Or.inr ⟨⟨k, hk⟩, h1.symm⟩

/-- **The reserve weights.** -/
theorem reserve_weights (F : Finset (Cube D)) (T : Finset (Fin R)) (hT : 0 < T.card) (sF : ℕ)
    (hsF : ∀ x, (flagD F x).card ≤ sF) :
    (∀ u v, resW F T u v = resW F T v u) ∧
    (∀ u v, resW F T u v ≠ 0 → u.1 ∉ F ∧ v.1 ∉ F ∧ (boxHost D R).Adj u v) ∧
    (∀ u v, u.1 ∉ F → v.1 ∉ F → (boxHost D R).Adj u v → 1 ≤ resW F T u v) ∧
    (∀ u v, resW F T u v ≤ 1 + (sF : ℝ) / T.card) ∧
    (∀ v : Cube D × Cube R, v.1 ∉ F → ∑ u, resW F T v u = D + R) := by
  classical
  have hTr : (0 : ℝ) < T.card := by exact_mod_cast hT
  have hc0 : ∀ x : Cube D, 0 ≤ ((flagD F x).card : ℝ) / T.card := fun x => by positivity
  -- the two sums
  have hbg0 : ∀ u v : Cube D × Cube R, 0 ≤ ∑ i : Fin D, if v.1 = flip i u.1 ∧ v.2 = u.2 then (1 : ℝ) else 0 :=
    fun u v => sum_nonneg fun i _ => by split_ifs <;> norm_num
  have hth0 : ∀ u v : Cube D × Cube R, 0 ≤ ∑ k : Fin R, if v.2 = flip k u.2 ∧ v.1 = u.1 then
      (1 + if k ∈ T then ((flagD F u.1).card : ℝ) / T.card else 0) else 0 :=
    fun u v => sum_nonneg fun k _ => by
      split_ifs <;> first | positivity | (have := hc0 u.1; linarith) | norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- symmetry
    intro u v
    unfold resW
    by_cases h : u.1 ∉ F ∧ v.1 ∉ F
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      congr 1
      · apply sum_congr rfl; intro i _
        have : (v.1 = flip i u.1 ∧ v.2 = u.2) ↔ (u.1 = flip i v.1 ∧ u.2 = v.2) := by
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, flip_flip], h2.symm⟩
          · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, flip_flip], h2.symm⟩
        simp only [this]
      · apply sum_congr rfl; intro k _
        by_cases hk : v.2 = flip k u.2 ∧ v.1 = u.1
        · have hk' : u.2 = flip k v.2 ∧ u.1 = v.1 := ⟨by rw [hk.1, flip_flip], hk.2.symm⟩
          rw [if_pos hk, if_pos hk', hk.2]
        · have hk' : ¬ (u.2 = flip k v.2 ∧ u.1 = v.1) := by
            rintro ⟨h1, h2⟩; exact hk ⟨by rw [h1, flip_flip], h2.symm⟩
          rw [if_neg hk, if_neg hk']
    · have h' : ¬ (v.1 ∉ F ∧ u.1 ∉ F) := fun h' => h ⟨h'.2, h'.1⟩
      rw [if_neg h, if_neg h']
  · -- support
    intro u v hne
    unfold resW at hne
    by_cases h : u.1 ∉ F ∧ v.1 ∉ F
    · rw [if_pos h] at hne
      refine ⟨h.1, h.2, ?_⟩
      rw [boxHost_adj_iff]
      by_contra hc
      push Not at hc
      apply hne
      rw [sum_eq_zero (fun i _ => if_neg (fun h' => hc.1 i h'.1 h'.2)),
        sum_eq_zero (fun k _ => if_neg (fun h' => hc.2 k h'.1 h'.2)), add_zero]
    · rw [if_neg h] at hne; exact absurd rfl hne
  · -- at least one
    intro u v hu hv hadj
    unfold resW
    rw [if_pos ⟨hu, hv⟩]
    rcases boxHost_adj_iff.mp hadj with ⟨i, hi⟩ | ⟨k, hk⟩
    · have : (1 : ℝ) ≤ ∑ i : Fin D, if v.1 = flip i u.1 ∧ v.2 = u.2 then (1 : ℝ) else 0 := by
        calc (1 : ℝ) = if v.1 = flip i u.1 ∧ v.2 = u.2 then (1 : ℝ) else 0 := by rw [if_pos hi]
          _ ≤ _ := single_le_sum (f := fun i => if v.1 = flip i u.1 ∧ v.2 = u.2 then (1 : ℝ) else 0)
              (fun i _ => by split_ifs <;> norm_num) (mem_univ i)
      linarith [hth0 u v]
    · have : (1 : ℝ) ≤ ∑ k : Fin R, if v.2 = flip k u.2 ∧ v.1 = u.1 then
          (1 + if k ∈ T then ((flagD F u.1).card : ℝ) / T.card else 0) else 0 := by
        calc (1 : ℝ) ≤ if v.2 = flip k u.2 ∧ v.1 = u.1 then
              (1 + if k ∈ T then ((flagD F u.1).card : ℝ) / T.card else 0) else 0 := by
              rw [if_pos hk]; split_ifs <;> first | positivity | (have := hc0 u.1; linarith) | norm_num
          _ ≤ _ := single_le_sum (f := fun k => if v.2 = flip k u.2 ∧ v.1 = u.1 then
              (1 + if k ∈ T then ((flagD F u.1).card : ℝ) / T.card else 0) else 0)
              (fun k _ => by split_ifs <;> first | positivity | (have := hc0 u.1; linarith) | norm_num) (mem_univ k)
      linarith [hbg0 u v]
  · -- at most `1 + sF/t`
    intro u v
    have hω0 : (0 : ℝ) ≤ (sF : ℝ) / T.card := by positivity
    have hcs : ((flagD F u.1).card : ℝ) / T.card ≤ (sF : ℝ) / T.card :=
      div_le_div_of_nonneg_right (by exact_mod_cast hsF u.1) hTr.le
    unfold resW
    split_ifs with h
    · by_cases hv2 : v.2 = u.2
      · -- background edge: the thickening sum vanishes
        rw [sum_eq_zero (fun k _ => if_neg (fun h' => flip_ne_self k u.2 (h'.1.symm.trans hv2))),
          add_zero]
        have : (∑ i : Fin D, if v.1 = flip i u.1 ∧ v.2 = u.2 then (1 : ℝ) else 0) ≤ 1 := by
          rw [← natCast_card_filter]
          have : (univ.filter fun i : Fin D => v.1 = flip i u.1 ∧ v.2 = u.2).card ≤ 1 := by
            rw [card_le_one]; intro a ha b hb
            exact flip_eq_flip_iff.mp (((mem_filter.mp ha).2.1).symm.trans (mem_filter.mp hb).2.1)
          exact_mod_cast this
        linarith
      · rw [sum_eq_zero (fun i _ => if_neg (fun h' => hv2 h'.2)), zero_add]
        have hle : ∀ k : Fin R, (if v.2 = flip k u.2 ∧ v.1 = u.1 then
            (1 + if k ∈ T then ((flagD F u.1).card : ℝ) / T.card else 0) else 0) ≤
            (1 + (sF : ℝ) / T.card) * (if v.2 = flip k u.2 ∧ v.1 = u.1 then 1 else 0) := by
          intro k
          split_ifs <;> first | linarith | norm_num | positivity
        calc _ ≤ ∑ k : Fin R, (1 + (sF : ℝ) / T.card) * (if v.2 = flip k u.2 ∧ v.1 = u.1 then 1 else 0) :=
              sum_le_sum fun k _ => hle k
          _ = (1 + (sF : ℝ) / T.card) *
                ((univ.filter fun k : Fin R => v.2 = flip k u.2 ∧ v.1 = u.1).card : ℝ) := by
              rw [← mul_sum, natCast_card_filter]
          _ ≤ (1 + (sF : ℝ) / T.card) * 1 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have : (univ.filter fun k : Fin R => v.2 = flip k u.2 ∧ v.1 = u.1).card ≤ 1 := by
                rw [card_le_one]; intro a ha b hb
                exact flip_eq_flip_iff.mp (((mem_filter.mp ha).2.1).symm.trans (mem_filter.mp hb).2.1)
              exact_mod_cast this
          _ = _ := mul_one _
    · positivity
  · -- the weighted degree
    intro v hv
    have hsum : ∀ u : Cube D × Cube R, resW F T v u =
        (∑ i : Fin D, if u = (flip i v.1, v.2) ∧ flip i v.1 ∉ F then (1 : ℝ) else 0) +
        ∑ k : Fin R, if u = (v.1, flip k v.2) then
          (1 + if k ∈ T then ((flagD F v.1).card : ℝ) / T.card else 0) else 0 := by
      intro u
      unfold resW
      by_cases hu : u.1 ∉ F
      · rw [if_pos ⟨hv, hu⟩]
        congr 1
        · apply sum_congr rfl; intro i _
          have : (u.1 = flip i v.1 ∧ u.2 = v.2) ↔ (u = (flip i v.1, v.2) ∧ flip i v.1 ∉ F) := by
            constructor
            · rintro ⟨h1, h2⟩; exact ⟨Prod.ext h1 h2, h1 ▸ hu⟩
            · rintro ⟨rfl, -⟩; exact ⟨rfl, rfl⟩
          simp only [this]
        · apply sum_congr rfl; intro k _
          have : (u.2 = flip k v.2 ∧ u.1 = v.1) ↔ u = (v.1, flip k v.2) := by
            constructor
            · rintro ⟨h1, h2⟩; exact Prod.ext h2 h1
            · rintro rfl; exact ⟨rfl, rfl⟩
          simp only [this]
      · rw [if_neg (fun h => hu h.2)]
        symm
        rw [sum_eq_zero (fun i _ => if_neg (fun (h' : u = (flip i v.1, v.2) ∧ flip i v.1 ∉ F) =>
            hu (by rw [h'.1]; exact h'.2))),
          sum_eq_zero (fun k _ => if_neg (fun (h' : u = (v.1, flip k v.2)) =>
            hu (by rw [h']; exact hv))), add_zero]
    simp_rw [hsum]
    rw [sum_add_distrib, sum_comm, sum_comm (f := fun u (k : Fin R) => if u = (v.1, flip k v.2) then
          (1 + if k ∈ T then ((flagD F v.1).card : ℝ) / T.card else 0) else 0)]
    have h1 : ∀ i : Fin D, (∑ u : Cube D × Cube R, if u = (flip i v.1, v.2) ∧ flip i v.1 ∉ F then
        (1 : ℝ) else 0) = if flip i v.1 ∉ F then 1 else 0 := by
      intro i
      by_cases hi : flip i v.1 ∉ F
      · simp only [hi, and_true, not_false_eq_true, if_true]
        rw [sum_ite_eq']; simp
      · simp [hi]
    have h2 : ∀ k : Fin R, (∑ u : Cube D × Cube R, if u = (v.1, flip k v.2) then
        (1 + if k ∈ T then ((flagD F v.1).card : ℝ) / T.card else 0) else 0) =
        1 + if k ∈ T then ((flagD F v.1).card : ℝ) / T.card else 0 := by
      intro k; rw [sum_ite_eq']; simp
    simp_rw [h1, h2]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    have hfl : ((univ.filter fun i : Fin D => flip i v.1 ∉ F).card : ℝ) =
        D - (flagD F v.1).card := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin D))) (fun i => flip i v.1 ∈ F)
      simp only [card_univ, Fintype.card_fin] at this
      have e : ((flagD F v.1).card : ℕ) = (univ.filter fun i : Fin D => flip i v.1 ∈ F).card := rfl
      have : ((univ.filter fun i : Fin D => flip i v.1 ∈ F).card : ℝ) +
          (univ.filter fun i : Fin D => ¬ flip i v.1 ∈ F).card = D := by exact_mod_cast this
      rw [e]; linarith
    rw [← natCast_card_filter, hfl]
    field_simp
    ring

end X1362
