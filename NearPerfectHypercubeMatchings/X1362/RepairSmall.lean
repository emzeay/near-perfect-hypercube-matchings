import X1362.RepairHcut
import X1362.RepairCut

/-!
# The reversed small-set estimate

`X1362-proof.md` l. 3329–3331. The forward estimate `G(S, T) ≥ δ|S|` is
`cut_of_assign` (`RepairCut.lean`). The reversed assignment from the odd
labels outside `T` (demand `1 + δ`, even load `≤ 1`, arc load `≤ κ`) gives
`G(S, T) = |T| + κ e(S, T̄) - |S| ≥ δ |O \ T|`: its mass reaches `S` only
across the cut and `E \ S` at most `|E \ S|` times.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The reversed cut test.** -/
theorem cut_test_rev (col : V → Bool) (H : SimpleGraph V) (f : V → V → ℝ) {δ κ : ℝ}
    (hf0 : ∀ u v, 0 ≤ f u v) (hfH : ∀ u v, f u v ≠ 0 → H.Adj u v) (hfκ : ∀ u v, f u v ≤ κ)
    (hbip : ∀ u v, H.Adj u v → col u ≠ col v)
    (hshores : (univ.filter fun v => col v = true).card = (univ.filter fun v => col v = false).card)
    (S T : Finset V) (hS : ∀ v ∈ S, col v = true) (hT : ∀ w ∈ T, col w = false)
    (hdem : ∀ u ∈ (univ.filter fun v => col v = false) \ T, 1 + δ ≤ ∑ v, f u v)
    (hcap : ∀ v, col v = true → ∑ u ∈ (univ.filter fun v => col v = false) \ T, f u v ≤ 1) :
    δ * ((univ.filter fun v => col v = false) \ T).card ≤ T.card + κ * eB H S T - S.card := by
  set E := univ.filter fun v => col v = true
  set O := univ.filter fun v => col v = false
  set B := O \ T
  -- mass from `B` to `S` crosses the cut; mass to `E \ S` is at most `|E \ S|`
  have hsplit : ∀ u ∈ B, ∑ v, f u v = ∑ v ∈ E \ S, f u v + ∑ v ∈ S, f u v := by
    intro u hu
    have hcu : col u = false := (mem_filter.mp (mem_sdiff.mp hu).1).2
    rw [← sum_union (Finset.disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h1).2 h2)]
    apply (sum_subset (subset_univ _) _).symm
    intro v _ hv
    by_contra hne
    apply hv
    have hc := hbip u v (hfH u v hne)
    rw [hcu] at hc
    have hcv : col v = true := by cases h : col v <;> simp_all
    by_cases hvS : v ∈ S
    · exact mem_union_right _ hvS
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcv⟩, hvS⟩)
  have h1 : (1 + δ) * B.card ≤ ∑ u ∈ B, ∑ v, f u v := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hdem
  have h2 : ∑ u ∈ B, ∑ v ∈ E \ S, f u v ≤ (E \ S).card := by
    rw [sum_comm]
    calc _ ≤ ∑ v ∈ E \ S, (1 : ℝ) :=
          sum_le_sum fun v hv => hcap v (mem_filter.mp (mem_sdiff.mp hv).1).2
      _ = _ := by simp
  have h3 : ∑ u ∈ B, ∑ v ∈ S, f u v ≤ κ * eB H S T := by
    rw [sum_comm]
    unfold eB; push_cast; rw [mul_sum]
    apply sum_le_sum; intro v hv
    calc ∑ u ∈ B, f u v = ∑ u ∈ B.filter (fun u => H.Adj v u), f u v := by
          rw [sum_filter]; apply sum_congr rfl; intro u _
          split_ifs with h
          · rfl
          · by_contra hne; exact h (hfH u v hne).symm
      _ ≤ ∑ u ∈ B.filter (fun u => H.Adj v u), κ := sum_le_sum fun u _ => hfκ u v
      _ = κ * (B.filter fun u => H.Adj v u).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ κ * (univ.filter fun w => H.Adj v w ∧ w ∉ T).card := by
          apply mul_le_mul_of_nonneg_left _ (le_trans (hf0 v v) (hfκ v v))
          exact_mod_cast card_le_card fun u hu => by
            obtain ⟨hu1, hu2⟩ := mem_filter.mp hu
            exact mem_filter.mpr ⟨mem_univ _, hu2, (mem_sdiff.mp hu1).2⟩
  rw [sum_congr rfl hsplit, sum_add_distrib] at h1
  have hSE : S ⊆ E := fun v hv => mem_filter.mpr ⟨mem_univ _, hS v hv⟩
  have hTO : T ⊆ O := fun v hv => mem_filter.mpr ⟨mem_univ _, hT v hv⟩
  have hA : ((E \ S).card : ℝ) = E.card - S.card := by
    rw [card_sdiff_of_subset hSE, Nat.cast_sub (card_le_card hSE)]
  have hB : (B.card : ℝ) = E.card - T.card := by
    have hEO : (E.card : ℝ) = O.card := by exact_mod_cast hshores
    rw [card_sdiff_of_subset hTO, Nat.cast_sub (card_le_card hTO), ← hEO]
  rw [hA] at h2
  rw [hB] at h1 ⊢
  nlinarith

end X1362
