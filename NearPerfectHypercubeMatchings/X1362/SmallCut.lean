import X1362.RepairCut

/-!
# Small cuts from assignments

`X1362-proof.md` l. 3330–3335. On a bipartite live graph with equal shores,
strict assignments from every small one-coloured source set give both
small-set estimates of the repair: for a small source set `S` directly
(`small_src_of_assign`), and for a small complement `Tᶜ` of the target set
through the reversed assignment (`small_tgt_of_assign`).
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A small source set.** -/
theorem small_src_of_assign (H : SimpleGraph V) {κ δ₄ : ℝ} (S T : Finset V) (g : V → V → ℝ)
    (hg0 : ∀ u v, 0 ≤ g u v) (hgκ : ∀ u v, g u v ≤ κ) (hsupp : ∀ u v, g u v ≠ 0 → H.Adj u v)
    (hdem : ∀ u ∈ S, 1 + δ₄ ≤ ∑ v, g u v) (hcap : ∀ v, ∑ u ∈ S, g u v ≤ 1) :
    δ₄ * S.card ≤ T.card + κ * eB H S T - S.card := by
  have := cut_of_assign H S T g hg0 hgκ hsupp hdem hcap
  linarith

open Classical in
/-- **A small target complement**, by the reversed assignment. -/
theorem small_tgt_of_assign (H : SimpleGraph V) (col : V → Bool)
    (hbip : ∀ u v, H.Adj u v → col u ≠ col v)
    (hshore : (univ.filter fun v => col v = true).card = (univ.filter fun v => col v = false).card)
    {κ δ₄ : ℝ} (S T : Finset V) (hS : ∀ v ∈ S, col v = true) (hT : ∀ w ∈ T, col w = false)
    (g : V → V → ℝ) (hg0 : ∀ u v, 0 ≤ g u v) (hgκ : ∀ u v, g u v ≤ κ)
    (hsupp : ∀ u v, g u v ≠ 0 → H.Adj u v)
    (hdem : ∀ u ∈ (univ.filter fun v => col v = false) \ T, 1 + δ₄ ≤ ∑ v, g u v)
    (hcap : ∀ v, ∑ u ∈ (univ.filter fun v => col v = false) \ T, g u v ≤ 1) :
    δ₄ * ((univ.filter fun v => col v = false) \ T).card ≤ T.card + κ * eB H S T - S.card := by
  set Y := (univ.filter fun v => col v = false) \ T
  set Tr := univ.filter fun v => col v = true
  set Fa := univ.filter fun v => col v = false
  have hY : ∀ y ∈ Y, col y = false := fun y hy => (Finset.mem_filter.mp (mem_sdiff.mp hy).1).2
  -- the mass leaves `Y` only towards true labels
  have hto : ∀ y ∈ Y, ∀ v, g y v ≠ 0 → v ∈ Tr := by
    intro y hy v hv
    have := hbip y v (hsupp y v hv)
    rw [hY y hy] at this
    exact Finset.mem_filter.mpr ⟨mem_univ _, by simpa using this⟩
  have h1 : (1 + δ₄) * Y.card ≤ ∑ y ∈ Y, ∑ v, g y v := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hdem
  have h2 : ∑ y ∈ Y, ∑ v, g y v = ∑ v ∈ S, ∑ y ∈ Y, g y v + ∑ v ∈ Tr \ S, ∑ y ∈ Y, g y v := by
    rw [sum_comm]
    have hsub : S ⊆ Tr := fun v hv => Finset.mem_filter.mpr ⟨mem_univ _, hS v hv⟩
    have e1 : ∑ v, ∑ y ∈ Y, g y v = ∑ v ∈ Tr, ∑ y ∈ Y, g y v := by
      symm; apply sum_subset (subset_univ _)
      intro v _ hv
      apply sum_eq_zero; intro y hy
      by_contra hne; exact hv (hto y hy v hne)
    rw [e1, ← sum_sdiff hsub, add_comm]
  have h3 : ∑ v ∈ Tr \ S, ∑ y ∈ Y, g y v ≤ (Tr \ S).card := by
    calc _ ≤ ∑ _v ∈ Tr \ S, (1 : ℝ) := sum_le_sum fun v _ => hcap v
      _ = _ := by simp
  have h4 : ∑ v ∈ S, ∑ y ∈ Y, g y v ≤ κ * eB H S T := by
    unfold eB; push_cast; rw [mul_sum]
    apply sum_le_sum; intro v _
    calc ∑ y ∈ Y, g y v ≤ ∑ y ∈ univ.filter (fun w => H.Adj v w ∧ w ∉ T), g y v := by
          rw [← sum_filter_add_sum_filter_not Y (fun w => H.Adj v w)]
          have hz : ∑ y ∈ Y.filter (fun w => ¬ H.Adj v w), g y v = 0 := by
            apply sum_eq_zero; intro y hy
            by_contra hne; exact (Finset.mem_filter.mp hy).2 (hsupp y v hne).symm
          rw [hz, add_zero]
          apply sum_le_sum_of_subset_of_nonneg
          · intro y hy
            obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
            exact Finset.mem_filter.mpr ⟨mem_univ _, hy2, (mem_sdiff.mp hy1).2⟩
          · intro y _ _; exact hg0 y v
      _ ≤ ∑ _y ∈ univ.filter (fun w => H.Adj v w ∧ w ∉ T), κ := sum_le_sum fun y _ => hgκ y v
      _ = κ * (univ.filter fun w => H.Adj v w ∧ w ∉ T).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  -- shore counting: `|Tr \ S| - |Y| = |T| - |S|`
  have hc1 : (Tr \ S).card + S.card = Tr.card := by
    rw [card_sdiff_add_card_eq_card (fun v hv => Finset.mem_filter.mpr ⟨mem_univ _, hS v hv⟩)]
  have hTF : T ⊆ Fa := fun w hw => Finset.mem_filter.mpr ⟨mem_univ _, hT w hw⟩
  have hc2 : Y.card + T.card = Fa.card := card_sdiff_add_card_eq_card hTF
  have hc : ((Tr \ S).card : ℝ) - Y.card = T.card - S.card := by
    have : (Tr \ S).card + S.card = Y.card + T.card := by rw [hc1, hc2]; exact hshore
    have : ((Tr \ S).card : ℝ) + S.card = Y.card + T.card := by exact_mod_cast this
    linarith
  linarith

end X1362
