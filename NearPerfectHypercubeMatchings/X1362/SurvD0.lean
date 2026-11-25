import X1362.SurvC3

/-!
# Survivor assembly: the size of the actual selected matching

`X1362-proof.md` l. 3123–3128 ("Rearming and switching do not increase the
total number of selected edges"). A matching has at most as many edges as
matched vertices (`card_edges_le_matched`). The labels matched after rearming
and switching are matched before, or are receivers or switched arms
(`card_matched_final_le`). On the grid of denominator `q` the rounded support
has at most `q` times its mass many pairs (`card_supp_le`).
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **A matching has at most as many edges as matched vertices.** -/
lemma card_edges_le_matched {J : SimpleGraph V} [DecidableRel J.Adj] (hJ : IsMatchingGraph J) :
    J.edgeFinset.card ≤ (univ.filter fun v => ∃ u, J.Adj v u).card := by
  have h := J.sum_degrees_eq_twice_card_edges
  have hdeg1 : ∀ v, J.degree v ≤ 1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    apply card_le_one.mpr
    intro a ha b hb
    exact hJ v a b ((SimpleGraph.mem_neighborFinset _ _ _).mp ha) ((SimpleGraph.mem_neighborFinset _ _ _).mp hb)
  have hsum : ∑ v, J.degree v = ∑ v ∈ univ.filter (fun v => ∃ u, J.Adj v u), J.degree v := by
    symm; apply sum_subset (subset_univ _)
    intro v _ hv
    simp only [Finset.mem_filter, mem_univ, true_and, not_exists] at hv
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; apply card_eq_zero.mpr
    ext u; simp [hv u]
  have hle : ∑ v ∈ univ.filter (fun v => ∃ u, J.Adj v u), J.degree v ≤
      (univ.filter fun v => ∃ u, J.Adj v u).card := by
    calc _ ≤ ∑ _v ∈ univ.filter (fun v => ∃ u, J.Adj v u), 1 := sum_le_sum fun v _ => hdeg1 v
      _ = _ := by simp
  omega

open Classical in
/-- **Matched labels after rearming and switching.** -/
lemma card_matched_final_le {J J'' : SimpleGraph V} (Rs Rt Ar : Finset V) (r : V → V)
    (hchg : ∀ v, ((∃ y, J''.Adj v y) ↔ (∃ y, J.Adj v y)) ∨ v ∈ chg J Rs ∨ (∃ h ∈ Rt, r h = v) ∨ v ∈ Ar) :
    (univ.filter fun v => ∃ u, J''.Adj v u).card ≤
      (univ.filter fun v => ∃ u, J.Adj v u).card + Rt.card + Ar.card := by
  have hsub : (univ.filter fun v => ∃ u, J''.Adj v u) ⊆
      (univ.filter fun v => ∃ u, J.Adj v u) ∪ Rt.image r ∪ Ar := by
    intro v hv
    have hm := (Finset.mem_filter.mp hv).2
    rcases hchg v with h | h | ⟨h, hh, rfl⟩ | h
    · exact mem_union_left _ (mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, h.mp hm⟩))
    · apply mem_union_left; apply mem_union_left
      refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_chg.mp h with ⟨-, hj⟩ | ⟨u, -, hu⟩
      · exact hj
      · exact ⟨u, hu⟩
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hh))
    · exact mem_union_right _ h
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _)) _)

/-- **Grid support size.** -/
lemma card_supp_le {A : Type*} [Fintype A] [DecidableEq A] (w : A → A → ℝ) {q : ℕ} (hq : 0 < q)
    (hgrid : ∀ a b, ∃ k : ℕ, (q : ℝ) * w a b = k) (hw0 : ∀ a b, 0 ≤ w a b) :
    (((univ : Finset (A × A)).filter fun ab => w ab.1 ab.2 ≠ 0).card : ℝ) ≤ q * ∑ a, ∑ b, w a b := by
  classical
  have hpt : ∀ ab : A × A, (if w ab.1 ab.2 ≠ 0 then (1 : ℝ) else 0) ≤ q * w ab.1 ab.2 := by
    intro ab
    obtain ⟨k, hk⟩ := hgrid ab.1 ab.2
    split_ifs with h
    · rw [hk]
      have : k ≠ 0 := by
        intro hk0; rw [hk0, Nat.cast_zero] at hk
        exact h (by
          have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
          exact (mul_eq_zero.mp hk).resolve_left this)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    · exact mul_nonneg (Nat.cast_nonneg q) (hw0 _ _)
  calc (((univ : Finset (A × A)).filter fun ab => w ab.1 ab.2 ≠ 0).card : ℝ)
      = ∑ ab : A × A, (if w ab.1 ab.2 ≠ 0 then (1 : ℝ) else 0) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ ab : A × A, (q : ℝ) * w ab.1 ab.2 := sum_le_sum fun ab _ => hpt ab
    _ = q * ∑ a, ∑ b, w a b := by rw [← mul_sum, Fintype.sum_prod_type]

end X1362
