import X1362.T14Mixed3

/-!
# The mixed case, part 4: the net identity on the small sets

`X1362-proof.md` l. 2113–2125. Net weights are additive over disjoint sets
(`netAct_union`). In the mixed orientation `B = (O₀ \ T) ∪ Q` and
`A = (E₀ \ U) ∪ P`, and the active labels of slab zero form a closed set of
net weight zero, so
`J_B + J_{A_bad} = J_P + J_Q - J_T - J_U - J_G` (**`mixed_decomp`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
lemma sumAct_union (w : Lab d → Fin d → ℝ) {S S' : Finset (Lab d)} (h : Disjoint S S') :
    C.sumAct w (S ∪ S') = C.sumAct w S + C.sumAct w S' := by
  unfold sumAct
  rw [union_product, filter_union, sum_union]
  rw [Finset.disjoint_left]; intro p h1 h2
  exact Finset.disjoint_left.mp h (mem_product.mp (mem_filter.mp h1).1).1 (mem_product.mp (mem_filter.mp h2).1).1

lemma netAct_union (ν : Cube d → ℝ) {S S' : Finset (Lab d)} (h : Disjoint S S') :
    C.netAct ν (S ∪ S') = C.netAct ν S + C.netAct ν S' := by
  unfold netAct; rw [sumAct_union _ h, sumAct_union _ h]; ring

lemma netAct_sdiff (ν : Cube d → ℝ) {S S' : Finset (Lab d)} (h : S' ⊆ S) :
    C.netAct ν (S \ S') = C.netAct ν S - C.netAct ν S' := by
  have := netAct_union (C := C) ν (show Disjoint (S \ S') S' from disjoint_sdiff_self_left)
  rw [sdiff_union_of_subset h] at this
  linarith

open Classical in
/-- **The net identity reduced to the small sets.** -/
theorem mixed_decomp (hN : C.NormCut (fun v => lpar v = 0) X Y A B) (ν : Cube d → ℝ) :
    C.netAct ν B + C.netAct ν (A.filter fun a => C.Cov a ∧ ¬ C.Good B a) =
      C.netAct ν (A.filter fun v => v.1 = true) + C.netAct ν (B.filter fun v => v.1 = true) -
      C.netAct ν ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B) -
      C.netAct ν ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A) -
      C.netAct ν (A.filter fun a => C.Good B a) := by
  set E0 := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false
  set O0 := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false
  -- slab splits
  have split : ∀ S : Finset (Lab d), C.netAct ν S =
      C.netAct ν (S.filter fun v => v.1 = false) + C.netAct ν (S.filter fun v => v.1 = true) := by
    intro S
    rw [← netAct_union ν (disjoint_filter.mpr fun v _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by simp))]
    congr 1; ext v; simp only [mem_union, mem_filter]; cases v.1 <;> simp
  have hB0 : B.filter (fun v => v.1 = false) = O0 \ (O0 \ B) := by
    ext v; simp only [O0, mem_sdiff, mem_filter, mem_univ, true_and, not_and, not_not]
    constructor
    · rintro ⟨hv, h⟩; exact ⟨⟨(hN.hB v hv).1, (lpar_cases v).resolve_left (hN.hB v hv).2, h⟩, fun _ => hv⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2 h1, h1.2.2⟩
  have hA0 : A.filter (fun v => v.1 = false) = E0 \ (E0 \ A) := by
    ext v; simp only [E0, mem_sdiff, mem_filter, mem_univ, true_and, not_and, not_not]
    constructor
    · rintro ⟨hv, h⟩; exact ⟨⟨(hN.hA v hv).1, (hN.hA v hv).2, h⟩, fun _ => hv⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2 h1, h1.2.2⟩
  have hAb : C.netAct ν A = C.netAct ν (A.filter fun a => C.Cov a ∧ ¬ C.Good B a) +
      C.netAct ν (A.filter fun a => C.Good B a) := by
    rw [← netAct_union ν (disjoint_filter.mpr fun v _ h1 h2 => h1.2 h2)]
    congr 1; ext a; simp only [mem_union, mem_filter]
    constructor
    · intro h; by_cases hg : C.Good B a
      · exact Or.inr ⟨h, hg⟩
      · exact Or.inl ⟨h, by by_contra hc; exact hg (Or.inl hc), hg⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  -- slab zero is closed
  have hclosed : C.netAct ν (E0 ∪ O0) = 0 := by
    apply C.netAct_closed ν
    · intro v hv; rcases mem_union.mp hv with h | h <;> exact (mem_filter.mp h).2.1
    · intro v hv i ha
      have hs : v.1 = false := by rcases mem_union.mp hv with h | h <;> exact (mem_filter.mp h).2.2.2
      rcases lpar_cases (flipL (some i) v) with hl | hl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, ha, hl, hs⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ha, hl, hs⟩)
  have hEO : C.netAct ν (E0 ∪ O0) = C.netAct ν E0 + C.netAct ν O0 := by
    apply netAct_union
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (mem_filter.mp h1).2.2.1; have b := (mem_filter.mp h2).2.2.1
    rw [a] at b; exact absurd b (by decide)
  have sB := split B
  have sA := split A
  rw [hB0, netAct_sdiff ν sdiff_subset] at sB
  rw [hA0, netAct_sdiff ν sdiff_subset] at sA
  linarith

end ErasedChart

end X1362
