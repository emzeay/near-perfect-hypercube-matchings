import X1362.SurvReady

/-!
# Combining the four source classes

`X1362-proof.md` l. 3439–3446: apply the assignment to each source parity in
each `j`-slab; the four target classes are disjoint because each arc is
transverse and joins opposite parities, so the union is an assignment from
the whole source set with the same caps (**`combine_classes`**).
-/

namespace X1362

open Finset

variable {n : ℕ}

open Classical in
/-- **Combining the four classes.** -/
theorem combine_classes (j : Fin n) {κ u dem : ℝ} (A : Finset (Cube n))
    (P : Cube n → Cube n → Prop)
    (hcl : ∀ (s p : Bool) (X : Finset (Cube n)), X ⊆ A → (∀ x ∈ X, x j = s ∧ decide (IsEven x) = p) →
      ∃ g : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph n).Adj x y ∧ y j = x j ∧ P x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u)) :
    ∃ G : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ G x y) ∧ (∀ x y, G x y ≤ κ) ∧
      (∀ x y, G x y ≠ 0 → x ∈ A ∧ (cubeGraph n).Adj x y ∧ y j = x j ∧ P x y) ∧
      (∀ x ∈ A, ∑ y, G x y = dem) ∧ (∀ y, ∑ x, G x y ≤ u) := by
  set cls : Bool → Bool → Finset (Cube n) := fun s p => A.filter fun x => x j = s ∧ decide (IsEven x) = p
  choose g hg0 hgκ hgs hgo hgi using fun s p => hcl s p (cls s p) (filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2)
  -- the class of a label
  set G : Cube n → Cube n → ℝ := fun x y => g (x j) (decide (IsEven x)) x y
  have hrow : ∀ s p x y, g s p x y ≠ 0 → x j = s ∧ decide (IsEven x) = p := fun s p x y h =>
    (Finset.mem_filter.mp (hgs s p x y h).1).2
  -- a label `y` receives only from the class `(y j, ¬ parity y)`
  have hpar : ∀ x y : Cube n, (cubeGraph n).Adj x y → decide (IsEven x) = !decide (IsEven y) := by
    intro x y h
    obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h
    have := isEven_flip i x
    by_cases hx : IsEven x <;> simp_all
  refine ⟨G, fun x y => hg0 _ _ x y, fun x y => hgκ _ _ x y, fun x y h => ?_, fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hgs _ _ x y h
    exact ⟨(Finset.mem_filter.mp h1).1, h2, h3, h4⟩
  · exact hgo _ _ x (Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩)
  · calc ∑ x, G x y = ∑ x, g (y j) (!decide (IsEven y)) x y := by
          apply sum_congr rfl; intro x _
          by_cases hne : G x y = 0
          · rw [hne]
            by_contra h'
            have h'' : g (y j) (!decide (IsEven y)) x y ≠ 0 := fun e => h' e.symm
            obtain ⟨hx1, hx2⟩ := hrow _ _ x y h''
            apply h''; rw [← hx1, ← hx2]; exact hne
          · obtain ⟨-, hadj, hyj, -⟩ := hgs _ _ x y hne
            show g (x j) (decide (IsEven x)) x y = g (y j) (!decide (IsEven y)) x y
            rw [hyj, hpar x y hadj]
      _ ≤ u := hgi _ _ y

end X1362
