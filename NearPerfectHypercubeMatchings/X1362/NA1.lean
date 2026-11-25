import X1362.SurvCap

/-!
# Nominal assignments, I: the cut test with source demands and target caps

`X1362-proof.md` l. 2979–3006 ("Max-flow min-cut proves the claim").
**`na_assign`**: for arc caps `w ≥ 0`, target caps `u ≥ 0` and source demands
`dem ≥ 0` on a source set `X`, if every `S ⊆ X` has
`Σ_{x∈S} dem x ≤ Σ_y min(u y, Σ_{x∈S} w x y)`, there is an assignment `g ≤ w`
supported on `X` with source sums `dem` and target loads `≤ u`.
(The generalization of `capped_assign_w` to non-uniform demands and caps.)
-/

namespace X1362

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

open Classical in
/-- **The cut test with arc caps, source demands and target caps.** -/
theorem na_assign (w : A → B → ℝ) (hw : ∀ x y, 0 ≤ w x y) (u : B → ℝ) (hu : ∀ y, 0 ≤ u y)
    (dem : A → ℝ) (hdem : ∀ x, 0 ≤ dem x)
    (X : Finset A) (hcut : ∀ S ⊆ X, ∑ x ∈ S, dem x ≤ ∑ y, min (u y) (∑ x ∈ S, w x y)) :
    ∃ g : A → B → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ w x y) ∧
      (∀ x y, g x y ≠ 0 → x ∈ X) ∧ (∀ x ∈ X, ∑ y, g x y = dem x) ∧ (∀ y, ∑ x, g x y ≤ u y) := by
  let cap : Option (A ⊕ B) → Option (A ⊕ B) → ℝ := fun a c => match a, c with
    | some (Sum.inl x), some (Sum.inr y) => if x ∈ X then w x y else 0
    | some (Sum.inr y), none => u y
    | _, _ => 0
  let b : Option (A ⊕ B) → ℝ := fun a => match a with
    | some (Sum.inl x) => if x ∈ X then dem x else 0
    | some (Sum.inr _) => 0
    | none => -(∑ x ∈ X, dem x)
  have hcap : ∀ a c, 0 ≤ cap a c := by
    intro a c
    rcases a with _ | (x | y) <;> rcases c with _ | (x' | y') <;> simp only [cap] <;>
      first | exact le_rfl | exact hu _ | (split_ifs <;> first | exact hw _ _ | exact le_rfl)
  have hb : ∑ a, b a = 0 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have h1 : ∑ x : A, b (some (Sum.inl x)) = ∑ x ∈ X, dem x := by
      simp only [b]; rw [sum_ite_mem, univ_inter]
    have h2 : ∑ y : B, b (some (Sum.inr y)) = 0 := by simp only [b, sum_const_zero]
    rw [h1, h2]; simp only [b]; ring
  have hcutN : ∀ Q : Finset (Option (A ⊕ B)), ∑ a ∈ Q, b a ≤ ∑ a ∈ Q, ∑ c ∈ Qᶜ, cap a c := by
    intro Q
    set S : Finset A := X.filter fun x => some (Sum.inl x) ∈ Q
    have hlhs : ∑ a ∈ Q, b a = ∑ x ∈ S, dem x + (if none ∈ Q then -(∑ x ∈ X, dem x) else 0) := by
      have : ∑ a ∈ Q, b a = ∑ a, if a ∈ Q then b a else 0 := by rw [← sum_filter]; congr 1; ext; simp
      rw [this, Fintype.sum_option, Fintype.sum_sum_type]
      simp only [b]
      have h1 : ∑ x : A, (if some (Sum.inl x) ∈ Q then (if x ∈ X then dem x else 0) else 0) =
          ∑ x ∈ S, dem x := by
        rw [show (∑ x : A, (if some (Sum.inl x) ∈ Q then (if x ∈ X then dem x else 0) else 0)) =
          ∑ x : A, (if x ∈ S then dem x else 0) from sum_congr rfl fun x _ => by
            simp only [S, mem_filter]; split_ifs <;> simp_all]
        rw [sum_ite_mem, univ_inter]
      rw [h1]; simp only [ite_self, sum_const_zero, add_zero]; ring
    by_cases hn : none ∈ Q
    · rw [hlhs, if_pos hn]
      have : ∑ x ∈ S, dem x ≤ ∑ x ∈ X, dem x :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hdem x
      have h0 : 0 ≤ ∑ a ∈ Q, ∑ c ∈ Qᶜ, cap a c := sum_nonneg fun a _ => sum_nonneg fun c _ => hcap a c
      linarith
    · rw [hlhs, if_neg hn, add_zero]
      refine (hcut S (filter_subset _ _)).trans ?_
      let Lf : Option (A ⊕ B) → Option (A ⊕ B) → ℝ := fun a c => match a, c with
        | some (Sum.inr y), none => if some (Sum.inr y) ∈ Q then u y else 0
        | some (Sum.inl x), some (Sum.inr y) => if x ∈ S ∧ some (Sum.inr y) ∉ Q then w x y else 0
        | _, _ => 0
      have hL : ∀ a c, Lf a c ≤ if a ∈ Q ∧ c ∉ Q then cap a c else 0 := by
        have hz : ∀ a c, (0 : ℝ) ≤ if a ∈ Q ∧ c ∉ Q then cap a c else 0 := fun a c => by
          split_ifs <;> first | exact hcap a c | exact le_rfl
        intro a c
        rcases a with _ | (x | y)
        · exact hz _ _
        · rcases c with _ | (x' | y')
          · exact hz _ _
          · exact hz _ _
          · show (if x ∈ S ∧ some (Sum.inr y') ∉ Q then w x y' else 0) ≤ _
            by_cases h : x ∈ S ∧ some (Sum.inr y') ∉ Q
            · have hx := mem_filter.mp h.1
              rw [if_pos h, if_pos ⟨hx.2, h.2⟩]
              show w x y' ≤ if x ∈ X then w x y' else 0
              rw [if_pos hx.1]
            · rw [if_neg h]; exact hz _ _
        · rcases c with _ | (x' | y')
          · show (if some (Sum.inr y) ∈ Q then u y else 0) ≤ _
            by_cases h : some (Sum.inr y) ∈ Q
            · rw [if_pos h, if_pos ⟨h, hn⟩]
            · rw [if_neg h]; exact hz _ _
          · exact hz _ _
          · exact hz _ _
      have hsum : ∑ a, ∑ c, Lf a c ≤ ∑ a ∈ Q, ∑ c ∈ Qᶜ, cap a c := by
        rw [← ErasedChart.sum_cut_eq]
        exact sum_le_sum fun a _ => sum_le_sum fun c _ => hL a c
      have hval : ∑ a, ∑ c, Lf a c = ∑ y : B, (if some (Sum.inr y) ∈ Q then u y else 0) +
          ∑ x : A, ∑ y : B, (if x ∈ S ∧ some (Sum.inr y) ∉ Q then w x y else 0) := by
        simp only [Fintype.sum_option, Fintype.sum_sum_type, Lf, sum_const_zero, add_zero, zero_add]
        ring
      refine le_trans ?_ (hval ▸ hsum)
      rw [sum_comm (s := (univ : Finset A)), ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : some (Sum.inr y) ∈ Q
      · rw [if_pos hy]
        have : ∑ x : A, (if x ∈ S ∧ some (Sum.inr y) ∉ Q then w x y else 0) = 0 :=
          sum_eq_zero fun x _ => by rw [if_neg (fun h => h.2 hy)]
        rw [this, add_zero]; exact min_le_left _ _
      · rw [if_neg hy, zero_add]
        have : ∑ x : A, (if x ∈ S ∧ some (Sum.inr y) ∉ Q then w x y else 0) = ∑ x ∈ S, w x y := by
          rw [← sum_filter]
          exact sum_congr (by ext x; simp [hy]) fun _ _ => rfl
        rw [this]; exact min_le_right _ _
  obtain ⟨f, hf0, hfc, hfd⟩ := gale_real cap hcap b hb hcutN
  have fz : ∀ a c, cap a c = 0 → f a c = 0 := fun a c h => le_antisymm (h ▸ hfc a c) (hf0 a c)
  refine ⟨fun x y => f (some (Sum.inl x)) (some (Sum.inr y)), fun x y => hf0 _ _, fun x y => ?_, ?_, ?_, ?_⟩
  · refine (hfc _ _).trans ?_
    simp only [cap]; split_ifs <;> first | exact le_rfl | exact hw _ _
  · intro x y h
    by_contra h'
    exact h (fz _ _ (by simp only [cap]; rw [if_neg h']))
  · intro x hx
    have h := hfd (some (Sum.inl x))
    unfold rdiv at h
    simp only [Fintype.sum_option, Fintype.sum_sum_type] at h
    have z1 : f (some (Sum.inl x)) none = 0 := fz _ _ rfl
    have z2 : ∀ x', f (some (Sum.inl x)) (some (Sum.inl x')) = 0 := fun x' => fz _ _ rfl
    have z3 : f none (some (Sum.inl x)) = 0 := fz _ _ rfl
    have z4 : ∀ x', f (some (Sum.inl x')) (some (Sum.inl x)) = 0 := fun x' => fz _ _ rfl
    have z5 : ∀ y, f (some (Sum.inr y)) (some (Sum.inl x)) = 0 := fun y => fz _ _ rfl
    simp only [z1, z2, z3, z4, z5, sum_const_zero, zero_add, add_zero, sub_zero, b, if_pos hx] at h
    exact h
  · intro y
    have h := hfd (some (Sum.inr y))
    unfold rdiv at h
    simp only [Fintype.sum_option, Fintype.sum_sum_type] at h
    have z1 : ∀ x', f (some (Sum.inr y)) (some (Sum.inl x')) = 0 := fun x' => fz _ _ rfl
    have z2 : ∀ y', f (some (Sum.inr y)) (some (Sum.inr y')) = 0 := fun y' => fz _ _ rfl
    have z3 : f none (some (Sum.inr y)) = 0 := fz _ _ rfl
    have z4 : ∀ y', f (some (Sum.inr y')) (some (Sum.inr y)) = 0 := fun y' => fz _ _ rfl
    simp only [z1, z2, z3, z4, sum_const_zero, zero_add, add_zero, b] at h
    have hcu : f (some (Sum.inr y)) none ≤ u y := hfc _ _
    linarith

end X1362
