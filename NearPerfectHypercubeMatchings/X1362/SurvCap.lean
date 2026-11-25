import X1362.CapAssign

/-!
# Survivor capacity: capped sums

`X1362-proof.md` l. 3036–3062 and 3133–3161.

* **`capped_assign_w`**: the cut test with individual arc caps `w ≥ 0`: if
  every `S ⊆ X` has `Σ_y min(u, Σ_{x∈S} w x y) ≥ dem·|S|`, there is an
  assignment `g ≤ w` with source sums `dem` and target loads `≤ u`.
* **`minZ_small`**, **`minZ_incr`**: a minimizer `Z` of `g_T(S) - (1+4e)|S|`
  over a cardinality range has `|Z| ≤ |T|/(4e)` and increments
  `g_T(Z ∪ X) - g_T(Z) ≥ (1+4e)|X \ Z|`.
* **`mixed_capacity`**: sampled weights on the `Z`-part together with the
  capped increments of the rest give the capacity bound
  `dZ |S ∩ Z| + d' |S \ Z|`.
-/

namespace X1362

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The capped capacity with arc weights. -/
noncomputable def capW (w : A → B → ℝ) (u : ℝ) (S : Finset A) : ℝ := ∑ y, min u (∑ x ∈ S, w x y)

open Classical in
/-- **The cut test with arc caps.** -/
theorem capped_assign_w (w : A → B → ℝ) (hw : ∀ x y, 0 ≤ w x y) {u dem : ℝ} (hu : 0 ≤ u) (hdem : 0 ≤ dem)
    (X : Finset A) (hcut : ∀ S ⊆ X, dem * S.card ≤ capW w u S) :
    ∃ g : A → B → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ w x y) ∧
      (∀ x y, g x y ≠ 0 → x ∈ X) ∧ (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u) := by
  let cap : Option (A ⊕ B) → Option (A ⊕ B) → ℝ := fun a c => match a, c with
    | some (Sum.inl x), some (Sum.inr y) => if x ∈ X then w x y else 0
    | some (Sum.inr _), none => u
    | _, _ => 0
  let b : Option (A ⊕ B) → ℝ := fun a => match a with
    | some (Sum.inl x) => if x ∈ X then dem else 0
    | some (Sum.inr _) => 0
    | none => -(dem * X.card)
  have hcap : ∀ a c, 0 ≤ cap a c := by
    intro a c
    rcases a with _ | (x | y) <;> rcases c with _ | (x' | y') <;> simp only [cap] <;>
      first | exact le_rfl | exact hu | (split_ifs <;> first | exact hw _ _ | exact le_rfl)
  have hb : ∑ a, b a = 0 := by
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have h1 : ∑ x : A, b (some (Sum.inl x)) = dem * X.card := by
      simp only [b]; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ y : B, b (some (Sum.inr y)) = 0 := by simp only [b, sum_const_zero]
    rw [h1, h2]; simp only [b]; ring
  have hcutN : ∀ Q : Finset (Option (A ⊕ B)), ∑ a ∈ Q, b a ≤ ∑ a ∈ Q, ∑ c ∈ Qᶜ, cap a c := by
    intro Q
    set S : Finset A := X.filter fun x => some (Sum.inl x) ∈ Q
    have hlhs : ∑ a ∈ Q, b a = dem * S.card + (if none ∈ Q then -(dem * X.card) else 0) := by
      have : ∑ a ∈ Q, b a = ∑ a, if a ∈ Q then b a else 0 := by rw [← sum_filter]; congr 1; ext; simp
      rw [this, Fintype.sum_option, Fintype.sum_sum_type]
      simp only [b]
      have h1 : ∑ x : A, (if some (Sum.inl x) ∈ Q then (if x ∈ X then dem else 0) else 0) = dem * S.card := by
        rw [show (∑ x : A, (if some (Sum.inl x) ∈ Q then (if x ∈ X then dem else 0) else 0)) =
          ∑ x : A, (if x ∈ S then dem else 0) from sum_congr rfl fun x _ => by
            simp only [S, mem_filter]; split_ifs <;> simp_all]
        rw [← sum_filter]; simp [mul_comm]
      rw [h1]; simp only [ite_self, sum_const_zero, add_zero]; ring
    by_cases hn : none ∈ Q
    · rw [hlhs, if_pos hn]
      have : (S.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card (filter_subset _ _)
      have h0 : 0 ≤ ∑ a ∈ Q, ∑ c ∈ Qᶜ, cap a c := sum_nonneg fun a _ => sum_nonneg fun c _ => hcap a c
      nlinarith
    · rw [hlhs, if_neg hn, add_zero]
      refine (hcut S (filter_subset _ _)).trans ?_
      let Lf : Option (A ⊕ B) → Option (A ⊕ B) → ℝ := fun a c => match a, c with
        | some (Sum.inr y), none => if some (Sum.inr y) ∈ Q then u else 0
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
          · show (if some (Sum.inr y) ∈ Q then u else 0) ≤ _
            by_cases h : some (Sum.inr y) ∈ Q
            · rw [if_pos h, if_pos ⟨h, hn⟩]
            · rw [if_neg h]; exact hz _ _
          · exact hz _ _
          · exact hz _ _
      have hsum : ∑ a, ∑ c, Lf a c ≤ ∑ a ∈ Q, ∑ c ∈ Qᶜ, cap a c := by
        rw [← ErasedChart.sum_cut_eq]
        exact sum_le_sum fun a _ => sum_le_sum fun c _ => hL a c
      have hval : ∑ a, ∑ c, Lf a c = ∑ y : B, (if some (Sum.inr y) ∈ Q then u else 0) +
          ∑ x : A, ∑ y : B, (if x ∈ S ∧ some (Sum.inr y) ∉ Q then w x y else 0) := by
        simp only [Fintype.sum_option, Fintype.sum_sum_type, Lf, sum_const_zero, add_zero, zero_add]
        ring
      refine le_trans ?_ (hval ▸ hsum)
      unfold capW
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
    have hcu : f (some (Sum.inr y)) none ≤ u := hfc _ _
    linarith

/-! ## The minimizing set -/

/-- **A minimizer is small.** -/
theorem minZ_small {gT g0 : Finset A → ℝ} {Tc e : ℝ} (he : 0 < e) {Z : Finset A}
    (hmin : gT Z - (1 + 4 * e) * Z.card ≤ 0) (hint : (1 + 8 * e) * Z.card ≤ g0 Z)
    (hloss : g0 Z - gT Z ≤ Tc) : (Z.card : ℝ) ≤ Tc / (4 * e) := by
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma card_union_sdiff' (Z X : Finset A) : ((Z ∪ X).card : ℝ) = Z.card + (X \ Z).card := by
  rw [← union_sdiff_self_eq_union, card_union_of_disjoint disjoint_sdiff]; push_cast; ring

/-- **Increments of a minimizer.** -/
theorem minZ_incr {g : Finset A → ℝ} {e : ℝ} {Z X : Finset A}
    (hmin : g Z - (1 + 4 * e) * Z.card ≤ g (Z ∪ X) - (1 + 4 * e) * (Z ∪ X).card) :
    (1 + 4 * e) * (X \ Z).card ≤ g (Z ∪ X) - g Z := by
  rw [card_union_sdiff'] at hmin; linarith

lemma min_incr {u a A b : ℝ} (haA : a ≤ A) (hA : A ≤ u) (hb : 0 ≤ b) :
    min u (A + b) - A ≤ min u (a + b) - a := by
  simp only [min_def]; split_ifs <;> linarith

lemma min_min_incr {u t b : ℝ} (hb : 0 ≤ b) :
    min u (min u t + b) - min u t = min u (t + b) - min u t := by
  simp only [min_def]; split_ifs <;> linarith

open Classical in
/-- **The mixed capacity bound.** -/
theorem mixed_capacity (adj : A → B → Prop) {κ u dZ d' : ℝ} (hκ : 0 ≤ κ) (Z X : Finset A)
    (wZ : A → B → ℝ) (hw0 : ∀ x y, 0 ≤ wZ x y) (hwκ : ∀ x y, wZ x y ≤ if adj x y then κ else 0)
    (hin : ∀ y, ∑ x ∈ Z, wZ x y ≤ u) (hout : ∀ x ∈ Z, dZ ≤ ∑ y, wZ x y)
    (hinc : ∀ X' ⊆ X \ Z, d' * X'.card ≤ ∑ y, (min u (κ * (Z.filter fun x => adj x y).card +
      κ * (X'.filter fun x => adj x y).card) - min u (κ * (Z.filter fun x => adj x y).card))) :
    ∀ S ⊆ X, dZ * (S ∩ Z).card + d' * (S \ Z).card ≤
      capW (fun x y => if x ∈ Z then wZ x y else if adj x y then κ else 0) u S := by
  intro S hS
  unfold capW
  set a : B → ℝ := fun y => ∑ x ∈ S ∩ Z, wZ x y
  set bb : B → ℝ := fun y => κ * ((S \ Z).filter fun x => adj x y).card
  set At : B → ℝ := fun y => min u (κ * (Z.filter fun x => adj x y).card)
  have hsplit : ∀ y, ∑ x ∈ S, (if x ∈ Z then wZ x y else if adj x y then κ else 0) = a y + bb y := by
    intro y
    rw [← sum_filter_add_sum_filter_not S (fun x => x ∈ Z)]
    congr 1
    · rw [show S.filter (fun x => x ∈ Z) = S ∩ Z from (by ext x; simp)]
      exact sum_congr rfl fun x hx => by rw [if_pos (mem_inter.mp hx).2]
    · rw [show S.filter (fun x => x ∉ Z) = S \ Z from (by ext x; simp)]
      simp only [bb]
      rw [sum_congr rfl fun x hx => if_neg (mem_sdiff.mp hx).2, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have ha_le : ∀ y, a y ≤ At y := by
    intro y
    refine le_min ?_ ?_
    · exact (sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => hw0 x y).trans (hin y)
    · calc a y ≤ ∑ x ∈ S ∩ Z, (if adj x y then κ else 0) := sum_le_sum fun x _ => hwκ x y
        _ ≤ ∑ x ∈ Z, (if adj x y then κ else 0) :=
            sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => by split_ifs <;> linarith
        _ = κ * (Z.filter fun x => adj x y).card := by rw [← sum_filter]; simp [mul_comm]
  have hAu : ∀ y, At y ≤ u := fun y => min_le_left _ _
  have hb0 : ∀ y, 0 ≤ bb y := fun y => by simp only [bb]; positivity
  have hpt : ∀ y, a y + (min u (κ * (Z.filter fun x => adj x y).card + bb y) -
      min u (κ * (Z.filter fun x => adj x y).card)) ≤ min u (a y + bb y) := by
    intro y
    have h1 := min_incr (ha_le y) (hAu y) (hb0 y)
    have h2 := min_min_incr (u := u) (t := κ * (Z.filter fun x => adj x y).card) (hb0 y)
    simp only [At] at h1
    linarith
  have hsum : ∑ y, a y + ∑ y, (min u (κ * (Z.filter fun x => adj x y).card + bb y) -
      min u (κ * (Z.filter fun x => adj x y).card)) ≤ ∑ y, min u (∑ x ∈ S, (if x ∈ Z then wZ x y else
      if adj x y then κ else 0)) := by
    rw [← sum_add_distrib]; exact sum_le_sum fun y _ => by rw [hsplit]; exact hpt y
  have hA : dZ * (S ∩ Z).card ≤ ∑ y, a y := by
    simp only [a]; rw [sum_comm]
    calc dZ * (S ∩ Z).card = ∑ x ∈ S ∩ Z, dZ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun x hx => hout x (mem_inter.mp hx).2
  have hB := hinc (S \ Z) (sdiff_subset_sdiff hS le_rfl)
  linarith

end X1362
