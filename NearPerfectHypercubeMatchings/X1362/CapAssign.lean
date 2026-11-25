import X1362.GaleReal
import X1362.T13Pay

/-!
# The capped cut test

`X1362-proof.md` l. 3155–3161 ("the cut test gives the required unit
assignment"). For a bipartite adjacency between sources `A` and targets `B`,
arc caps `κ` and target caps `u`: if every subset `S` of a source set `X`
has capped capacity `Σ_y min(u, κ·deg_S y) ≥ dem·|S|`, then there is an
assignment `g` with `Σ_y g x y = dem` on `X`, `Σ_x g x y ≤ u`, `0 ≤ g ≤ κ`,
supported on adjacent pairs from `X` (**`capped_assign`**). The proof is
Gale's theorem on the network with a sink.
-/

namespace X1362

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

open Classical in
/-- The capped capacity of a source set. -/
noncomputable def capC (adj : A → B → Prop) (κ u : ℝ) (S : Finset A) : ℝ :=
  ∑ y, min u (κ * (S.filter fun x => adj x y).card)

open Classical in
/-- **The capped cut test.** -/
theorem capped_assign (adj : A → B → Prop) {κ u dem : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hdem : 0 ≤ dem)
    (X : Finset A) (hcut : ∀ S ⊆ X, dem * S.card ≤ capC adj κ u S) :
    ∃ g : A → B → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
      (∀ x y, g x y ≠ 0 → x ∈ X ∧ adj x y) ∧ (∀ x ∈ X, ∑ y, g x y = dem) ∧
      (∀ y, ∑ x, g x y ≤ u) := by
  -- the network on `Option (A ⊕ B)`, with `none` the sink
  let cap : Option (A ⊕ B) → Option (A ⊕ B) → ℝ := fun a c => match a, c with
    | some (Sum.inl x), some (Sum.inr y) => if x ∈ X ∧ adj x y then κ else 0
    | some (Sum.inr _), none => u
    | _, _ => 0
  let b : Option (A ⊕ B) → ℝ := fun a => match a with
    | some (Sum.inl x) => if x ∈ X then dem else 0
    | some (Sum.inr _) => 0
    | none => -(dem * X.card)
  have hcap : ∀ a c, 0 ≤ cap a c := by
    intro a c
    rcases a with _ | (x | y) <;> rcases c with _ | (x' | y') <;> simp only [cap] <;>
      first | exact le_rfl | exact hu | (split_ifs <;> first | exact hκ | exact le_rfl)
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
    have hrhs0 : 0 ≤ ∑ a ∈ Q, ∑ c ∈ Qᶜ, cap a c := sum_nonneg fun a _ => sum_nonneg fun c _ => hcap a c
    by_cases hn : none ∈ Q
    · rw [hlhs, if_pos hn]
      have : (S.card : ℝ) ≤ X.card := by exact_mod_cast card_le_card (filter_subset _ _)
      nlinarith
    · rw [hlhs, if_neg hn, add_zero]
      refine (hcut S (filter_subset _ _)).trans ?_
      let Lf : Option (A ⊕ B) → Option (A ⊕ B) → ℝ := fun a c => match a, c with
        | some (Sum.inr y), none => if some (Sum.inr y) ∈ Q then u else 0
        | some (Sum.inl x), some (Sum.inr y) => if x ∈ S ∧ some (Sum.inr y) ∉ Q ∧ adj x y then κ else 0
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
          · show (if x ∈ S ∧ some (Sum.inr y') ∉ Q ∧ adj x y' then κ else 0) ≤ _
            by_cases h : x ∈ S ∧ some (Sum.inr y') ∉ Q ∧ adj x y'
            · have hx := mem_filter.mp h.1
              rw [if_pos h, if_pos ⟨hx.2, h.2.1⟩]
              show κ ≤ if x ∈ X ∧ adj x y' then κ else 0
              rw [if_pos ⟨hx.1, h.2.2⟩]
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
          ∑ x : A, ∑ y : B, (if x ∈ S ∧ some (Sum.inr y) ∉ Q ∧ adj x y then κ else 0) := by
        simp only [Fintype.sum_option, Fintype.sum_sum_type, Lf, sum_const_zero, add_zero, zero_add]
        ring
      refine le_trans ?_ (hval ▸ hsum)
      unfold capC
      rw [sum_comm (s := (univ : Finset A)), ← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : some (Sum.inr y) ∈ Q
      · rw [if_pos hy]
        have : ∑ x : A, (if x ∈ S ∧ some (Sum.inr y) ∉ Q ∧ adj x y then κ else 0) = 0 :=
          sum_eq_zero fun x _ => by rw [if_neg (fun h => h.2.1 hy)]
        rw [this, add_zero]; exact min_le_left _ _
      · rw [if_neg hy, zero_add]
        have : ∑ x : A, (if x ∈ S ∧ some (Sum.inr y) ∉ Q ∧ adj x y then κ else 0) =
            κ * (S.filter fun x => adj x y).card := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
          have hs : (univ.filter fun a => a ∈ S ∧ some (Sum.inr y) ∉ Q ∧ adj a y) = S.filter fun x => adj x y := by
            ext a; simp [hy]
          rw [hs]
        rw [this]; exact min_le_right _ _
  obtain ⟨f, hf0, hfc, hfd⟩ := gale_real cap hcap b hb hcutN
  have fz : ∀ a c, cap a c = 0 → f a c = 0 := fun a c h => le_antisymm (h ▸ hfc a c) (hf0 a c)
  refine ⟨fun x y => f (some (Sum.inl x)) (some (Sum.inr y)), fun x y => hf0 _ _, fun x y => ?_, ?_, ?_, ?_⟩
  · refine (hfc _ _).trans ?_
    simp only [cap]; split_ifs <;> first | exact le_rfl | exact hκ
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

end X1362
