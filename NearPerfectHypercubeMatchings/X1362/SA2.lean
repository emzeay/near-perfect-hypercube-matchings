import X1362.SA1

/-!
# Survivor capacity: the final strict assignment

`X1362-proof.md` l. 3123–3160. Sources of the minimizing set `Z` carry tested
weights `wZ` (supported on the allowed adjacency `adj' ≤ adj`, arc cap `κ`,
columns `≤ u` and rows `≥ dZ`); a new source `x ∉ Z` uses its allowed arcs at
the arc cap `κ`, and loses at most `ℓ` arcs of `adj` to targets outside `Tb`
(deleted reserve targets and forbidden partner arcs). On each target the
increment of a capped sum is decreasing in the mass already present
(`min_incr`), and the capped sum is `1`-Lipschitz in the deleted mass, so
every `S ⊆ X` has capacity `dZ |S ∩ Z| + (1 + 4e - κℓ) |S \ Z|`
(**`final_capacity`**). The cut test then gives the assignment
(**`final_assign`**). **`restrict_weights`** restricts weights `≤ κ[adj]` to
`adj'` at a loss of `κ ℓZ` per source.
-/

namespace X1362

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

open Classical in
/-- The mixed arc weights: tested weights on `Z`, allowed arcs at cap `κ` elsewhere. -/
noncomputable def wMix (adj' : A → B → Prop) (κ : ℝ) (Z : Finset A) (wZ : A → B → ℝ) (x : A) (y : B) : ℝ :=
  if x ∈ Z then wZ x y else if adj' x y then κ else 0

lemma lip_min {u a b b' : ℝ} (hb : b' ≤ b) : min u (a + b) - (b - b') ≤ min u (a + b') := by
  simp only [min_def]; split_ifs <;> linarith

omit [Fintype A] in
open Classical in
/-- **The capacity of the final source sets.** -/
theorem final_capacity (adj adj' : A → B → Prop) (hsub : ∀ x y, adj' x y → adj x y)
    {κ u e ℓ dZ : ℝ} (hκ : 0 ≤ κ) (Tb : Finset B) (sBig : ℕ) (Z X : Finset A)
    (hX : (Z ∪ X).card ≤ sBig)
    (hincr : ∀ X' : Finset A, (Z ∪ X').card ≤ sBig →
      (1 + 4 * e) * (X' \ Z).card ≤ gT adj κ u Tb (Z ∪ X') - gT adj κ u Tb Z)
    (wZ : A → B → ℝ) (hw0 : ∀ x y, 0 ≤ wZ x y) (hwκ : ∀ x y, wZ x y ≤ if adj x y then κ else 0)
    (hin : ∀ y, ∑ x ∈ Z ∩ X, wZ x y ≤ u) (hout : ∀ x ∈ Z ∩ X, dZ ≤ ∑ y, wZ x y)
    (hloss : ∀ x ∈ X \ Z, ((Tbᶜ.filter fun y => adj x y ∧ ¬ adj' x y).card : ℝ) ≤ ℓ) :
    ∀ S ⊆ X, dZ * (S ∩ Z).card + (1 + 4 * e - κ * ℓ) * (S \ Z).card ≤ capW (wMix adj' κ Z wZ) u S := by
  intro S hS
  unfold capW
  let ind : Prop → ℝ := fun p => if p then 1 else 0
  set a : B → ℝ := fun y => ∑ x ∈ S ∩ Z, wZ x y
  set b : B → ℝ := fun y => κ * ∑ x ∈ S \ Z, ind (adj x y)
  set b' : B → ℝ := fun y => κ * ∑ x ∈ S \ Z, ind (adj' x y)
  set c : B → ℝ := fun y => κ * ((Z.filter fun x => adj x y).card : ℝ)
  have hind0 : ∀ p, 0 ≤ ind p := fun p => by simp only [ind]; split_ifs <;> norm_num
  have hsplit : ∀ y, ∑ x ∈ S, wMix adj' κ Z wZ x y = a y + b' y := by
    intro y
    rw [← sum_filter_add_sum_filter_not S (fun x => x ∈ Z)]
    congr 1
    · rw [show S.filter (fun x => x ∈ Z) = S ∩ Z from (by ext x; simp)]
      exact sum_congr rfl fun x hx => by simp only [wMix, (mem_inter.mp hx).2, ↓reduceIte]
    · rw [show S.filter (fun x => x ∉ Z) = S \ Z from (by ext x; simp)]
      simp only [b', mul_sum]
      exact sum_congr rfl fun x hx => by
        simp only [wMix, (mem_sdiff.mp hx).2, ↓reduceIte, ind]; split_ifs <;> ring
  have ha_u : ∀ y, a y ≤ u := fun y =>
    (sum_le_sum_of_subset_of_nonneg (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,
      hS (mem_inter.mp hx).1⟩) fun x _ _ => hw0 x y).trans (hin y)
  have ha_c : ∀ y, a y ≤ c y := fun y =>
    calc a y ≤ ∑ x ∈ S ∩ Z, (if adj x y then κ else 0) := sum_le_sum fun x _ => hwκ x y
      _ ≤ ∑ x ∈ Z, (if adj x y then κ else 0) :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun x _ _ => by split_ifs <;> linarith
      _ = c y := by rw [← sum_filter]; simp [c, mul_comm]
  have ha_le : ∀ y, a y ≤ min u (c y) := fun y => le_min (ha_u y) (ha_c y)
  have hb0 : ∀ y, 0 ≤ b y := fun y => mul_nonneg hκ (sum_nonneg fun x _ => hind0 _)
  have hb'0 : ∀ y, 0 ≤ b' y := fun y => mul_nonneg hκ (sum_nonneg fun x _ => hind0 _)
  have hbb' : ∀ y, b y - b' y = κ * ∑ x ∈ S \ Z, ind (adj x y ∧ ¬ adj' x y) := by
    intro y
    simp only [b, b', ← mul_sub, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp only [ind]
    by_cases h1 : adj' x y
    · simp [h1, hsub x y h1]
    · simp [h1]
  have hbb'0 : ∀ y, b' y ≤ b y := fun y => by
    have := hbb' y
    have : 0 ≤ κ * ∑ x ∈ S \ Z, ind (adj x y ∧ ¬ adj' x y) :=
      mul_nonneg hκ (sum_nonneg fun x _ => hind0 _)
    linarith
  -- pointwise bounds
  have hpt1 : ∀ y, a y ≤ min u (a y + b' y) := fun y => le_min (ha_u y) (by linarith [hb'0 y])
  have hpt2 : ∀ y, a y + (min u (c y + b y) - min u (c y)) - (b y - b' y) ≤ min u (a y + b' y) := by
    intro y
    have h1 := min_incr (ha_le y) (min_le_left _ _) (hb0 y)
    have h2 := min_min_incr (u := u) (t := c y) (hb0 y)
    have h3 := lip_min (u := u) (a := a y) (hbb'0 y)
    linarith
  -- the increment of the capped sum on the targets outside `Tb`
  have hcard : ∀ y, κ * (((Z ∪ S).filter fun x => adj x y).card : ℝ) = c y + b y := by
    intro y
    rw [← union_sdiff_self_eq_union, filter_union,
      card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff)]
    simp only [c, b, ind]
    rw [sum_boole]; push_cast; ring
  have hinc := hincr S ((card_le_card (union_subset_union le_rfl hS)).trans hX)
  have hgT : gT adj κ u Tb (Z ∪ S) - gT adj κ u Tb Z = ∑ y ∈ Tbᶜ, (min u (c y + b y) - min u (c y)) := by
    unfold gT; rw [← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by rw [hcard y]
  -- the deleted mass
  have hdel : ∑ y ∈ Tbᶜ, (b y - b' y) ≤ κ * ℓ * (S \ Z).card := by
    simp only [hbb', ← mul_sum]
    rw [sum_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hκ
    calc ∑ x ∈ S \ Z, ∑ y ∈ Tbᶜ, ind (adj x y ∧ ¬ adj' x y) ≤ ∑ _x ∈ S \ Z, ℓ := by
          refine sum_le_sum fun x hx => ?_
          have := hloss x (sdiff_subset_sdiff hS le_rfl hx)
          simp only [ind]
          rw [natCast_card_filter] at this
          convert this using 3
      _ = ℓ * (S \ Z).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have hA : dZ * (S ∩ Z).card ≤ ∑ y, a y := by
    simp only [a]; rw [sum_comm]
    calc dZ * (S ∩ Z).card = ∑ x ∈ S ∩ Z, dZ := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun x hx =>
          hout x (mem_inter.mpr ⟨(mem_inter.mp hx).2, hS (mem_inter.mp hx).1⟩)
  have hTot : ∑ y, a y + ∑ y ∈ Tbᶜ, (min u (c y + b y) - min u (c y)) - ∑ y ∈ Tbᶜ, (b y - b' y) ≤
      ∑ y, min u (∑ x ∈ S, wMix adj' κ Z wZ x y) := by
    simp only [hsplit]
    rw [← sum_add_sum_compl Tb (fun y => a y), ← sum_add_sum_compl Tb (fun y => min u (a y + b' y))]
    have e1 : ∑ y ∈ Tb, a y ≤ ∑ y ∈ Tb, min u (a y + b' y) := sum_le_sum fun y _ => hpt1 y
    have e2 : ∑ y ∈ Tbᶜ, a y + ∑ y ∈ Tbᶜ, (min u (c y + b y) - min u (c y)) -
        ∑ y ∈ Tbᶜ, (b y - b' y) ≤ ∑ y ∈ Tbᶜ, min u (a y + b' y) := by
      rw [← sum_add_distrib, ← sum_sub_distrib]; exact sum_le_sum fun y _ => hpt2 y
    linarith
  have hmul : (1 + 4 * e - κ * ℓ) * (S \ Z).card = (1 + 4 * e) * (S \ Z).card - κ * ℓ * (S \ Z).card := by
    ring
  linarith

omit [Fintype A] in
lemma card_inter_sdiff_real (S Z : Finset A) : (S.card : ℝ) = (S ∩ Z).card + (S \ Z).card := by
  rw [← card_inter_add_card_sdiff S Z]; push_cast; ring

open Classical in
/-- **The final strict assignment.** Every source of `X` gets demand `dem`, at
arc cap `κ`, along allowed arcs, with target loads `≤ u`. -/
theorem final_assign (adj adj' : A → B → Prop) (hsub : ∀ x y, adj' x y → adj x y)
    {κ u e ℓ dZ dem : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u) (Tb : Finset B) (sBig : ℕ) (Z X : Finset A)
    (hX : (Z ∪ X).card ≤ sBig)
    (hincr : ∀ X' : Finset A, (Z ∪ X').card ≤ sBig →
      (1 + 4 * e) * (X' \ Z).card ≤ gT adj κ u Tb (Z ∪ X') - gT adj κ u Tb Z)
    (wZ : A → B → ℝ) (hw0 : ∀ x y, 0 ≤ wZ x y) (hwκ : ∀ x y, wZ x y ≤ if adj' x y then κ else 0)
    (hin : ∀ y, ∑ x ∈ Z ∩ X, wZ x y ≤ u) (hout : ∀ x ∈ Z ∩ X, dZ ≤ ∑ y, wZ x y)
    (hloss : ∀ x ∈ X \ Z, ((Tbᶜ.filter fun y => adj x y ∧ ¬ adj' x y).card : ℝ) ≤ ℓ)
    (hdem0 : 0 ≤ dem) (hdemZ : dem ≤ dZ) (hdemX : dem ≤ 1 + 4 * e - κ * ℓ) :
    ∃ g : A → B → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
      (∀ x y, g x y ≠ 0 → x ∈ X ∧ adj' x y) ∧ (∀ x ∈ X, ∑ y, g x y = dem) ∧
      (∀ y, ∑ x, g x y ≤ u) := by
  have hwκA : ∀ x y, wZ x y ≤ if adj x y then κ else 0 := fun x y => by
    have := hwκ x y
    by_cases h : adj' x y
    · simp only [h, ↓reduceIte] at this; simp only [hsub x y h, ↓reduceIte]; exact this
    · simp only [h, ↓reduceIte] at this; split_ifs <;> linarith
  have hcap := final_capacity adj adj' hsub hκ Tb sBig Z X hX hincr wZ hw0 hwκA hin hout hloss
  have hwm0 : ∀ x y, 0 ≤ wMix adj' κ Z wZ x y := fun x y => by
    simp only [wMix]; split_ifs <;> first | exact hw0 x y | exact hκ | exact le_rfl
  have hwmκ : ∀ x y, wMix adj' κ Z wZ x y ≤ if adj' x y then κ else 0 := fun x y => by
    simp only [wMix]; have := hwκ x y
    split_ifs at this ⊢ <;> first | exact this | exact le_rfl
  obtain ⟨g, hg0, hgw, hgX, hgd, hgu⟩ := capped_assign_w (wMix adj' κ Z wZ) hwm0 hu hdem0 X
    (fun S hS => by
      have h := hcap S hS
      have h1 : dem * (S ∩ Z).card ≤ dZ * (S ∩ Z).card :=
        mul_le_mul_of_nonneg_right hdemZ (Nat.cast_nonneg _)
      have h2 : dem * (S \ Z).card ≤ (1 + 4 * e - κ * ℓ) * (S \ Z).card :=
        mul_le_mul_of_nonneg_right hdemX (Nat.cast_nonneg _)
      rw [card_inter_sdiff_real S Z]; linarith)
  refine ⟨g, hg0, fun x y => ?_, fun x y h => ⟨hgX x y h, ?_⟩, hgd, hgu⟩
  · have := (hgw x y).trans (hwmκ x y); split_ifs at this <;> linarith
  · by_contra h'
    have := (hgw x y).trans (hwmκ x y)
    simp only [h', ↓reduceIte] at this
    exact h (le_antisymm this (hg0 x y))

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
open Classical in
/-- **Restricting tested weights to the allowed arcs** costs `κ ℓZ` of demand. -/
theorem restrict_weights (adj adj' : A → B → Prop) {κ u dZ ℓZ : ℝ} (hκ : 0 ≤ κ) (Z : Finset A)
    (wZ : A → B → ℝ) (hw0 : ∀ x y, 0 ≤ wZ x y) (hwκ : ∀ x y, wZ x y ≤ if adj x y then κ else 0)
    (hin : ∀ y, ∑ x ∈ Z, wZ x y ≤ u) (hout : ∀ x ∈ Z, dZ ≤ ∑ y, wZ x y)
    (hloss : ∀ x ∈ Z, ((univ.filter fun y => adj x y ∧ ¬ adj' x y).card : ℝ) ≤ ℓZ) :
    (∀ x y, 0 ≤ (if adj' x y then wZ x y else 0)) ∧
    (∀ x y, (if adj' x y then wZ x y else 0) ≤ if adj' x y then κ else 0) ∧
    (∀ y, ∑ x ∈ Z, (if adj' x y then wZ x y else 0) ≤ u) ∧
    (∀ x ∈ Z, dZ - κ * ℓZ ≤ ∑ y, (if adj' x y then wZ x y else 0)) := by
  refine ⟨fun x y => by split_ifs <;> first | exact hw0 x y | exact le_rfl,
    fun x y => by
      by_cases h : adj' x y
      · simp only [h, ↓reduceIte]; have := hwκ x y; split_ifs at this <;> linarith [hw0 x y]
      · simp only [h, ↓reduceIte, le_refl],
    fun y => le_trans (sum_le_sum fun x _ => by split_ifs <;> first | exact le_rfl | exact hw0 x y)
      (hin y), fun x hx => ?_⟩
  have hpt : ∀ y, wZ x y - (if adj x y ∧ ¬ adj' x y then κ else 0) ≤ if adj' x y then wZ x y else 0 := by
    intro y
    have := hwκ x y
    by_cases h1 : adj' x y
    · simp only [h1, not_true_eq_false, and_false, ↓reduceIte]; linarith
    · by_cases h2 : adj x y
      · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte] at this ⊢; linarith
      · simp only [h1, h2, false_and, ↓reduceIte] at this ⊢; linarith
  have hk : ∑ y, (if adj x y ∧ ¬ adj' x y then κ else 0) ≤ κ * ℓZ := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hloss x hx) hκ
  have := sum_le_sum fun y (_ : y ∈ univ) => hpt y
  rw [sum_sub_distrib] at this
  linarith [hout x hx]

end X1362
