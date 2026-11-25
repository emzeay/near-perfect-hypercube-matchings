import X1362.SurvCap

/-!
# Survivor capacity: the minimizing source set

`X1362-proof.md` l. 3039–3064. For target deletions `Tb`,
`gT Tb S = Σ_{y ∉ Tb} min(u, κ·deg_S y)`. A minimizer `Z` of
`gT Tb S - (1+4e)|S|` over `|S| ≤ sBig` exists (**`exists_minZ`**); it is
small, `|Z| ≤ u|Tb|/(4e)`, when the intact chart pays `(1+8e)|S| ≤ gT ∅ S`
on the whole range, and its increments are `≥ (1+4e)|X \ Z|`.
-/

namespace X1362

open Finset

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

open Classical in
/-- The capped capacity on the targets outside `Tb`. -/
noncomputable def gT (adj : A → B → Prop) (κ u : ℝ) (Tb : Finset B) (S : Finset A) : ℝ :=
  ∑ y ∈ Tbᶜ, min u (κ * (S.filter fun x => adj x y).card)

omit [Fintype A] [DecidableEq A] in
lemma gT_empty (adj : A → B → Prop) {κ u : ℝ} (hu : 0 ≤ u) (Tb : Finset B) :
    gT adj κ u Tb ∅ = 0 := by
  unfold gT
  exact sum_eq_zero fun y _ => by simp [hu]

omit [Fintype A] [DecidableEq A] in
/-- Losing the targets of `Tb` costs at most `u |Tb|`. -/
lemma gT_loss (adj : A → B → Prop) (κ u : ℝ) (Tb : Finset B) (S : Finset A) :
    gT adj κ u ∅ S - gT adj κ u Tb S ≤ u * Tb.card := by
  classical
  unfold gT
  rw [compl_empty, ← sum_add_sum_compl Tb]
  have : ∑ y ∈ Tb, min u (κ * ((S.filter fun x => adj x y).card : ℝ)) ≤ ∑ _y ∈ Tb, u :=
    sum_le_sum fun y _ => min_le_left _ _
  rw [sum_const, nsmul_eq_mul] at this
  linarith

/-- **The minimizing set.** -/
theorem exists_minZ (adj : A → B → Prop) {κ u e : ℝ} (hu : 0 ≤ u) (he : 0 < e) (Tb : Finset B)
    (sBig : ℕ) :
    ∃ Z : Finset A, Z.card ≤ sBig ∧
      (∀ S : Finset A, S.card ≤ sBig →
        gT adj κ u Tb Z - (1 + 4 * e) * Z.card ≤ gT adj κ u Tb S - (1 + 4 * e) * S.card) ∧
      ((∀ S : Finset A, S.card ≤ sBig → (1 + 8 * e) * S.card ≤ gT adj κ u ∅ S) →
        (Z.card : ℝ) ≤ u * Tb.card / (4 * e)) ∧
      (∀ X : Finset A, (Z ∪ X).card ≤ sBig →
        (1 + 4 * e) * (X \ Z).card ≤ gT adj κ u Tb (Z ∪ X) - gT adj κ u Tb Z) := by
  classical
  set F : Finset (Finset A) := univ.filter fun S => S.card ≤ sBig
  have hne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  obtain ⟨Z, hZF, hZ⟩ := exists_min_image F (fun S => gT adj κ u Tb S - (1 + 4 * e) * S.card) hne
  have hZc : Z.card ≤ sBig := (mem_filter.mp hZF).2
  have hmin : ∀ S : Finset A, S.card ≤ sBig →
      gT adj κ u Tb Z - (1 + 4 * e) * Z.card ≤ gT adj κ u Tb S - (1 + 4 * e) * S.card :=
    fun S hS => hZ S (mem_filter.mpr ⟨mem_univ _, hS⟩)
  refine ⟨Z, hZc, hmin, fun hint => ?_, fun X hX => minZ_incr (hmin _ hX)⟩
  have h0 := hmin ∅ (by simp)
  rw [gT_empty adj hu] at h0
  simp only [card_empty, Nat.cast_zero, mul_zero, sub_zero] at h0
  exact minZ_small he h0 (hint Z hZc) (gT_loss adj κ u Tb Z)

end X1362
