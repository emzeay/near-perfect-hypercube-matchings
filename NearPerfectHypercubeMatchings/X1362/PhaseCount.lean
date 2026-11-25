import X1362.WeightedCut

/-!
# Phase edges of a coordinate half

`X1362-proof.md` l. 3293–3306. The forward edges of the coordinate half
`H = {x_i = c}` in direction `i` form one phase: the `2^{N-2}` edges
`{x, flip i x}` with `x` even in `H`. If a cut `C'` is close to `H`, then
all but few of these edges are forward edges of the cut; those that are
live and not pairs of `P` are counted by the live forward boundary, so the
rest are pairs of `P`, hence mostly of `M`.
-/

namespace X1362

open Finset

variable {N : ℕ}

open Classical in
/-- The phase `(i, c)`: even labels with `x_i = c`. -/
noncomputable def phaseSet (i : Fin N) (c : Bool) : Finset (Cube N) :=
  univ.filter fun x => IsEven x ∧ x i = c

open Classical in
lemma card_phaseSet (i j : Fin N) (hij : i ≠ j) (c : Bool) :
    (phaseSet i c).card * 4 = 2 ^ N := by
  -- flipping `j` exchanges the parities inside the half; flipping `i` exchanges the halves
  set H : Bool → Finset (Cube N) := fun c => univ.filter fun x => x i = c
  have hE : ∀ c, (phaseSet i c).card = ((H c).filter fun x => ¬ IsEven x).card := by
    intro c
    apply card_bij (fun x _ => flip j x)
    · intro x hx
      obtain ⟨h1, h2⟩ := (mem_filter.mp hx).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (isEven_flip j x).not.mpr (by simpa using h1)⟩
      rw [flip_apply_ne hij]; exact h2
    · intro x _ y _ h; rw [← flip_flip j x, h, flip_flip]
    · intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      refine ⟨flip j y, mem_filter.mpr ⟨mem_univ _, (isEven_flip j y).mpr hy2, ?_⟩, flip_flip j y⟩
      rw [flip_apply_ne hij]; exact (mem_filter.mp hy1).2
  have hHc : ∀ c, (H c).card = (phaseSet i c).card + ((H c).filter fun x => ¬ IsEven x).card := by
    intro c
    rw [← card_filter_add_card_filter_not (s := H c) (fun x => IsEven x)]
    congr 1; congr 1; ext x; simp [phaseSet, H, and_comm]
  have hHH : ∀ c, (H c).card = (H (!c)).card := by
    intro c
    apply card_bij (fun x _ => flip i x)
    · intro x hx; simp only [H, mem_filter, mem_univ, true_and] at hx ⊢; rw [flip_apply_self, hx]
    · intro x _ y _ h; rw [← flip_flip i x, h, flip_flip]
    · intro y hy
      refine ⟨flip i y, ?_, flip_flip i y⟩
      simp only [H, mem_filter, mem_univ, true_and] at hy ⊢; rw [flip_apply_self, hy]; simp
  have htot : (H c).card + (H (!c)).card = 2 ^ N := by
    rw [← card_univ_cube, ← card_union_of_disjoint]
    · congr 1; ext x; simp only [H, mem_union, mem_filter, mem_univ, true_and]
      cases hx : x i <;> cases c <;> simp
    · rw [Finset.disjoint_left]; intro x h1 h2
      simp only [H, mem_filter, mem_univ, true_and] at h1 h2; rw [h1] at h2; simp at h2
  have := hE c; have := hHc c; have := hHH c
  omega

open Classical in
/-- **Covering the phase.** -/
theorem phase_count (i : Fin N) (c : Bool) (Bad : Finset (Cube N)) (P M : SimpleGraph (Cube N)) :
    (phaseSet i c).card ≤ ((phaseSet i c).filter fun x => M.Adj x (flip i x)).card + 2 * Bad.card +
      ((phaseSet i c).filter fun x => x ∉ Bad ∧ flip i x ∉ Bad ∧ ¬ P.Adj x (flip i x)).card +
      ((phaseSet i c).filter fun x => P.Adj x (flip i x) ∧ ¬ M.Adj x (flip i x)).card := by
  set Ph := phaseSet i c
  have hsub : Ph ⊆ (Ph.filter fun x => M.Adj x (flip i x)) ∪ (Bad ∪ Bad.image (flip i)) ∪
      (Ph.filter fun x => x ∉ Bad ∧ flip i x ∉ Bad ∧ ¬ P.Adj x (flip i x)) ∪
      (Ph.filter fun x => P.Adj x (flip i x) ∧ ¬ M.Adj x (flip i x)) := by
    intro x hx
    by_cases h1 : x ∈ Bad
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_union_left _ h1)))
    by_cases h2 : flip i x ∈ Bad
    · refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_union_right _ ?_)))
      exact mem_image.mpr ⟨flip i x, h2, flip_flip i x⟩
    by_cases h3 : P.Adj x (flip i x)
    · by_cases h4 : M.Adj x (flip i x)
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h4⟩)))
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, h3, h4⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h1, h2, h3⟩))
  refine (card_le_card hsub).trans ?_
  have c1 := card_union_le ((Ph.filter fun x => M.Adj x (flip i x)) ∪ (Bad ∪ Bad.image (flip i)) ∪
      (Ph.filter fun x => x ∉ Bad ∧ flip i x ∉ Bad ∧ ¬ P.Adj x (flip i x)))
    (Ph.filter fun x => P.Adj x (flip i x) ∧ ¬ M.Adj x (flip i x))
  have c2 := card_union_le ((Ph.filter fun x => M.Adj x (flip i x)) ∪ (Bad ∪ Bad.image (flip i)))
    (Ph.filter fun x => x ∉ Bad ∧ flip i x ∉ Bad ∧ ¬ P.Adj x (flip i x))
  have c3 := card_union_le (Ph.filter fun x => M.Adj x (flip i x)) (Bad ∪ Bad.image (flip i))
  have c4 := card_union_le Bad (Bad.image (flip i))
  have c5 := card_image_le (s := Bad) (f := flip i)
  omega

end X1362
