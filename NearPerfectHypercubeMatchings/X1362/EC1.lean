import X1362.ErasedChart

/-!
# The label equivalence `Q_{d+1} ≃ Lab d` along an axis `j`

`X1362-proof.md` l. 1575–1606: with a fixed axis `j`, a label `x` of
`Q_{d+1}` is the pair `(x j, tag)` where the tag lists the other
coordinates in order. This equivalence is a graph isomorphism
`cubeGraph (d+1) ≃g labG d` preserving physical parity.
-/

namespace X1362

open Finset

variable {d : ℕ}

/-- The label equivalence along axis `j`: slab bit `x j`, tag the other coordinates. -/
def labEquiv (j : Fin (d + 1)) : Cube (d + 1) ≃ Lab d where
  toFun x := (x j, fun i => x (j.succAbove i))
  invFun v := Fin.insertNth j v.1 v.2
  left_inv x := by
    simp only
    exact (Fin.insertNth_eq_iff).mpr ⟨rfl, rfl⟩
  right_inv v := by
    obtain ⟨b, t⟩ := v
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

@[simp] lemma labEquiv_fst (j : Fin (d + 1)) (x : Cube (d + 1)) : (labEquiv j x).1 = x j := rfl

@[simp] lemma labEquiv_snd (j : Fin (d + 1)) (x : Cube (d + 1)) (i : Fin d) :
    (labEquiv j x).2 i = x (j.succAbove i) := rfl

lemma labEquiv_symm_apply (j : Fin (d + 1)) (v : Lab d) :
    (labEquiv j).symm v = Fin.insertNth j v.1 v.2 := rfl

/-- Flipping the axis `j` is the slab flip. -/
lemma labEquiv_flip_self (j : Fin (d + 1)) (x : Cube (d + 1)) :
    labEquiv j (flip j x) = flipL none (labEquiv j x) := by
  refine Prod.ext (by simp [labEquiv, flip]) (funext fun i => ?_)
  simp [labEquiv, flip]

/-- Flipping the axis `j.succAbove i` is the tag flip `i`. -/
lemma labEquiv_flip_succAbove (j : Fin (d + 1)) (i : Fin d) (x : Cube (d + 1)) :
    labEquiv j (flip (j.succAbove i) x) = flipL (some i) (labEquiv j x) := by
  refine Prod.ext (by simp [labEquiv, flip, (Fin.succAbove_ne j i).symm]) (funext fun k => ?_)
  simp only [labEquiv, Equiv.coe_fn_mk, flipL_some, flip, Fin.succAbove_right_inj]

/-- Every cube flip is a label flip. -/
lemma labEquiv_flip (j : Fin (d + 1)) (k : Fin (d + 1)) (x : Cube (d + 1)) :
    ∃ s, labEquiv j (flip k x) = flipL s (labEquiv j x) := by
  rcases Fin.eq_self_or_eq_succAbove j k with h | ⟨i, rfl⟩
  · subst h; exact ⟨none, labEquiv_flip_self k x⟩
  · exact ⟨some i, labEquiv_flip_succAbove j i x⟩

/-- Every label flip is a cube flip. -/
lemma labEquiv_symm_flipL (j : Fin (d + 1)) (s : Option (Fin d)) (v : Lab d) :
    ∃ k, (labEquiv j).symm (flipL s v) = flip k ((labEquiv j).symm v) := by
  cases s with
  | none =>
    refine ⟨j, (labEquiv j).injective ?_⟩
    rw [labEquiv_flip_self, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  | some i =>
    refine ⟨j.succAbove i, (labEquiv j).injective ?_⟩
    rw [labEquiv_flip_succAbove, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma labEquiv_adj_iff (j : Fin (d + 1)) {x y : Cube (d + 1)} :
    (labG d).Adj (labEquiv j x) (labEquiv j y) ↔ (cubeGraph (d + 1)).Adj x y := by
  rw [cubeGraph_adj_iff_flip]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨k, hk⟩ := labEquiv_symm_flipL j s (labEquiv j x)
    rw [← hs, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hk
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    obtain ⟨s, hs⟩ := labEquiv_flip j k x
    exact ⟨s, hs⟩

/-- The graph isomorphism `Q_{d+1} ≃g labG d` along axis `j`. -/
def labIso (j : Fin (d + 1)) : cubeGraph (d + 1) ≃g labG d where
  toEquiv := labEquiv j
  map_rel_iff' := labEquiv_adj_iff j

@[simp] lemma labIso_apply (j : Fin (d + 1)) (x : Cube (d + 1)) : labIso j x = labEquiv j x := rfl

/-- **Parity is preserved.** -/
lemma lpar_labEquiv (j : Fin (d + 1)) (x : Cube (d + 1)) : lpar (labEquiv j x) = parity x := by
  unfold lpar parity
  rw [Fin.sum_univ_succAbove _ j, add_comm]
  rfl

lemma isEven_iff_lpar (j : Fin (d + 1)) (x : Cube (d + 1)) : IsEven x ↔ lpar (labEquiv j x) = 0 := by
  rw [lpar_labEquiv]; rfl

lemma lpar_eq_parity_symm (j : Fin (d + 1)) (v : Lab d) : lpar v = parity ((labEquiv j).symm v) := by
  rw [← lpar_labEquiv, Equiv.apply_symm_apply]

end X1362
