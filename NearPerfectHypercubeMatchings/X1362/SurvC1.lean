import X1362.SurvB5

/-!
# Survivor assembly, stage F1: the class assignments on the cube

`X1362-proof.md` l. 3142–3160. A source class of the chart (`SrcCls d s p`)
is the set of labels of `Q_{d+1}` with `x j = s` and parity `p` read through
`labEquiv j`. A class assignment given by `class_assign` on the chart, for the
chart image of a set `X` of cube labels, reads back as an assignment on the
cube with the same caps (**`cube_of_class`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
/-- The chart image of a set of cube labels of one class. -/
noncomputable def clsImg (j : Fin (d + 1)) (s : Bool) (p : ZMod 2) (X : Finset (Cube (d + 1))) :
    Finset (SrcCls d s p) :=
  univ.filter fun a => (labEquiv j).symm a.1 ∈ X

lemma card_clsImg_le (j : Fin (d + 1)) (s : Bool) (p : ZMod 2) (X : Finset (Cube (d + 1))) :
    (clsImg j s p X).card ≤ X.card := by
  classical
  unfold clsImg
  apply card_le_card_of_injOn (fun a => (labEquiv j).symm a.1)
  · intro a ha; exact (Finset.mem_filter.mp ha).2
  · intro a _ b _ h; exact Subtype.ext ((labEquiv j).symm.injective h)

open Classical in
/-- **A chart class assignment on the cube.** -/
theorem cube_of_class (j : Fin (d + 1)) (s : Bool) (p : ZMod 2) (X : Finset (Cube (d + 1)))
    (hX : ∀ x ∈ X, x j = s ∧ parity x = p) {κ u dem : ℝ} (hκ : 0 ≤ κ)
    (Q : Cube (d + 1) → Cube (d + 1) → Prop)
    (g : SrcCls d s p → Lab d → ℝ) (hg0 : ∀ x y, 0 ≤ g x y) (hgκ : ∀ x y, g x y ≤ κ)
    (hgs : ∀ x y, g x y ≠ 0 → x ∈ clsImg j s p X ∧ adjT x.1 y ∧ Q ((labEquiv j).symm x.1) ((labEquiv j).symm y))
    (hgo : ∀ x ∈ clsImg j s p X, ∑ y, g x y = dem) (hgi : ∀ y, ∑ x, g x y ≤ u) :
    ∃ G : Cube (d + 1) → Cube (d + 1) → ℝ, (∀ x y, 0 ≤ G x y) ∧ (∀ x y, G x y ≤ κ) ∧
      (∀ x y, G x y ≠ 0 → x ∈ X ∧ (cubeGraph (d + 1)).Adj x y ∧ y j = x j ∧ Q x y) ∧
      (∀ x ∈ X, ∑ y, G x y = dem) ∧ (∀ y, ∑ x, G x y ≤ u) := by
  set e := labEquiv j
  set G : Cube (d + 1) → Cube (d + 1) → ℝ := fun x y =>
    if h : (e x).1 = s ∧ lpar (e x) = p then g ⟨e x, h⟩ (e y) else 0
  have hG : ∀ x y, G x y ≠ 0 → ∃ h : (e x).1 = s ∧ lpar (e x) = p, g ⟨e x, h⟩ (e y) ≠ 0 := by
    intro x y hxy
    simp only [G] at hxy
    split_ifs at hxy with h
    · exact ⟨h, hxy⟩
    · exact absurd rfl hxy
  have hcl : ∀ x ∈ X, (e x).1 = s ∧ lpar (e x) = p := fun x hx =>
    ⟨(hX x hx).1, by rw [lpar_labEquiv]; exact (hX x hx).2⟩
  refine ⟨G, fun x y => ?_, fun x y => ?_, fun x y h => ?_, fun x hx => ?_, fun y => ?_⟩
  · simp only [G]; split_ifs
    · exact hg0 _ _
    · exact le_rfl
  · simp only [G]; split_ifs
    · exact hgκ _ _
    · exact hκ
  · obtain ⟨h, hg⟩ := hG x y h
    obtain ⟨hxX, ⟨i, hi⟩, hQ⟩ := hgs _ _ hg
    have hx : x ∈ X := by simpa [clsImg, e] using hxX
    refine ⟨hx, ?_, ?_, by simpa [e] using hQ⟩
    · have hl : (labG d).Adj (e x) (e y) := ⟨some i, hi⟩
      exact ((labIso j).map_adj_iff).mp hl
    · have : (e y).1 = (e x).1 := by rw [hi]; rfl
      exact this
  · have h := hcl x hx
    have hmem : (⟨e x, h⟩ : SrcCls d s p) ∈ clsImg j s p X := by
      simp [clsImg, e, hx]
    rw [← hgo _ hmem]
    refine Fintype.sum_equiv e _ _ (fun y => ?_)
    simp only [G, dif_pos h]
  · calc ∑ x, G x y = ∑ a : SrcCls d s p, g a (e y) := by
          symm
          apply Fintype.sum_of_injective (fun a : SrcCls d s p => e.symm a.1)
            (fun a b h => Subtype.ext (e.symm.injective h))
          · intro x hx
            simp only [G]
            split_ifs with h
            · exact absurd ⟨⟨e x, h⟩, by simp⟩ hx
            · rfl
          · intro a
            simp only [G, Equiv.apply_symm_apply]
            rw [dif_pos a.2]
      _ ≤ u := hgi _

end X1362
