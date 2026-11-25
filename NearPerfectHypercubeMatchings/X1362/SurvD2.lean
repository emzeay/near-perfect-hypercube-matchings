import X1362.SurvD0

/-!
# Survivor assembly, stage F3: the final class assignments

`X1362-proof.md` l. 3129–3160. For each slab and parity, `class_assign`
supplies every actual live nonreserve source set `X` of that class: the
tested weights `Gt` on the minimizing set `Z` (outbound and inbound bounds of
the sampled exposure), restricted to the allowed arcs (targets actually
exposed, nonreserve, not the partner), and the minimizer increments for
`X \ Z`. The losses are bounded by the changed neighbours, the fixed
neighbours, the reserve neighbours and the partner; outside `T*` only the
reserve and the partner are lost. The result is the assignment conjunct of
`SurvReady` (**`final_classes`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
/-- Transverse neighbours of a label with a property, counted through the cube. -/
lemma card_adjT_le (j : Fin (d + 1)) (x : Lab d) (Q : Cube (d + 1) → Prop) [DecidablePred Q] :
    (univ.filter fun y : Lab d => adjT x y ∧ Q ((labEquiv j).symm y)).card ≤
      (univ.filter fun k : Fin (d + 1) => Q (flip k ((labEquiv j).symm x))).card := by
  set e := labEquiv j
  have hsub : (univ.filter fun y : Lab d => adjT x y ∧ Q (e.symm y)) ⊆
      (univ.filter fun k : Fin (d + 1) => Q (flip k (e.symm x))).image fun k => e (flip k (e.symm x)) := by
    intro y hy
    obtain ⟨⟨i, rfl⟩, hQ⟩ := (Finset.mem_filter.mp hy).2
    have he : e.symm (flipL (some i) x) = flip (j.succAbove i) (e.symm x) := by
      apply e.injective
      rw [Equiv.apply_symm_apply, labEquiv_flip_succAbove, Equiv.apply_symm_apply]
    refine mem_image.mpr ⟨j.succAbove i, Finset.mem_filter.mpr ⟨mem_univ _, he ▸ hQ⟩, ?_⟩
    rw [← he, Equiv.apply_symm_apply]
  exact (card_le_card hsub).trans card_image_le

open Classical in
/-- Transverse neighbours of a class source with a property. -/
lemma card_adjC_le (j : Fin (d + 1)) {s : Bool} {p : ZMod 2} (a : SrcCls d s p) (Q : Cube (d + 1) → Prop) :
    (univ.filter fun y : Lab d => adjC a y ∧ Q ((labEquiv j).symm y)).card ≤
      (univ.filter fun k : Fin (d + 1) => Q (flip k ((labEquiv j).symm a.1))).card :=
  card_adjT_le j a.1 Q

open Classical in
/-- Transverse in-neighbours of a target among class sources with a property. -/
lemma card_adjC_in_le (j : Fin (d + 1)) {s : Bool} {p : ZMod 2} (S : Finset (SrcCls d s p)) (y : Lab d)
    (Q : Cube (d + 1) → Prop) :
    (S.filter fun a => adjC a y ∧ Q ((labEquiv j).symm a.1)).card ≤
      (univ.filter fun k : Fin (d + 1) => Q (flip k ((labEquiv j).symm y))).card := by
  set e := labEquiv j
  calc (S.filter fun a => adjC a y ∧ Q (e.symm a.1)).card
      ≤ (univ.filter fun x : Lab d => adjT y x ∧ Q (e.symm x)).card := by
        apply card_le_card_of_injOn (fun a => a.1)
        · intro a ha
          obtain ⟨-, ⟨i, hi⟩, hQ⟩ := Finset.mem_filter.mp ha
          refine Finset.mem_filter.mpr ⟨mem_univ _, ⟨i, ?_⟩, hQ⟩
          rw [hi, flipL_flipL]
        · intro a _ b _ h; exact Subtype.ext h
    _ ≤ _ := card_adjT_le j y Q

open Classical in
/-- **The final class assignments.** -/
theorem final_classes (j : Fin (d + 1)) (Allowed : Cube (d + 1) → Cube (d + 1) → Prop)
    (Live : Cube (d + 1) → Prop)
    {κ u e ℓ ℓ1 ℓ2 gm dZ0 u0 dem : ℝ} (hκ : 0 ≤ κ) (hu : 0 ≤ u) (hgmκ : gm ≤ κ) (hgm0 : 0 ≤ gm)
    (Tb : Finset (Lab d)) (sBig sX : ℕ) (Z : Finset (Lab d))
    (hcls : ∀ (s : Bool) (p : ZMod 2), ∃ Zc : Finset (SrcCls d s p), (∀ a ∈ Zc, a.1 ∈ Z) ∧
      (∀ a : SrcCls d s p, a.1 ∈ Z → a ∈ Zc) ∧ Zc.card + sX ≤ sBig ∧
      ∀ X' : Finset (SrcCls d s p), (Zc ∪ X').card ≤ sBig →
        (1 + 4 * e) * (X' \ Zc).card ≤ gT adjC κ u Tb (Zc ∪ X') - gT adjC κ u Tb Zc)
    (G : Lab d → Lab d → ℝ) (hG0 : ∀ x y, 0 ≤ G x y) (hGm : ∀ x y, G x y ≤ gm)
    (hGs : ∀ x y, G x y ≠ 0 → x ∈ Z ∧ adjT x y)
    (eS : Lab d → ℝ) (heS : ∀ v, eS v = 0 ∨ eS v = 1)
    (hout : ∀ x ∈ Z, dZ0 ≤ ∑ y, G x y * eS y) (hin : ∀ y, ∑ x, G x y * eS x ≤ u0)
    (hL1 : ∀ x ∈ Z, Live ((labEquiv j).symm x) →
      ((univ.filter fun y => adjT x y ∧ eS y = 1 ∧
        ¬ Allowed ((labEquiv j).symm x) ((labEquiv j).symm y)).card : ℝ) ≤ ℓ1)
    (hL2 : ∀ y, (∃ x, Allowed ((labEquiv j).symm x) ((labEquiv j).symm y)) →
      (((Z.filter fun x => adjT x y ∧ eS x = 0 ∧ Live ((labEquiv j).symm x))).card : ℝ) ≤ ℓ2)
    (hL : ∀ x, Live ((labEquiv j).symm x) →
      ((Tbᶜ.filter fun y => adjT x y ∧ ¬ Allowed ((labEquiv j).symm x) ((labEquiv j).symm y)).card : ℝ) ≤ ℓ)
    (hdem0 : 0 ≤ dem) (hdemZ : dem ≤ dZ0 - gm * ℓ1) (hdemX : dem ≤ 1 + 4 * e - κ * ℓ)
    (hu0 : u0 + gm * ℓ2 ≤ u) :
    ∀ (s : Bool) (p : Bool) (X : Finset (Cube (d + 1))),
      (∀ x ∈ X, Live x ∧ x j = s ∧ decide (IsEven x) = p) → X.card ≤ sX →
      ∃ g : Cube (d + 1) → Cube (d + 1) → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph (d + 1)).Adj x y ∧ y j = x j ∧ Allowed x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u) := by
  intro s pb X hX hXc
  set e := labEquiv j
  set p : ZMod 2 := if pb then 0 else 1
  have hXp : ∀ x ∈ X, x j = s ∧ parity x = p := by
    intro x hx
    obtain ⟨-, h1, h2⟩ := hX x hx
    refine ⟨h1, ?_⟩
    simp only [p]
    cases pb
    · have : ¬ IsEven x := by simpa using h2
      have h' : parity x ≠ 0 := this
      rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (parity x) with h | h
      · exact absurd h h'
      · simpa using h
    · have : IsEven x := by simpa using h2
      exact this
  obtain ⟨Zc, hZ1, hZ2, hZs, hincr⟩ := hcls s p
  set X' := clsImg j s p X
  have hX'c : X'.card ≤ sX := (card_clsImg_le j s p X).trans hXc
  have hX'live : ∀ a ∈ X', Live (e.symm a.1) := fun a ha =>
    (hX _ (Finset.mem_filter.mp ha).2).1
  set adj' : SrcCls d s p → Lab d → Prop := fun a y => adjC a y ∧ Allowed (e.symm a.1) (e.symm y)
  obtain ⟨g, hg0, hgκ, hgs, hgo, hgi⟩ := class_assign (adjC (s := s) (p := p)) adj' (fun x y h => h.1)
    hκ hu hgmκ hgm0 Tb sBig Zc X' (by
      calc (Zc ∪ X').card ≤ Zc.card + X'.card := card_union_le _ _
        _ ≤ sBig := by omega) hincr
    (fun a y => G a.1 y) (fun a y => hG0 _ _) (fun a y => hGm _ _)
    (fun a y h => ⟨hZ2 a (hGs _ _ h).1, (hGs _ _ h).2⟩) eS (fun a => eS a.1) heS (fun a => heS a.1)
    (fun a ha => hout _ (hZ1 a ha))
    (fun y _ => by
      calc ∑ a : SrcCls d s p, G a.1 y * eS a.1
            = ∑ x ∈ (univ : Finset (SrcCls d s p)).map ⟨Subtype.val, Subtype.val_injective⟩, G x y * eS x := by
              rw [sum_map]; rfl
          _ ≤ ∑ x, G x y * eS x := by
              apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
              intro x _ _
              rcases heS x with h | h <;> rw [h] <;> nlinarith [hG0 x y]
          _ ≤ u0 := hin y)
    (fun a ha => by
      have := hL1 a.1 (hZ1 a (mem_inter.mp ha).1) (hX'live a (mem_inter.mp ha).2)
      refine le_trans ?_ this
      exact_mod_cast card_le_card (fun y hy => by
        simp only [Finset.mem_filter, mem_univ, true_and, adj', adjC, not_and] at hy ⊢
        exact ⟨hy.1, hy.2.1, hy.2.2 hy.1⟩))
    (fun y hy => by
      obtain ⟨a0, -, ha0⟩ := hy
      refine le_trans ?_ (hL2 y ⟨a0.1, ha0⟩)
      have : (((Zc ∩ X').filter fun a => adjC a y ∧ eS a.1 = 0).map ⟨Subtype.val, Subtype.val_injective⟩) ⊆
          Z.filter fun x => adjT x y ∧ eS x = 0 ∧ Live (e.symm x) := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
        obtain ⟨hai, h1, h2⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hZ1 a (mem_inter.mp hai).1, h1, h2, hX'live a (mem_inter.mp hai).2⟩
      have := card_le_card this
      rw [card_map] at this
      exact_mod_cast this)
    (fun a ha => by
      have := hL a.1 (hX'live a (mem_sdiff.mp ha).1)
      refine le_trans ?_ this
      exact_mod_cast card_le_card (fun y hy => by
        simp only [Finset.mem_filter, adj', adjC, not_and] at hy ⊢
        exact ⟨hy.1, hy.2.1, hy.2.2 hy.2.1⟩))
    hdem0 hdemZ hdemX hu0
  obtain ⟨Gc, hGc0, hGcκ, hGcs, hGco, hGci⟩ := cube_of_class j s p X hXp hκ Allowed g hg0 hgκ
    (fun a y h => ⟨(hgs a y h).1, (hgs a y h).2.1, (hgs a y h).2.2⟩) hgo hgi
  exact ⟨Gc, hGc0, hGcκ, hGcs, hGco, hGci⟩

end X1362
