import X1362.SurvA2
import X1362.ST5
import X1362.FixedRows

/-!
# Survivor assembly, part 3: the nominal assignment on all classes

`X1362-proof.md` l. 2981–3004 ("Work separately in each slab and source
parity"). The four class assignments of `nominal_assign` combine into one
`g` on the active part of `Z` with the same row sums and column caps
(**`nominal_all`**): a target receives only from its own class.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

open Classical in
/-- **The nominal assignment on all four classes.** -/
theorem nominal_all (W : C.PWit β pp) {e δ ξ : ℝ} (hd : 0 < d) (he : 0 ≤ e) (he1 : e ≤ 1 / 32)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 ≤ ξ) (hξδ : ξ ≤ δ / 8)
    (heβ : 2560 * e ≤ β * δ) (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ ξ * d)
    (Z : Finset (Lab d)) (hZ : ∀ x ∈ Z, C.Act x)
    (hlog : Real.logb 2 (3 * Z.card) ≤ d - δ * d / 2) :
    ∃ g : Lab d → Lab d → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ (8 : ℝ) / d) ∧
      (∀ x y, g x y ≠ 0 → x ∈ Z ∧ C.Act y ∧ ∃ i, y = flipL (some i) x) ∧
      (∀ x ∈ Z, ∑ y, g x y = (1 + 16 * e) * W.nomb x) ∧
      (∀ y, ∑ x, g x y ≤ (1 - 16 * e) * W.nomb y) := by
  set Zc : Bool → ZMod 2 → Finset (Lab d) := fun s p => Z.filter fun x => x.1 = s ∧ lpar x = p
  have hlogc : ∀ s p, Real.logb 2 (3 * (Zc s p).card) ≤ d - δ * d / 2 := by
    intro s p
    rcases (Zc s p).eq_empty_or_nonempty with h | h
    · rw [h]; simp only [card_empty, Nat.cast_zero, mul_zero, Real.logb_zero]
      have : δ * d / 2 ≤ d := by
        have : δ * d ≤ 1 * d := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg d)
        linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
      linarith
    · refine le_trans (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hlog
      · have : (0 : ℝ) < (Zc s p).card := by exact_mod_cast h.card_pos
        positivity
      · have : ((Zc s p).card : ℝ) ≤ Z.card := by exact_mod_cast card_filter_le _ _
        linarith
  choose gc hg0 hgm hgs hgr hgc using fun s p => nominal_assign W hd he he1 hβ0 hβ1 hδ hδ1 hξ hξδ heβ hρ
    s p (Zc s p) (fun x hx => ⟨hZ x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩) (hlogc s p)
  set g : Lab d → Lab d → ℝ := fun x y => gc x.1 (lpar x) x y
  have hcls : ∀ s p x y, gc s p x y ≠ 0 → x.1 = s ∧ lpar x = p := fun s p x y h =>
    (Finset.mem_filter.mp (hgs s p x y h).1).2
  refine ⟨g, fun x y => hg0 _ _ x y, fun x y => hgm _ _ x y, fun x y h => ?_, fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hgs _ _ x y h
    exact ⟨(Finset.mem_filter.mp h1).1, h2, h3⟩
  · exact hgr _ _ x (Finset.mem_filter.mpr ⟨hx, rfl, rfl⟩)
  · calc ∑ x, g x y = ∑ x, gc y.1 (lpar y + 1) x y := by
          apply sum_congr rfl; intro x _
          by_cases hne : g x y = 0
          · rw [hne]
            by_contra h'
            have h'' : gc y.1 (lpar y + 1) x y ≠ 0 := fun e => h' e.symm
            obtain ⟨hx1, hx2⟩ := hcls _ _ x y h''
            apply h''; rw [← hx1, ← hx2]; exact hne
          · obtain ⟨-, -, i, hi⟩ := hgs _ _ x y hne
            show gc x.1 (lpar x) x y = gc y.1 (lpar y + 1) x y
            have e1 : y.1 = x.1 := by rw [hi]; rfl
            have e2 : lpar y + 1 = lpar x := by
              rw [hi, lpar_flipL, add_assoc]
              have : (1 : ZMod 2) + 1 = 0 := by decide
              rw [this, add_zero]
            rw [e1, e2]
      _ ≤ _ := hgc _ _ y

end ErasedChart

end X1362
