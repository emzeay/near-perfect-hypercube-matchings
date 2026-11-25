import X1362.T14Gamma

/-!
# The mixed case, part 1: slab decompositions (Theorem 14, step 6)

`X1362-proof.md` l. 2285–2330. With slab `false` as slab zero:

* `card_decomp`: `|S| = |F₀| - |F₀ \ S| + |S ∩ slab 1|` when the slab-zero
  part of `S` lies in `F₀` (and `F₀` lies in slab zero);
* `card_cov_sub`: covered parts transfer between the raw and diffuse
  deviations under the normalization inclusions.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d}

open Classical in
lemma card_decomp (S F0 : Finset (Lab d)) (hS : ∀ v ∈ S, v.1 = false → v ∈ F0) (hF : ∀ v ∈ F0, v.1 = false) :
    (S.card : ℝ) = F0.card - (F0 \ S).card + (S.filter fun v => v.1 = true).card := by
  have h1 := card_filter_add_card_filter_not (s := S) (fun v => v.1 = true)
  have e1 : (S.filter fun v => ¬ v.1 = true) = F0 ∩ S := by
    ext v; simp only [mem_filter, mem_inter, Bool.not_eq_true]
    constructor
    · rintro ⟨h, hf⟩; exact ⟨hS v h hf, h⟩
    · rintro ⟨h0, h⟩; exact ⟨h, hF v h0⟩
  rw [e1] at h1
  have h2 := card_sdiff_add_card_inter F0 S
  have : (S.card : ℝ) = (S.filter fun v => v.1 = true).card + (F0 ∩ S).card := by exact_mod_cast h1.symm
  have h2' : ((F0 \ S).card : ℝ) + (F0 ∩ S).card = F0.card := by exact_mod_cast h2
  linarith

open Classical in
/-- The difference between the active labels of the two parities in slab zero. -/
lemma slab0_diff (hd : 0 < d) :
    |((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false).card : ℝ) -
      (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false).card| ≤ C.Om.card := by
  -- slab-zero labels of each parity correspond to tags of that parity; both classes have `2^(d-1)` tags
  set Ev0 := univ.filter fun v : Lab d => lpar v = 0 ∧ v.1 = false
  set Od0 := univ.filter fun v : Lab d => lpar v = 1 ∧ v.1 = false
  have hflip : Ev0.card = Od0.card := by
    apply card_bij (fun v _ => flipL (some ⟨0, hd⟩) v)
    · intro v hv
      simp only [Ev0, Od0, mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨by rw [lpar_flipL, hv.1]; rfl, hv.2⟩
    · intro a _ b _ h
      have := congrArg (flipL (some ⟨0, hd⟩)) h; rwa [flipL_flipL, flipL_flipL] at this
    · intro w hw
      simp only [Ev0, Od0, mem_filter, mem_univ, true_and] at hw
      refine ⟨flipL (some ⟨0, hd⟩) w, ?_, flipL_flipL _ _⟩
      simp only [Ev0, mem_filter, mem_univ, true_and]
      exact ⟨by rw [lpar_flipL, hw.1]; rfl, hw.2⟩
  -- erased labels of slab zero
  have hin : ∀ (z : ZMod 2) (F : Finset (Lab d)), F = univ.filter (fun v : Lab d => lpar v = z ∧ v.1 = false) →
      (F.card : ℝ) - (univ.filter fun v : Lab d => C.Act v ∧ lpar v = z ∧ v.1 = false).card ≤ C.Om.card ∧
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = z ∧ v.1 = false).card : ℝ) ≤ F.card := by
    intro z F hF
    have hsub : (univ.filter fun v : Lab d => C.Act v ∧ lpar v = z ∧ v.1 = false) ⊆ F := by
      intro v hv; rw [hF]; simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.2
    have hrest : (F \ univ.filter fun v : Lab d => C.Act v ∧ lpar v = z ∧ v.1 = false).card ≤ C.Om.card := by
      refine card_le_card_of_injOn Prod.snd ?_ ?_
      · intro v hv
        simp only [coe_sdiff, Set.mem_diff, mem_coe, hF, mem_filter, mem_univ, true_and, not_and] at hv
        simp only [mem_coe]
        by_contra h; exact hv.2 h hv.1.1 hv.1.2
      · intro a ha b hb h
        simp only [coe_sdiff, Set.mem_diff, mem_coe, hF, mem_filter, mem_univ, true_and] at ha hb
        exact Prod.ext (ha.1.2.trans hb.1.2.symm) h
    have := card_sdiff_add_card_inter F (univ.filter fun v : Lab d => C.Act v ∧ lpar v = z ∧ v.1 = false)
    rw [inter_eq_right.mpr hsub] at this
    constructor
    · have : (F.card : ℝ) = (F \ univ.filter fun v : Lab d => C.Act v ∧ lpar v = z ∧ v.1 = false).card +
          (univ.filter fun v : Lab d => C.Act v ∧ lpar v = z ∧ v.1 = false).card := by exact_mod_cast this.symm
      have h' : ((F \ univ.filter fun v : Lab d => C.Act v ∧ lpar v = z ∧ v.1 = false).card : ℝ) ≤ C.Om.card := by
        exact_mod_cast hrest
      linarith
    · exact_mod_cast card_le_card hsub
  obtain ⟨a1, a2⟩ := hin 0 Ev0 rfl
  obtain ⟨b1, b2⟩ := hin 1 Od0 rfl
  have : (Ev0.card : ℝ) = Od0.card := by exact_mod_cast hflip
  rw [abs_le]; constructor <;> linarith

end ErasedChart

end X1362
