import X1362.T14CaseA

/-!
# Net weight of a closed set vanishes

`X1362-proof.md` l. 2113–2117. The inward weight of an incidence is the
outward weight of the reversed incidence, so every active transverse edge
inside a set `Z` contributes zero to the net weight `J_Z`. If `Z` is closed
under active transverse neighbours (for instance all active labels of one
slab), then `J_Z = 0` (**`netAct_closed`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

lemma img1_img1 (p : Lab d × Fin d) : img1 (img1 p) = p := by
  simp [img1, tgt, flip_flip]

open Classical in
theorem netAct_closed (ν : Cube d → ℝ) (Z : Finset (Lab d)) (hZa : ∀ v ∈ Z, C.Act v)
    (hZ : ∀ v ∈ Z, ∀ i : Fin d, C.Act (flipL (some i) v) → flipL (some i) v ∈ Z) :
    C.netAct ν Z = 0 := by
  unfold netAct
  rw [sub_eq_zero]
  unfold sumAct
  set I := (Z ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p)
  have hrev : ∀ p ∈ I, img1 p ∈ I := by
    intro p hp
    simp only [I, mem_filter, mem_product, mem_univ, and_true] at hp ⊢
    refine ⟨hZ _ hp.1 _ hp.2, ?_⟩
    show C.Act (tgt (img1 p))
    rw [show tgt (img1 p) = p.1 by simp [img1, tgt, flip_flip]]
    exact hZa _ hp.1
  have himg : I.image img1 = I := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq; obtain ⟨p, hp, rfl⟩ := mem_image.mp hq; exact hrev p hp
    · rw [card_image_of_injective _ (fun a b h => img1_inj h)]
  have e : ∀ p ∈ I, ewt ν true p.1 p.2 = ewt ν false (img1 p).1 (img1 p).2 := by
    intro p _
    have := congrFun (congrFun (wIn_ewt ν false) p.1) p.2
    simp only [Bool.not_false] at this
    rw [← this]; rfl
  rw [sum_congr rfl e]
  conv_rhs => rw [← himg]
  rw [sum_image (fun a _ b _ h => img1_inj h)]
  simp only [img1_img1]

end ErasedChart

end X1362
