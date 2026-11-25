import X1362.T14Price
import X1362.StarGrowth

/-!
# Localization, part 1: the slab degree identity (Theorem 14, step 4)

`X1362-proof.md` l. 2205–2214. Within one slab `s`, every incidence from
`X_s` goes to an erased tag, into `Y_s` (at most `d|Y_s|` of these, counted
from `Y_s`), or escapes; hence `d(|X_s| - |Y_s|) ≤ e_F(s) + Σ_{X_s} ρ`
(**`slab_diff_le`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

/-- The part of a label set in slab `s`. -/
def slab (S : Finset (Lab d)) (s : Bool) : Finset (Lab d) := S.filter fun v => v.1 = s

open Classical in
/-- The escapes from slab `s` of `X`. -/
noncomputable def eFs (X Y : Finset (Lab d)) (s : Bool) : ℕ :=
  ((slab X s ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y).card

lemma tgt_slab (p : Lab d × Fin d) : (tgt p).1 = p.1.1 := rfl

open Classical in
/-- **The slab degree bound.** -/
theorem slab_diff_le (X Y : Finset (Lab d)) (s : Bool) :
    d * (slab X s).card ≤ d * (slab Y s).card + C.eFs X Y s +
      ((slab X s ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card := by
  set L := slab X s ×ˢ (univ : Finset (Fin d))
  have hL : L.card = d * (slab X s).card := by rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  have hin : (L.filter fun p => C.Act (tgt p) ∧ tgt p ∈ Y).card ≤ d * (slab Y s).card := by
    have : (L.filter fun p => C.Act (tgt p) ∧ tgt p ∈ Y).card ≤ (slab Y s ×ˢ (univ : Finset (Fin d))).card := by
      refine card_le_card_of_injOn img1 ?_ (fun p _ q _ h => img1_inj h)
      intro p hp
      simp only [coe_filter, Set.mem_setOf_eq, L, mem_product, mem_univ, and_true, slab, mem_filter] at hp
      simp only [mem_coe, mem_product, mem_univ, and_true, slab, mem_filter, img1]
      exact ⟨hp.2.2, hp.1.2⟩
    rw [card_product, card_univ, Fintype.card_fin, mul_comm] at this; exact this
  have hsplit : L.card ≤ (L.filter fun p => C.Act (tgt p) ∧ tgt p ∈ Y).card + C.eFs X Y s +
      (L.filter fun p => ¬ C.Act (tgt p)).card := by
    have hsub : L ⊆ (L.filter fun p => C.Act (tgt p) ∧ tgt p ∈ Y) ∪
        (L.filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y) ∪ (L.filter fun p => ¬ C.Act (tgt p)) := by
      intro p hp
      simp only [mem_union, mem_filter, hp, true_and]
      by_cases ha : C.Act (tgt p)
      · by_cases hy : tgt p ∈ Y
        · exact Or.inl (Or.inl ⟨ha, hy⟩)
        · exact Or.inl (Or.inr ⟨ha, hy⟩)
      · exact Or.inr ha
    refine (card_le_card hsub).trans ?_
    refine (card_union_le _ _).trans ?_
    have := card_union_le (L.filter fun p => C.Act (tgt p) ∧ tgt p ∈ Y)
      (L.filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y)
    have he : C.eFs X Y s = (L.filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y).card := rfl
    omega
  omega

end ErasedChart

end X1362
