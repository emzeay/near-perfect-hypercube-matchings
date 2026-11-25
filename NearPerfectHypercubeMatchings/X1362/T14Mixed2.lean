import X1362.T14Mixed1

/-!
# The mixed case, part 2: growth of the diffuse deviations

`X1362-proof.md` l. 2344–2352. In slab zero every active incidence of
`T' = O₀ \ Y` enters `U' = E₀ \ X` or `X` (an escape of `X`); in slab one
every active incidence of `P' = X ∩ E₁` enters `Q' = Y ∩ O₁` or escapes.
By `star_growth`, `|U'| ≥ (1 + D/(2d))|T'| - 4(e_F(0) + dr)/d` and
`|Q'| ≥ (1 + D/(2d))|P'| - 4(e_F(1) + dr)/d` (**`growth_T'`**, **`growth_P'`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
/-- Star growth for a label set inside one slab, with a bound on lost incidences. -/
lemma slab_growth (S T : Finset (Lab d)) (s : Bool) (hS : ∀ v ∈ S, v.1 = s) (hT : ∀ v ∈ T, v.1 = s)
    (hST : Disjoint S T) {b D : ℝ} (hb0 : 0 ≤ b) (hd : 0 < d) (hD0 : 0 ≤ D) (hDd : D ≤ d)
    (hinc : (d : ℝ) * S.card - b ≤
      ((S ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ T).card)
    (hlog : logb 2 ((S.card : ℝ) + T.card) ≤ d - D / 2) :
    (1 + D / (2 * d)) * S.card - 4 * b / d ≤ T.card := by
  have himS : (S.image Prod.snd).card = S.card := card_image_of_injOn fun a ha b hb h =>
    Prod.ext ((hS a ha).trans (hS b hb).symm) h
  have himT : (T.image Prod.snd).card = T.card := card_image_of_injOn fun a ha b hb h =>
    Prod.ext ((hT a ha).trans (hT b hb).symm) h
  have hmemT : ∀ v : Lab d, v.1 = s → (v.2 ∈ T.image Prod.snd ↔ v ∈ T) := by
    intro v hv; constructor
    · intro h; obtain ⟨w, hw, he⟩ := mem_image.mp h
      rw [show v = w from Prod.ext (hv.trans (hT w hw).symm) he.symm]; exact hw
    · intro h; exact mem_image_of_mem _ h
  have hdisj : Disjoint (S.image Prod.snd) (T.image Prod.snd) := by
    rw [Finset.disjoint_left]; intro t h1 h2
    obtain ⟨v, hv, rfl⟩ := mem_image.mp h1
    exact Finset.disjoint_left.mp hST hv ((hmemT v (hS v hv)).mp h2)
  have he : ((S ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ T).card = eST (S.image Prod.snd) (T.image Prod.snd) := by
    rw [card_eq_sum_ones, sum_filter, sum_product]
    unfold eST
    rw [sum_image (fun a ha b hb h => Prod.ext ((hS a ha).trans (hS b hb).symm) h)]
    apply sum_congr rfl; intro v hv
    rw [card_eq_sum_ones, sum_filter]
    apply sum_congr rfl; intro i _
    have := hmemT (flipL (some i) v) (by simp [hS v hv])
    simp only [flipL_some] at this
    simp only [tgt, flipL_some, this]
    by_cases h : (v.1, flip i v.2) ∈ T <;> simp [h]
  have := star_growth (S.image Prod.snd) (T.image Prod.snd) hdisj hb0 hd hD0 hDd
    (by rw [himS, ← he]; exact hinc) (by rw [himS, himT]; exact hlog)
  rwa [himS, himT] at this

end ErasedChart

end X1362
