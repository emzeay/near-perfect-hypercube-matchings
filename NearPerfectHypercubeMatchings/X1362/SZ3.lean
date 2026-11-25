import X1362.SJ2

/-!
# Survivor assembly: matched labels of the sampled selection

`X1362-proof.md` l. 3123–3128. A label matched by the selected matching `JL`
is an endpoint of a sampled edge, which is a support pair of `w'`, or a fixed
hole, or the arm of a fixed hole (**`card_JL_matched_le`**). Transported to the
cube: **`card_selJ_matched_le`**. There are at most `|Om| ≤ 2|Om|` fixed holes
(**`card_fixedH_le_two`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

open Classical in
/-- **Matched labels of `JL`.** -/
theorem card_JL_matched_le (C : ErasedChart d) (w' : Lab d → Lab d → ℝ)
    (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
    (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
    (H : Finset (Lab d ⊕ Lab d)) (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d))
    (arm : Lab d → Lab d) :
    (univ.filter fun v => ∃ y, (C.JL (rfOf par dep hdep H) L ω arm).Adj v y).card ≤
      2 * ((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card +
        2 * (C.fixedH C.Om).card := by
  set S := (univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0
  set F := C.fixedH C.Om
  have hsub : (univ.filter fun v => ∃ y, (C.JL (rfOf par dep hdep H) L ω arm).Adj v y) ⊆
      (S.image Prod.fst ∪ S.image Prod.snd) ∪ (F ∪ F.image arm) := by
    intro v hv
    obtain ⟨y, -, h | h | h⟩ := (Finset.mem_filter.mp hv).2
    · apply mem_union_left
      rcases h.2 with h | h
      · exact mem_union_left _ (mem_image.mpr ⟨(v, y), Finset.mem_filter.mpr
          ⟨mem_univ _, (sE_pos w' par dep hdep hpp H h).ne'⟩, rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(y, v), Finset.mem_filter.mpr
          ⟨mem_univ _, (sE_pos w' par dep hdep hpp H h).ne'⟩, rfl⟩)
    · exact mem_union_right _ (mem_union_left _ h.1)
    · obtain ⟨hy, rfl⟩ := h
      exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hy))
  have h1 : (S.image Prod.fst ∪ S.image Prod.snd).card ≤ 2 * S.card :=
    (card_union_le _ _).trans (by have := card_image_le (s := S) (f := Prod.fst)
                                  have := card_image_le (s := S) (f := Prod.snd); omega)
  have h2 : (F ∪ F.image arm).card ≤ 2 * F.card :=
    (card_union_le _ _).trans (by have := card_image_le (s := F) (f := arm); omega)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by omega

/-- **At most `2|Om|` fixed holes** (indeed at most `|Om|`). -/
theorem card_fixedH_le_two (C : ErasedChart d) (Om : Finset (Cube d)) :
    (C.fixedH Om).card ≤ 2 * Om.card := by
  have := C.card_fixedH_le Om; omega

section Cube

variable {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
  (Om : Finset (Cube d))

open Classical in
/-- **Matched vertices of the selected matching `J` on `Q_{d+1}`.** -/
theorem card_selJ_matched_le (w' : Lab d → Lab d → ℝ)
    (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
    (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
    (H : Finset (Lab d ⊕ Lab d)) (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d))
    (arm : Lab d → Lab d) :
    (univ.filter fun x : Cube (d + 1) => ∃ y, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj x y).card ≤
      2 * ((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card +
        2 * ((chartOf M hM j Om).fixedH Om).card := by
  have h := (chartOf M hM j Om).card_JL_matched_le w' par dep hdep hpp H L ω arm
  rw [chartOf_Om, card_filter_lab j] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; ext x
  simp only [Finset.mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy⟩; exact ⟨labEquiv j y, (selJ_adj hM j Om par dep hdep H L ω arm).mp hy⟩
  · rintro ⟨u, hu⟩
    refine ⟨(labEquiv j).symm u, ?_⟩
    rw [selJ_adj, Equiv.apply_symm_apply]; exact hu

open Classical in
/-- **Matched vertices of `J`, in terms of `|Om|`.** -/
theorem card_selJ_matched_le' (w' : Lab d → Lab d → ℝ)
    (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
    (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
    (H : Finset (Lab d ⊕ Lab d)) (L : ℕ) (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d))
    (arm : Lab d → Lab d) :
    (univ.filter fun x : Cube (d + 1) => ∃ y, (selJ hM j Om (rfOf par dep hdep H) L ω arm).Adj x y).card ≤
      2 * ((univ : Finset (Lab d × Lab d)).filter fun ab => w' ab.1 ab.2 ≠ 0).card + 4 * Om.card := by
  have h1 := card_selJ_matched_le hM j Om w' par dep hdep hpp H L ω arm
  have h2 := (chartOf M hM j Om).card_fixedH_le_two Om
  omega

end Cube

end ErasedChart

end X1362
