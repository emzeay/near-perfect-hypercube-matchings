import X1362.ClockGlue
import X1362.RepairSection

/-!
# Moving between the repair box and the clock box

`X1362-proof.md` l. 2711–2716. The repair works on the box of the
background coordinates `Ob`, the clock on the box of the outer coordinates
`O ⊇ Ob` (background and thickening). `rowMap` reads the background
address of an outer row, and `boxOO` is the composite graph isomorphism.
`gBdry_slice_le`: the boundary of one inner slice of rows exceeds its row
boundary by at most `m` per row. `card_flagRows_ge`: an outer row has at
least as many reserve-row neighbours as its background address has flagged
neighbours.
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ} {Ob O : Finset (Fin n)}

/-- The outer index of a background coordinate. -/
noncomputable def idxOO (h : Ob ⊆ O) (i : Fin Ob.card) : Fin O.card :=
  O.equivFin ⟨outO Ob i, h (outO_mem Ob i)⟩

lemma outO_idxOO (h : Ob ⊆ O) (i : Fin Ob.card) : outO O (idxOO h i) = outO Ob i := by
  simp [idxOO, outO]

lemma idxOO_injective (h : Ob ⊆ O) : Function.Injective (idxOO h) := by
  intro a b hab
  have := congrArg (outO O) hab
  rw [outO_idxOO, outO_idxOO] at this
  exact outO_injective Ob this

/-- The background address of an outer row. -/
noncomputable def rowMap (h : Ob ⊆ O) (r : Cube O.card) : Cube Ob.card := fun i => r (idxOO h i)

lemma rowMap_split (h : Ob ⊆ O) (u : Cube n) : rowMap h (splitO O u).1 = (splitO Ob u).1 := by
  funext i; rw [rowMap, splitO_fst, splitO_fst, outO_idxOO]

lemma rowMap_flip_idx (h : Ob ⊆ O) (r : Cube O.card) (i : Fin Ob.card) :
    rowMap h (flip (idxOO h i) r) = flip i (rowMap h r) := by
  funext k
  show flip (idxOO h i) r (idxOO h k) = flip i (rowMap h r) k
  by_cases hk : k = i
  · subst hk; simp [rowMap]
  · rw [flip_apply_ne (fun e => hk (idxOO_injective h e)), flip_apply_ne hk]; rfl

/-- The composite isomorphism from the clock box to the repair box. -/
noncomputable def boxOO (Ob O : Finset (Fin n)) : boxHost O.card (n - O.card) ≃g boxHost Ob.card (n - Ob.card) :=
  (splitIsoO O).symm.trans (splitIsoO Ob)

lemma boxOO_apply (q : Cube O.card × Cube (n - O.card)) :
    boxOO Ob O q = splitO Ob ((splitO O).symm q) := rfl

lemma boxOO_fst (h : Ob ⊆ O) (q : Cube O.card × Cube (n - O.card)) : (boxOO Ob O q).1 = rowMap h q.1 := by
  rw [boxOO_apply, ← rowMap_split h, Equiv.apply_symm_apply]

open Classical in
/-- **The boundary of one inner slice.** -/
theorem gBdry_slice_le {d m : ℕ} (Uc X : Finset (Cube d)) (ν : Cube m) :
    gBdry (boxHost d m) (Uc ×ˢ univ) (X ×ˢ {ν}) ≤ survBdry Uc X + m * X.card := by
  unfold gBdry survBdry
  rw [sum_product]
  simp only [sum_singleton]
  rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  apply sum_le_sum; intro x _
  have hsub : (univ.filter fun y : Cube d × Cube m => (boxHost d m).Adj (x, ν) y ∧ y ∉ X ×ˢ {ν} ∧
      y ∉ Uc ×ˢ (univ : Finset (Cube m))) ⊆
      ((univ.filter fun i : Fin d => flip i x ∉ X ∧ flip i x ∉ Uc).image fun i => (flip i x, ν)) ∪
      ((univ : Finset (Fin m)).image fun j => (x, flip j ν)) := by
    intro y hy
    obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hy).2
    rcases box_adj_cases h1 with ⟨i, e1, e2⟩ | ⟨i, e1, e2⟩
    · apply mem_union_left; apply mem_image.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, Prod.ext e1.symm e2.symm⟩
      · intro hx; apply h2; rw [mem_product]; exact ⟨by rw [e1]; exact hx, by rw [e2]; simp⟩
      · intro hx; apply h3; rw [mem_product]; exact ⟨by rw [e1]; exact hx, mem_univ _⟩
    · apply mem_union_right; exact mem_image.mpr ⟨i, mem_univ _, Prod.ext e1.symm e2.symm⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (univ.filter fun i : Fin d => flip i x ∉ X ∧ flip i x ∉ Uc).card + m := by
        gcongr
        · exact card_image_le
        · exact card_image_le.trans (by simp)

open Classical in
/-- **Reserve-row neighbours of an outer row.** -/
theorem card_flagRows_ge (h : Ob ⊆ O) (F : Finset (Cube Ob.card)) (r : Cube O.card) :
    (flagD F (rowMap h r)).card ≤
      (univ.filter fun i : Fin O.card => rowMap h (flip i r) ∈ F).card := by
  unfold flagD
  rw [← card_image_of_injective _ (idxOO_injective h)]
  apply card_le_card
  intro i hi
  obtain ⟨i', hi', rfl⟩ := mem_image.mp hi
  refine Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [rowMap_flip_idx]; exact (Finset.mem_filter.mp hi').2

end X1362
