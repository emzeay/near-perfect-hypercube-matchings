import X1362.RowCells

/-!
# Splitting `Q_n` into base and buffer coordinates

`sparse-signed-completion.md` l. 62–82 and `signed-row-routing.md` l. 23–25:
a set `S` of base coordinates identifies `Q_n` with `Q_d □ Q_m`
(`d = |S|`, `m = n - d`), rows being the fibres of the projection to `S`.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

/-- The coordinates of `S`, in increasing order. -/
noncomputable def baseEquiv (S : Finset (Fin n)) : Fin S.card ≃ S :=
  (S.orderIsoOfFin rfl).toEquiv

/-- The coordinates outside `S`. -/
noncomputable def bufEquiv (S : Finset (Fin n)) : Fin Sᶜ.card ≃ (Sᶜ : Finset (Fin n)) :=
  (Sᶜ.orderIsoOfFin rfl).toEquiv

/-- Projection to the base coordinates. -/
noncomputable def baseProj (S : Finset (Fin n)) (x : Cube n) : Cube S.card :=
  fun k => x (baseEquiv S k)

/-- Projection to the buffer coordinates. -/
noncomputable def bufProj (S : Finset (Fin n)) (x : Cube n) : Cube Sᶜ.card :=
  fun k => x (bufEquiv S k)

/-- Reassemble a label from its base and buffer parts. -/
noncomputable def assemble (S : Finset (Fin n)) (p : Cube S.card × Cube Sᶜ.card) : Cube n :=
  fun i => if h : i ∈ S then p.1 ((baseEquiv S).symm ⟨i, h⟩)
    else p.2 ((bufEquiv S).symm ⟨i, mem_compl.mpr h⟩)

/-- `Q_n ≃ Q_d × Q_m` for a set `S` of base coordinates. -/
noncomputable def splitEquiv (S : Finset (Fin n)) : Cube n ≃ Cube S.card × Cube Sᶜ.card where
  toFun x := (baseProj S x, bufProj S x)
  invFun := assemble S
  left_inv x := by
    funext i
    simp only [assemble, baseProj, bufProj]
    split_ifs with h
    · simp
    · simp
  right_inv p := by
    obtain ⟨a, b⟩ := p
    ext k
    · simp only [baseProj, assemble]
      have h := (baseEquiv S k).2
      rw [dite_cond_eq_true (eq_true h)]; simp
    · simp only [bufProj, assemble]
      have h := mem_compl.mp (bufEquiv S k).2
      rw [dite_cond_eq_false (eq_false h)]; simp

lemma flip_baseProj_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Cube n) :
    baseProj S (flip i x) = flip ((baseEquiv S).symm ⟨i, hi⟩) (baseProj S x) := by
  funext k
  simp only [baseProj, flip]
  by_cases hk : k = (baseEquiv S).symm ⟨i, hi⟩
  · subst hk; simp
  · have : (baseEquiv S k : Fin n) ≠ i := by
      intro h; apply hk; rw [Equiv.eq_symm_apply]; exact Subtype.ext h
    simp [this, hk]

lemma flip_bufProj_of_mem {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) (x : Cube n) :
    bufProj S (flip i x) = bufProj S x := by
  funext k
  simp only [bufProj, flip]
  have : (bufEquiv S k : Fin n) ≠ i := by
    intro h; have := (bufEquiv S k).2; rw [h] at this; exact (mem_compl.mp this) hi
  simp [this]

lemma flip_bufProj_of_notMem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x : Cube n) :
    bufProj S (flip i x) = flip ((bufEquiv S).symm ⟨i, mem_compl.mpr hi⟩) (bufProj S x) := by
  funext k
  simp only [bufProj, flip]
  by_cases hk : k = (bufEquiv S).symm ⟨i, mem_compl.mpr hi⟩
  · subst hk; simp
  · have : (bufEquiv S k : Fin n) ≠ i := by
      intro h; apply hk; rw [Equiv.eq_symm_apply]; exact Subtype.ext h
    simp [this, hk]

lemma flip_baseProj_of_notMem {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (x : Cube n) :
    baseProj S (flip i x) = baseProj S x := by
  funext k
  simp only [baseProj, flip]
  have : (baseEquiv S k : Fin n) ≠ i := by
    intro h; have := (baseEquiv S k).2; rw [h] at this; exact hi this
  simp [this]

/-- The split is a graph isomorphism `Q_n ≃g Q_d □ Q_m`. -/
noncomputable def splitIso (S : Finset (Fin n)) :
    cubeGraph n ≃g boxHost S.card Sᶜ.card where
  toEquiv := splitEquiv S
  map_rel_iff' := by
    intro x y
    simp only [splitEquiv, Equiv.coe_fn_mk, boxProd_adj]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · obtain ⟨k, hk⟩ := cubeGraph_adj_iff_flip.mp h1
        set i : Fin n := (baseEquiv S k : Fin n)
        have hi : i ∈ S := (baseEquiv S k).2
        have hy : y = flip i x := by
          apply (splitEquiv S).injective
          simp only [splitEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
          refine ⟨?_, ?_⟩
          · rw [flip_baseProj_of_mem hi, hk]
            congr 1; rw [Equiv.eq_symm_apply]
          · rw [flip_bufProj_of_mem hi]; exact h2.symm
        rw [hy]; exact adj_flip i x
      · obtain ⟨k, hk⟩ := cubeGraph_adj_iff_flip.mp h1
        set i : Fin n := (bufEquiv S k : Fin n)
        have hi : i ∉ S := mem_compl.mp (bufEquiv S k).2
        have hy : y = flip i x := by
          apply (splitEquiv S).injective
          simp only [splitEquiv, Equiv.coe_fn_mk, Prod.mk.injEq]
          refine ⟨?_, ?_⟩
          · rw [flip_baseProj_of_notMem hi]; exact h2.symm
          · rw [flip_bufProj_of_notMem hi, hk]
            congr 1; rw [Equiv.eq_symm_apply]
        rw [hy]; exact adj_flip i x
    · intro h
      obtain ⟨i, rfl⟩ := cubeGraph_adj_iff_flip.mp h
      by_cases hi : i ∈ S
      · left
        rw [flip_baseProj_of_mem hi, flip_bufProj_of_mem hi]
        exact ⟨adj_flip _ _, rfl⟩
      · right
        rw [flip_baseProj_of_notMem hi, flip_bufProj_of_notMem hi]
        exact ⟨adj_flip _ _, rfl⟩

end X1362
