import X1362.PathSplice2

/-!
# At most one marked direction

`guarded-pure-deletions.md` l. 33–38. Mark a direction of a row if the
pairing contains more than half the rungs of some half-layer on it. Two
half-layers on distinct axes meet in a set `X` of `2^{m-2}` labels. Each
edge of either half-layer has exactly one end in `X`. More than half of the
edges of both would cover `X` twice, so at most one direction is marked.
-/

namespace X1362

open SimpleGraph Finset

variable {m : ℕ}

/-- The edges of the half-layer `(j, e)` in `P`, indexed by their end with
`j`-th bit `false`. -/
noncomputable def halfCnt (P : SimpleGraph (Cube m)) (j : Fin m) (e : Bool) : Finset (Cube m) := by
  classical exact univ.filter fun w => w j = false ∧ inPhase j e w ∧ P.Adj w (flip j w)

/-- The `X`-end of a rung `w w^j`. -/
noncomputable def xEnd (j' : Fin m) (e' : Bool) (j : Fin m) (w : Cube m) : Cube m := by
  classical exact if inPhase j' e' w then w else flip j w

lemma inPhase_flip_self' (j : Fin m) (e : Bool) (w : Cube m) :
    inPhase j e (flip j w) ↔ inPhase j e w := by
  unfold inPhase; rw [outEven_flip_self]

lemma inPhase_flip_other' {i j : Fin m} (h : j ≠ i) (e : Bool) (w : Cube m) :
    inPhase i e (flip j w) ↔ ¬ inPhase i e w := by
  unfold inPhase; rw [outEven_flip_other h]; cases e <;> simp

/-- **At most one marked direction.** -/
theorem marked_unique {P : SimpleGraph (Cube m)} (hP : IsMatchingGraph P) (hm : 2 ≤ m)
    {j j' : Fin m} (hjj : j ≠ j') (e e' : Bool)
    (h1 : 2 ^ m < 8 * (halfCnt P j e).card) (h2 : 2 ^ m < 8 * (halfCnt P j' e').card) : False := by
  classical
  set X := univ.filter fun w : Cube m => inPhase j e w ∧ inPhase j' e' w
  -- the `X`-end of a rung of `(j, e)`
  have hxj : ∀ w ∈ halfCnt P j e, xEnd j' e' j w ∈ X ∧ P.Adj (xEnd j' e' j w)
      (flip j (xEnd j' e' j w)) := by
    intro w hw
    obtain ⟨-, hwe, hwP⟩ := (mem_filter.mp hw).2
    unfold xEnd
    by_cases h : inPhase j' e' w
    · simp only [h, ite_true]; exact ⟨mem_filter.mpr ⟨mem_univ _, hwe, h⟩, hwP⟩
    · simp only [h, ite_false, flip_flip]
      exact ⟨mem_filter.mpr ⟨mem_univ _, (inPhase_flip_self' j e w).mpr hwe,
        (inPhase_flip_other' hjj e' w).mpr h⟩, hwP.symm⟩
  have hxj' : ∀ w ∈ halfCnt P j' e', xEnd j e j' w ∈ X ∧ P.Adj (xEnd j e j' w)
      (flip j' (xEnd j e j' w)) := by
    intro w hw
    obtain ⟨-, hwe, hwP⟩ := (mem_filter.mp hw).2
    unfold xEnd
    by_cases h : inPhase j e w
    · simp only [h, ite_true]; exact ⟨mem_filter.mpr ⟨mem_univ _, h, hwe⟩, hwP⟩
    · simp only [h, ite_false, flip_flip]
      exact ⟨mem_filter.mpr ⟨mem_univ _, (inPhase_flip_other' (Ne.symm hjj) e w).mpr h,
        (inPhase_flip_self' j' e' w).mpr hwe⟩, hwP.symm⟩
  -- the `X`-end determines the rung
  have hback : ∀ (i i' : Fin m) (ee : Bool) (w : Cube m), w i = false →
      (if xEnd i' ee i w i = false then xEnd i' ee i w else flip i (xEnd i' ee i w)) = w := by
    intro i i' ee w hw
    unfold xEnd
    by_cases h : inPhase i' ee w
    · simp [h, hw]
    · simp [h, flip_apply_self, hw, flip_flip]
  have hinj : ∀ (i i' : Fin m) (ee e2 : Bool), Set.InjOn (xEnd i' e2 i)
      (halfCnt P i ee : Set (Cube m)) := by
    intro i i' ee e2 w hw w' hw' h
    have hw0 := (mem_filter.mp (mem_coe.mp hw)).2.1
    have hw0' := (mem_filter.mp (mem_coe.mp hw')).2.1
    rw [← hback i i' e2 w hw0, ← hback i i' e2 w' hw0', h]
  set Aset := (halfCnt P j e).image (xEnd j' e' j)
  set Bset := (halfCnt P j' e').image (xEnd j e j')
  have hA : Aset.card = (halfCnt P j e).card := card_image_of_injOn (hinj j j' e e')
  have hB : Bset.card = (halfCnt P j' e').card := card_image_of_injOn (hinj j' j e' e)
  have hAB : Disjoint Aset Bset := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    obtain ⟨w', hw', he⟩ := mem_image.mp hx'
    have e1 := (hxj w hw).2
    have e2 := (hxj' w' hw').2
    rw [he] at e2
    exact hjj (flip_eq_flip_iff.mp (hP _ _ _ e1 e2))
  have hsub : Aset ∪ Bset ⊆ X := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h; exact (hxj w hw).1
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h; exact (hxj' w hw).1
  -- `|X| ≤ 2^{m-2}`
  set E := univ.filter fun v : Cube m => v j = false ∧ (IsEven v ↔ e = true)
  have hE : 4 * E.card = 2 ^ m := card_bufHalf hm j e
  have hX : X.card ≤ E.card := by
    apply card_le_card_of_injOn (fun x => if x j = false then x else flip j x)
    · intro x hx
      obtain ⟨hxe, -⟩ := (mem_filter.mp (mem_coe.mp hx)).2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      beta_reduce
      by_cases h : x j = false
      · rw [if_pos h]
        exact ⟨h, by unfold inPhase at hxe; rwa [outEven_of_false h] at hxe⟩
      · rw [if_neg h]
        have hf : flip j x j = false := by rw [flip_apply_self]; simpa using h
        refine ⟨hf, ?_⟩
        have := (inPhase_flip_self' j e x).mpr hxe
        unfold inPhase at this; rwa [outEven_of_false hf] at this
    · intro x hx x' hx' h
      obtain ⟨-, hx2⟩ := (mem_filter.mp (mem_coe.mp hx)).2
      obtain ⟨-, hx2'⟩ := (mem_filter.mp (mem_coe.mp hx')).2
      simp only at h
      by_cases h1 : x j = false <;> by_cases h2 : x' j = false
      · rw [if_pos h1, if_pos h2] at h; exact h
      · rw [if_pos h1, if_neg h2] at h
        have : inPhase j' e' (flip j x') := h ▸ hx2
        exact absurd ((inPhase_flip_other' hjj e' x').mp this) (not_not.mpr hx2')
      · rw [if_neg h1, if_pos h2] at h
        have : inPhase j' e' (flip j x) := h.symm ▸ hx2'
        exact absurd ((inPhase_flip_other' hjj e' x).mp this) (not_not.mpr hx2)
      · rw [if_neg h1, if_neg h2] at h; exact flip_injective j h
  have := card_le_card hsub
  rw [card_union_of_disjoint hAB, hA, hB] at this
  omega

end X1362
