import X1362.GaleFlow

/-!
# A matching from an injection

`clock-opening.md` l. 81–89. Let `σ` be injective on a finite set `S`,
change colour (`col (σ a) ≠ col a`, physical parity), and move every
vertex. Then some matching uses only edges `{a, σ a}` with `a ∈ S`, covers
`S`, and uses no vertex outside `S ∪ σ S`.
* A vertex of `S` with no preimage in `S` is matched to its image, and both
  are removed.
* If `σ` permutes `S`, it maps each colour class into the other, and the
  edges `{a, σ a}` with `a` of colour `false` form a perfect matching of `S`.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

/-- **A matching from a colour-changing injection.** -/
theorem alt_matching (col : V → Bool) (σ : V → V) :
    ∀ S : Finset V, Set.InjOn σ S → (∀ a ∈ S, col (σ a) ≠ col a) →
      ∃ N : Finset (V × V), (∀ e ∈ N, e.1 ∈ S ∧ e.2 = σ e.1) ∧
        (∀ e ∈ N, ∀ e' ∈ N, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) ∧
        (∀ a ∈ S, ∃ e ∈ N, a = e.1 ∨ a = e.2) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hinj hcol
  by_cases hA : ∃ a ∈ S, ∀ c ∈ S, σ c ≠ a
  · obtain ⟨a, haS, hna⟩ := hA
    set b := σ a
    have hba : b ≠ a := fun h => hcol a haS (by rw [show σ a = a from h])
    set S' := (S.erase a).erase b
    have hS' : S' ⊂ S := by
      refine lt_of_le_of_lt (erase_subset _ _) (erase_ssubset haS)
    obtain ⟨N', hN1, hN2, hN3⟩ := ih S' hS' (hinj.mono (by
      intro x hx; exact mem_of_mem_erase (mem_of_mem_erase hx)))
      (fun c hc => hcol c (mem_of_mem_erase (mem_of_mem_erase hc)))
    -- vertices of `N'` avoid `a` and `b`
    have hav : ∀ e ∈ N', e.1 ≠ a ∧ e.1 ≠ b ∧ e.2 ≠ a ∧ e.2 ≠ b := by
      intro e he
      obtain ⟨h1, h2⟩ := hN1 e he
      have hc1 : e.1 ≠ b := (ne_of_mem_erase h1)
      have hc2 : e.1 ≠ a := ne_of_mem_erase (mem_of_mem_erase h1)
      have heS : e.1 ∈ S := mem_of_mem_erase (mem_of_mem_erase h1)
      refine ⟨hc2, hc1, ?_, ?_⟩
      · rw [h2]; exact hna _ heS
      · rw [h2]; intro h; exact hc2 (hinj heS haS h)
    refine ⟨insert (a, b) N', ?_, ?_, ?_⟩
    · intro e he
      rcases mem_insert.mp he with rfl | he
      · exact ⟨haS, rfl⟩
      · obtain ⟨h1, h2⟩ := hN1 e he
        exact ⟨mem_of_mem_erase (mem_of_mem_erase h1), h2⟩
    · intro e he e' he' hne
      rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp he' with rfl | he'
      · exact absurd rfl hne
      · obtain ⟨h1, h2, h3, h4⟩ := hav e' he'
        exact ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hav e he
        exact ⟨h1, h2, h3, h4⟩
      · exact hN2 e he e' he' hne
    · intro c hc
      by_cases hca : c = a
      · exact ⟨(a, b), mem_insert_self _ _, Or.inl hca⟩
      by_cases hcb : c = b
      · exact ⟨(a, b), mem_insert_self _ _, Or.inr hcb⟩
      obtain ⟨e, he, h⟩ := hN3 c (mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, hc⟩⟩)
      exact ⟨e, mem_insert_of_mem he, h⟩
  · -- `σ` permutes `S`
    push Not at hA
    refine ⟨(S.filter fun a => col a = false).image fun a => (a, σ a), ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      exact ⟨(mem_filter.mp ha).1, rfl⟩
    · intro e he e' he' hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp he
      obtain ⟨a', ha', rfl⟩ := mem_image.mp he'
      obtain ⟨haS, hac⟩ := mem_filter.mp ha
      obtain ⟨haS', hac'⟩ := mem_filter.mp ha'
      have haa : a ≠ a' := fun h => hne (by rw [h])
      refine ⟨haa, ?_, ?_, ?_⟩
      · intro h
        have h1 := hcol a' haS'
        have h2 : col a = col (σ a') := congrArg col h
        rw [← h2, hac, hac'] at h1; exact h1 rfl
      · intro h
        have h1 := hcol a haS
        have h2 : col (σ a) = col a' := congrArg col h
        rw [h2, hac, hac'] at h1; exact h1 rfl
      · intro h; exact haa (hinj haS haS' h)
    · intro c hc
      cases hcc : col c
      · exact ⟨(c, σ c), mem_image.mpr ⟨c, mem_filter.mpr ⟨hc, hcc⟩, rfl⟩, Or.inl rfl⟩
      · obtain ⟨d, hdS, hdc⟩ := hA c hc
        have hdcol : col d = false := by
          have := hcol d hdS; rw [hdc, hcc] at this; cases h : col d <;> simp_all
        exact ⟨(d, σ d), mem_image.mpr ⟨d, mem_filter.mpr ⟨hdS, hdcol⟩, rfl⟩, Or.inr hdc.symm⟩

end X1362
