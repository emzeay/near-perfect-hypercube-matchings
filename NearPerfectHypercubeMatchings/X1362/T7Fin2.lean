import X1362.T7Fin1

/-!
# Theorem 7, stage F: the punctured cube after suppression

`sparse-signed-completion.md` l. 250–260. After the selection is suppressed,
each surviving vertex is the only one left at its label. The labels that are
gone are the deleted labels, the centers, and the ends of used witnesses.
They lie in distinct rows and have buffer parity `q`.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

/-- The labels with no surviving vertex. -/
noncomputable def remL (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n))
    (dir : Cube n → Fin n) (q : Bool) (Jw : SimpleGraph (SignedVert H A))
    (Mb : SimpleGraph (Cube S.card)) : Finset (Cube n) :=
  A ∪ centersOf H dir ∪ endLabels (usedW P S q Jw Mb)

section Rem

variable {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
  (hP : IsPairing P) {Jw : SimpleGraph (SignedVert H A)} {I : Fin n} {e : Bool}
  (hJw : AcyclicSel P I e Jw) {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
  (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) {Mb : SimpleGraph (Cube S.card)}

lemma endLabels_mono {J J' : SimpleGraph (SignedVert H A)} (h : J ≤ J') :
    endLabels J ⊆ endLabels J' := by
  classical
  intro v hv
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
  obtain ⟨y, hy⟩ := (mem_filter.mp hx).2
  exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, y, h hy⟩, rfl⟩

lemma remL_sub : remL P S dir q Jw Mb ⊆ H ∪ A ∪ endLabels Jw ∪ centersOf H dir := by
  intro v hv
  rcases mem_union.mp hv with h | h
  · rcases mem_union.mp h with h | h
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
    · exact mem_union_right _ h
  · exact mem_union_left _ (mem_union_right _ (endLabels_mono usedW_le h))

/-- One of two distinct copies of a label is the relocated copy. -/
lemma relocV_of_ne {x y : SignedVert H A} (hxy : x.proj = y.proj) (hne : x ≠ y) :
    RelocV (usedW P S q Jw Mb) x ∨ RelocV (usedW P S q Jw Mb) y := by
  rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> rcases y with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
    simp only [SignedVert.proj] at hxy <;> subst hxy
  · exact absurd rfl hne
  · by_cases h : ∃ z, (usedW P S q Jw Mb).Adj (Sum.inr ⟨v, hw⟩) z
    · left; exact ⟨hw, h⟩
    · right; exact h
  · by_cases h : ∃ z, (usedW P S q Jw Mb).Adj (Sum.inr ⟨v, hv⟩) z
    · right; exact ⟨hv, h⟩
    · left; exact h
  · exact absurd rfl hne

include hprep in
/-- A relocated copy is matched by the selection. -/
lemma matched_of_relocV {x : SignedVert H A} (hx : RelocV (usedW P S q Jw Mb) x) :
    ∃ z, (selG P S dir q Jw Mb).Adj x z := by
  have hu := relocV_proj hx
  refine ⟨origV (cen dir x.proj) (cen_notMem_A hprep hu), Or.inr ⟨?_, x.proj, hu,
    Or.inl ⟨rfl, hx, rfl⟩⟩⟩
  intro h
  apply cen_notMem_H hprep hu
  have h2 : x.proj = cen dir x.proj := congrArg SignedVert.proj h
  exact Eq.mp (congrArg (· ∈ H) h2) hu

include hyp hprep in
/-- A center is matched by the selection. -/
lemma matched_of_center {x : SignedVert H A} {u : Cube n} (hu : u ∈ H)
    (hx : x.proj = cen dir u) : ∃ z, (selG P S dir q Jw Mb).Adj x z := by
  have huA : u ∉ A := fun h => Finset.disjoint_left.mp hyp.disj hu h
  have hR : ∃ y : SignedVert H A, y.proj = u ∧ RelocV (usedW P S q Jw Mb) y := by
    by_cases h : ∃ z, (usedW P S q Jw Mb).Adj (copyV u hu) z
    · exact ⟨origV u huA, rfl, hu, h⟩
    · exact ⟨copyV u hu, rfl, h⟩
  obtain ⟨y, hy, hyr⟩ := hR
  refine ⟨y, Or.inr ⟨?_, u, hu, Or.inr ⟨hy, hyr, hx⟩⟩⟩
  intro h; subst h
  exact cen_notMem_H hprep hu (hx ▸ hy ▸ hu)

/-- Vertices matched by the selection. -/
lemma matched_cases {x z : SignedVert H A} (h : (selG P S dir q Jw Mb).Adj x z) :
    (∃ z, (usedW P S q Jw Mb).Adj x z) ∨ RelocV (usedW P S q Jw Mb) x ∨
      ∃ u ∈ H, x.proj = cen dir u := by
  rcases h with h | ⟨-, u, hu, h⟩
  · exact Or.inl ⟨z, h⟩
  · rcases h with ⟨-, hr, -⟩ | ⟨-, -, hc⟩
    · exact Or.inr (Or.inl hr)
    · exact Or.inr (Or.inr ⟨u, hu, hc⟩)

open Classical in
include hyp hJw hprep in
/-- Surviving vertices sit at labels that are not removed. -/
lemma proj_notMem_remL {x : SignedVert H A}
    (hx : x ∈ unmatchedBy (selG P S dir q Jw Mb) univ) : x.proj ∉ remL P S dir q Jw Mb := by
  have hxu := (mem_unmatchedBy.mp hx).2
  intro hmem
  rcases mem_union.mp hmem with h | h
  · rcases mem_union.mp h with h | h
    · exact proj_notMem_A x hyp.disj h
    · obtain ⟨u, hu, hcu⟩ := mem_image.mp h
      exact hxu (matched_of_center hyp hprep hu hcu.symm)
  · obtain ⟨w, hw, hwx⟩ := mem_image.mp h
    obtain ⟨z, hz⟩ := (mem_filter.mp hw).2
    by_cases hne : x = w
    · subst hne; exact hxu ⟨z, Or.inl hz⟩
    · rcases relocV_of_ne hwx.symm hne with hr | hr
      · exact hxu (matched_of_relocV hprep hr)
      · exact relocV_not_end hyp hJw hr ⟨z, hz⟩

open Classical in
include hprep in
/-- Each surviving label has one surviving vertex. -/
lemma surv_unique {x y : SignedVert H A} (hx : x ∈ unmatchedBy (selG P S dir q Jw Mb) univ)
    (hy : y ∈ unmatchedBy (selG P S dir q Jw Mb) univ) (hxy : x.proj = y.proj) : x = y := by
  by_contra hne
  rcases relocV_of_ne hxy hne with hr | hr
  · exact (mem_unmatchedBy.mp hx).2 (matched_of_relocV hprep hr)
  · exact (mem_unmatchedBy.mp hy).2 (matched_of_relocV hprep hr)

open Classical in
/-- Each label that is not removed has a surviving vertex. -/
lemma surv_exists {v : Cube n} (hv : v ∉ remL P S dir q Jw Mb) :
    ∃ x ∈ unmatchedBy (selG P S dir q Jw Mb) univ, x.proj = v := by
  have hvA : v ∉ A := fun h => hv (mem_union_left _ (mem_union_left _ h))
  have hvc : v ∉ centersOf H dir := fun h => hv (mem_union_left _ (mem_union_right _ h))
  have hvE : v ∉ endLabels (usedW P S q Jw Mb) := fun h => hv (mem_union_right _ h)
  refine ⟨origV v hvA, mem_unmatchedBy.mpr ⟨mem_univ _, ?_⟩, rfl⟩
  rintro ⟨z, hz⟩
  rcases matched_cases hz with ⟨z', hz'⟩ | hr | ⟨u, hu, hcu⟩
  · exact hvE (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, z', hz'⟩, rfl⟩)
  · obtain ⟨hvH, z', hz'⟩ := hr
    exact hvE (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, z', hz'⟩, rfl⟩)
  · exact hvc (mem_image.mpr ⟨u, hu, hcu.symm⟩)

include hprep in
/-- Removed labels lie in distinct rows. -/
lemma remL_injOn : Set.InjOn (baseProj S) (remL P S dir q Jw Mb) := fun x hx y hy h =>
  baseProj_injOn_of_sep hprep.sep (remL_sub hx) (remL_sub hy) h

include hprep in
/-- Removed labels have buffer parity `q`. -/
lemma remL_par {v : Cube n} (hv : v ∈ remL P S dir q Jw Mb) :
    IsEven (bufProj S v) ↔ q = true := hprep.par v (remL_sub hv)

end Rem

end X1362
