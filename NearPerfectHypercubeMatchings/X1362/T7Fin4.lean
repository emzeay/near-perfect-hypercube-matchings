import X1362.T7Fin3

/-!
# Theorem 7, stage F: pair identities

`sparse-signed-completion.md` l. 261–266, 270–272. A label is *clean* if its
original vertex survives and its `P` mate is a surviving original vertex.
Then the pair survives unchanged in the prepared pairing. Fewer than `16r`
labels are not clean. This bound covers both the pair identities lost and
the ones introduced by suppression and relabeling.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

/-- An original (not newly copied) vertex. -/
def IsOrig (x : SignedVert H A) : Prop := ∃ v h, x = origV v h

/-- A clean label: its original vertex survives, and its `P` mate is a
surviving original vertex. -/
def CleanL (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (dir : Cube n → Fin n)
    (q : Bool) (Jw : SimpleGraph (SignedVert H A)) (Mb : SimpleGraph (Cube S.card))
    (w : Cube n) : Prop :=
  ∃ hw : w ∉ A, origV w hw ∈ survV P S dir q Jw Mb ∧
    ∃ y, P.Adj (origV w hw) y ∧ y ∈ survV P S dir q Jw Mb ∧ IsOrig y

lemma boxOf_origV (S : Finset (Fin n)) {w : Cube n} (hw : w ∉ A) :
    boxOf S (origV w hw : SignedVert H A) = splitEquiv S w := rfl

section Clean

variable {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
  (hP : IsPairing P) {Jw : SimpleGraph (SignedVert H A)} {I : Fin n} {e : Bool}
  (hJw : AcyclicSel P I e Jw) {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
  (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) {Mb : SimpleGraph (Cube S.card)}

include hprep in
/-- **A clean label keeps its pair**: its box position is paired, in the
prepared pairing, with the position of its original mate. -/
lemma clean_pair {w : Cube n} (hw : CleanL P S dir q Jw Mb w) :
    ∃ w', origAdj P w w' ∧
      (boxP P S dir q Jw Mb).Adj (splitEquiv S w) (splitEquiv S w') := by
  obtain ⟨hwA, hx, y, hxy, hy, v, hv, rfl⟩ := hw
  refine ⟨v, ⟨hwA, hv, hxy⟩, ?_, origV w hwA, origV v hv,
    ⟨hx, hy, hxy.ne, Adj.reachable (Or.inl hxy)⟩, rfl, rfl⟩
  intro h
  exact hxy.ne (boxOf_injOn hprep hx hy h)

/-- The `P` mate. -/
noncomputable def mateOf (hP : IsPairing P) (x : SignedVert H A) : SignedVert H A :=
  (hP x).exists.choose

lemma mateOf_adj (x : SignedVert H A) : P.Adj x (mateOf hP x) := (hP x).exists.choose_spec

lemma mateOf_mateOf (x : SignedVert H A) : mateOf hP (mateOf hP x) = x :=
  (hP _).unique (mateOf_adj hP _) (mateOf_adj hP x).symm

open Classical in
include hyp hJw hprep in
/-- Vertices matched by the selection: at most `2|J| + 2h`. -/
lemma card_matched :
    (endVerts (selG P S dir q Jw Mb)).card ≤ 2 * Jw.edgeFinset.card + 2 * H.card := by
  set R1 := univ.filter fun x : SignedVert H A => RelocV (usedW P S q Jw Mb) x
  set R2 := univ.filter fun x : SignedVert H A => x.proj ∈ centersOf H dir
  have hsub : endVerts (selG P S dir q Jw Mb) ⊆ endVerts Jw ∪ R1 ∪ R2 := by
    intro x hx
    obtain ⟨z, hz⟩ := (mem_filter.mp hx).2
    rcases matched_cases hz with ⟨z', hz'⟩ | hr | ⟨u, hu, hcu⟩
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, z', usedW_le hz'⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hr⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨u, hu, hcu.symm⟩⟩)
  have h1 : R1.card ≤ H.card := by
    apply card_le_card_of_injOn SignedVert.proj
    · intro x hx; exact relocV_proj (mem_filter.mp (mem_coe.mp hx)).2
    · intro x hx y hy h
      exact relocV_eq hyp hJw h (mem_filter.mp (mem_coe.mp hx)).2 (mem_filter.mp (mem_coe.mp hy)).2
  have h2 : R2.card ≤ H.card := by
    refine (card_le_card_of_injOn SignedVert.proj (t := centersOf H dir) ?_ ?_).trans
      card_image_le
    · intro x hx; exact (mem_filter.mp (mem_coe.mp hx)).2
    · intro x hx y hy h
      obtain ⟨u, hu, hcu⟩ := mem_image.mp (mem_filter.mp (mem_coe.mp hx)).2
      exact eq_of_proj_eq_of_notMem h (by rw [← hcu]; exact cen_notMem_H hprep hu)
  have h0 := card_endVerts_le Jw
  have u1 := card_le_card hsub
  have u2 := card_union_le (endVerts Jw ∪ R1) R2
  have u3 := card_union_le (endVerts Jw) R1
  omega

open Classical in
lemma card_copies : (univ.filter fun x : SignedVert H A => ¬ IsOrig x).card ≤ H.card := by
  apply card_le_card_of_injOn SignedVert.proj
  · intro x hx
    rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact absurd ⟨v, hv, rfl⟩ (mem_filter.mp (mem_coe.mp hx)).2
    · exact hv
  · intro x hx y hy h
    rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact absurd ⟨v, hv, rfl⟩ (mem_filter.mp (mem_coe.mp hx)).2
    rcases y with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact absurd ⟨w, hw, rfl⟩ (mem_filter.mp (mem_coe.mp hy)).2
    simp only [SignedVert.proj] at h; subst h; rfl

open Classical in
include hyp hP hJw hprep in
/-- **Fewer than `16r` labels are not clean** (l. 262–266, 270–272). -/
theorem card_notClean (hJwc : Jw.edgeFinset.card ≤ r) :
    (univ.filter fun w => ¬ CleanL P S dir q Jw Mb w).card ≤ 16 * r := by
  set M := endVerts (selG P S dir q Jw Mb)
  set C := univ.filter fun x : SignedVert H A => ¬ IsOrig x
  have hsub : (univ.filter fun w => ¬ CleanL P S dir q Jw Mb w) ⊆
      A ∪ M.image SignedVert.proj ∪ M.image (fun y => (mateOf hP y).proj) ∪
        C.image (fun y => (mateOf hP y).proj) := by
    intro w hw
    have hwc := (mem_filter.mp hw).2
    by_cases hwA : w ∈ A
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ hwA))
    set x : SignedVert H A := origV w hwA
    by_cases hx : x ∈ survV P S dir q Jw Mb
    · set y := mateOf hP x
      have hyx : mateOf hP y = x := mateOf_mateOf hP x
      by_cases hy : y ∈ survV P S dir q Jw Mb
      · by_cases hyo : IsOrig y
        · exact absurd ⟨hwA, hx, y, mateOf_adj hP x, hy, hyo⟩ hwc
        · exact mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, hyo⟩,
            by rw [hyx]; rfl⟩)
      · have : y ∈ M := by
          by_contra hyM
          exact hy (mem_unmatchedBy.mpr ⟨mem_univ _, fun ⟨z, hz⟩ =>
            hyM (mem_filter.mpr ⟨mem_univ _, z, hz⟩)⟩)
        exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y, this, by rw [hyx]; rfl⟩))
    · have : x ∈ M := by
        by_contra hxM
        exact hx (mem_unmatchedBy.mpr ⟨mem_univ _, fun ⟨z, hz⟩ =>
          hxM (mem_filter.mpr ⟨mem_univ _, z, hz⟩)⟩)
      exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨x, this, rfl⟩)))
  have hM : M.card ≤ 2 * Jw.edgeFinset.card + 2 * H.card := card_matched hyp hJw hprep
  have hC : C.card ≤ H.card := card_copies
  have u1 := card_le_card hsub
  have u2 := card_union_le (A ∪ M.image SignedVert.proj ∪ M.image (fun y => (mateOf hP y).proj))
    (C.image (fun y => (mateOf hP y).proj))
  have u3 := card_union_le (A ∪ M.image SignedVert.proj) (M.image (fun y => (mateOf hP y).proj))
  have u4 := card_union_le A (M.image SignedVert.proj)
  have i3 : (C.image fun y => (mateOf hP y).proj).card ≤ C.card := card_image_le
  have i1 : (M.image SignedVert.proj).card ≤ M.card := card_image_le
  have i2 : (M.image fun y => (mateOf hP y).proj).card ≤ M.card := card_image_le
  have := hyp.hr
  omega

end Clean

end X1362
