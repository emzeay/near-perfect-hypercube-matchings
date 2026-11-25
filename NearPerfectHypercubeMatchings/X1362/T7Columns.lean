import X1362.T7Defs

/-!
# Theorem 7, preparation: the binary columns of the distinguished labels

`sparse-signed-completion.md` l. 107–126 and l. 145–148.  For a set `Dl` of
distinguished labels and a reference label `x₀`, the column of coordinate `i`
records where the labels of `Dl` differ from `x₀` in coordinate `i`.  A
*reserved* set is an independent set of columns spanning the columns of the
nonpermanent coordinates.  Returning a suitable subset of the reserved axes to
the buffer makes all distinguished labels have one buffer parity.
-/

namespace X1362

open SimpleGraph Finset Submodule

variable {n : ℕ}

/-- The binary column of coordinate `i` on the distinguished labels. -/
def column (Dl : Finset (Cube n)) (x₀ : Cube n) (i : Fin n) : Dl → ZMod 2 :=
  fun x => if x.1 i = x₀ i then 0 else 1

/-- A reserved set for the nonpermanent coordinates `N`. -/
def ResOK (Dl : Finset (Cube n)) (x₀ : Cube n) (N Res : Finset (Fin n)) : Prop :=
  Res ⊆ N ∧ LinearIndepOn (ZMod 2) (column Dl x₀) (Res : Set (Fin n)) ∧
    ∀ i ∈ N, column Dl x₀ i ∈ span (ZMod 2) (column Dl x₀ '' (Res : Set (Fin n)))

variable {Dl : Finset (Cube n)} {x₀ : Cube n}

/-- Reserved sets exist (l. 110–111). -/
lemma exists_resOK (N : Finset (Fin n)) : ∃ Res, ResOK Dl x₀ N Res := by
  classical
  induction N using Finset.induction_on with
  | empty => exact ⟨∅, by simp [ResOK, LinearIndepOn]⟩
  | @insert k N hk ih =>
    obtain ⟨Res, hsub, hind, hspan⟩ := ih
    by_cases hc : column Dl x₀ k ∈ span (ZMod 2) (column Dl x₀ '' (Res : Set (Fin n)))
    · refine ⟨Res, hsub.trans (subset_insert _ _), hind, ?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hc
      · exact hspan i hi
    · refine ⟨insert k Res, insert_subset_insert _ hsub, ?_, ?_⟩
      · rw [coe_insert]; exact hind.insert hc
      · intro i hi
        rw [coe_insert, Set.image_insert_eq]
        rcases mem_insert.mp hi with rfl | hi
        · exact subset_span (Set.mem_insert _ _)
        · exact span_mono (Set.subset_insert _ _) (hspan i hi)

/-- A reserved set has at most `|Dl|` axes. -/
lemma ResOK.card_le {N Res : Finset (Fin n)} (h : ResOK Dl x₀ N Res) : Res.card ≤ Dl.card := by
  classical
  have h1 := h.2.1.fintype_card_le_finrank
  simpa [Module.finrank_fintype_fun_eq_card] using h1

/-- Promoting a buffer axis keeps the reserved set (l. 124–125). -/
lemma ResOK.erase_buffer {N Res : Finset (Fin n)} (h : ResOK Dl x₀ N Res) {k : Fin n}
    (hk : k ∉ Res) : ResOK Dl x₀ (N.erase k) Res :=
  ⟨fun i hi => mem_erase.mpr ⟨fun h' => hk (h' ▸ hi), h.1 hi⟩, h.2.1,
    fun i hi => h.2.2 i (mem_of_mem_erase hi)⟩

/-- Promoting a reserved axis needs at most one replacement (l. 119–127). -/
lemma ResOK.erase_reserved {N Res : Finset (Fin n)} (h : ResOK Dl x₀ N Res) {k : Fin n}
    (hk : k ∈ Res) : ∃ Res', Res.erase k ⊆ Res' ∧ Res'.card ≤ Res.card ∧
      ResOK Dl x₀ (N.erase k) Res' := by
  classical
  obtain ⟨hsub, hind, hspan⟩ := h
  set R₀ := Res.erase k
  have hind₀ : LinearIndepOn (ZMod 2) (column Dl x₀) (R₀ : Set (Fin n)) :=
    hind.mono (by simp [R₀])
  by_cases hall : ∀ i ∈ N.erase k, column Dl x₀ i ∈ span (ZMod 2) (column Dl x₀ '' (R₀ : Set (Fin n)))
  · refine ⟨R₀, subset_rfl, card_erase_le, ?_, hind₀, hall⟩
    intro i hi
    exact mem_erase.mpr ⟨(mem_erase.mp hi).1, hsub (mem_of_mem_erase hi)⟩
  · push Not at hall
    obtain ⟨k', hk'N, hk'⟩ := hall
    have hk'R : k' ∉ R₀ := fun h => hk' (subset_span ⟨k', h, rfl⟩)
    refine ⟨insert k' R₀, subset_insert _ _, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hk'R, card_erase_of_mem hk]
      have := card_pos.mpr ⟨k, hk⟩; omega
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hk'N
      · exact mem_erase.mpr ⟨(mem_erase.mp hi).1, hsub (mem_of_mem_erase hi)⟩
    · rw [coe_insert]; exact hind₀.insert hk'
    · -- the old span is recovered by exchange
      have hRes : (Res : Set (Fin n)) = insert k (R₀ : Set (Fin n)) := by
        simp [R₀, Set.insert_eq_of_mem (mem_coe.mpr hk)]
      have hkspan : column Dl x₀ k ∈
          span (ZMod 2) (insert (column Dl x₀ k') (column Dl x₀ '' (R₀ : Set (Fin n)))) := by
        apply mem_span_insert_exchange
        · have := hspan k' (mem_of_mem_erase hk'N)
          rw [hRes, Set.image_insert_eq] at this
          exact this
        · exact hk'
      intro i hi
      have hi' := hspan i (mem_of_mem_erase hi)
      rw [hRes, Set.image_insert_eq] at hi'
      rw [coe_insert, Set.image_insert_eq]
      refine span_le.mpr ?_ hi'
      intro v hv
      rcases hv with rfl | hv
      · exact hkspan
      · exact subset_span (Set.mem_insert_of_mem _ hv)

/-- **Returning reserved axes** (l. 145–148): some subset `R'` of the reserved
axes makes every distinguished label differ from `x₀` in an even number of
coordinates of `Buf ∪ R'`, where `Buf` is the rest of the nonpermanent axes. -/
lemma ResOK.return_subset {N Res : Finset (Fin n)} (h : ResOK Dl x₀ N Res) :
    ∃ R' ⊆ Res, ∀ x ∈ Dl, Even ((((N \ Res) ∪ R').filter fun i => x i ≠ x₀ i).card) := by
  classical
  obtain ⟨hsub, -, hspan⟩ := h
  set v : Dl → ZMod 2 := ∑ i ∈ N \ Res, column Dl x₀ i
  have hv : v ∈ span (ZMod 2) (column Dl x₀ '' (Res : Set (Fin n))) :=
    sum_mem fun i hi => hspan i (mem_sdiff.mp hi).1
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hv
  obtain ⟨c, hc⟩ := hv
  have hc01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  set R' := Res.filter fun i => c i = 1
  have hR'sum : ∑ i ∈ R', column Dl x₀ i = v := by
    rw [← hc, sum_filter]
    apply sum_congr rfl
    intro i _
    rcases hc01 (c i) with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨R', filter_subset _ _, fun x hx => ?_⟩
  have hdisj : Disjoint (N \ Res) R' := by
    rw [Finset.disjoint_left]; intro i hi hi'
    exact (mem_sdiff.mp hi).2 (mem_filter.mp hi').1
  have hzero : ∑ i ∈ (N \ Res) ∪ R', column Dl x₀ i = 0 := by
    rw [sum_union hdisj, hR'sum]
    funext y
    simp only [Pi.add_apply, Pi.zero_apply]
    have : ∀ a : ZMod 2, a + a = 0 := by decide
    exact this _
  have hx' := congrFun hzero ⟨x, hx⟩
  rw [Finset.sum_apply] at hx'
  simp only [column, Pi.zero_apply] at hx'
  rw [← ZMod.natCast_eq_zero_iff_even, card_filter, Nat.cast_sum]
  rw [← hx']
  apply sum_congr rfl
  intro i _
  by_cases h : x i = x₀ i <;> simp [h]

end X1362
