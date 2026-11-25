import X1362.Packets

/-!
# The quarter split

`packet-transport.md` l. 103–110. Rows are grouped by their marked axis, and
each unmarked row is a singleton. When no group holds more than half of the
`N ≥ 2` rows, some union of whole groups holds between a quarter and three
quarters of them.

**Proof.** Among subfamilies holding at least `N/4`, take one of least size.
Removing a nonempty group keeps at least `N/4` unless the family holds at
most `3N/4`.
-/

namespace X1362

open Finset

/-- **The quarter split.** -/
theorem quarter_split {κ : Type*} [DecidableEq κ] (K : Finset κ) (sz : κ → ℕ)
    (hhalf : ∀ k ∈ K, 2 * sz k ≤ ∑ j ∈ K, sz j) :
    ∃ T ⊆ K, ∑ j ∈ K, sz j ≤ 4 * ∑ j ∈ T, sz j ∧
      4 * ∑ j ∈ T, sz j ≤ 3 * ∑ j ∈ K, sz j := by
  set N := ∑ j ∈ K, sz j
  set Q := K.powerset.filter fun T => N ≤ 4 * ∑ j ∈ T, sz j
  have hQ : Q.Nonempty := ⟨K, mem_filter.mpr ⟨mem_powerset_self K, by omega⟩⟩
  obtain ⟨T, hTQ, hTmin⟩ := Q.exists_min_image (fun T => ∑ j ∈ T, sz j) hQ
  obtain ⟨hTK, hTN⟩ := mem_filter.mp hTQ
  have hTK' := mem_powerset.mp hTK
  refine ⟨T, hTK', hTN, ?_⟩
  by_contra hbig
  push Not at hbig
  -- a group of positive size in `T`
  obtain ⟨k, hkT, hk⟩ : ∃ k ∈ T, 0 < sz k := by
    by_contra h; push Not at h
    have : ∑ j ∈ T, sz j = 0 := sum_eq_zero fun j hj => Nat.le_zero.mp (h j hj)
    omega
  have hsum : ∑ j ∈ T.erase k, sz j + sz k = ∑ j ∈ T, sz j := sum_erase_add _ _ hkT
  have hhk := hhalf k (hTK' hkT)
  have hmem : T.erase k ∈ Q :=
    mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hTK'), by omega⟩
  have := hTmin _ hmem
  omega

end X1362
