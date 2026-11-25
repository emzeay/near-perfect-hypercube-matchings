import X1362.WG1

/-!
# The repair section on the two slabs of a weak axis

`X1362-proof.md` l. 3183–3187 and 3385–3429. With a weak axis the repair
runs separately on the two slab charts, two `RepairHyp` instances with the
same background box `Q_D □ Q_R` and the same reserve flags `F`. Each slab
supplies seeds `Ch0_s` and an exact internal assignment for every erasure
containing them (`repair_box`). The erasure is closed once, from the union
of both seed sets (`erasure_closure`), so that one final erasure `U` serves
both slabs. The row certificate (`box_cert`) is taken in the box of either
slab (it depends only on `F` and the closure).
-/

namespace X1362

open Finset SimpleGraph Real

open Classical in
/-- The seed bound of `repair_box`. -/
noncomputable def seedBound {N D R h : ℕ} (X : RepairHyp N D R h) : ℕ :=
  X.Int'.card + h * X.Int'.card *
    (2 * (2 * (⌈1 / X.q⌉₊ * (Nat.log 2 (univ.filter fun v :
      {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ X.F) \ X.Int'} =>
      X.col v = true).card + 1)) + 1) + 2)

open Classical in
/-- **The repair section on two slabs with a common erasure.** -/
theorem repair_section_two (hBB : BonamiBeckner) {N D R h : ℕ} (X : Bool → RepairHyp N D R h)
    (F : Finset (Cube D)) (hXF : ∀ s, (X s).F = F)
    (a b sc Cb : ℕ) (haδ : a ≤ D - (X false).sF)
    (hCb : seedBound (X false) + seedBound (X true) ≤ Cb)
    (hnum : ∀ u U0c : ℕ, U0c ≤ Cb → U0c ≤ u → u ≤ Cb + sc →
      ((D - (X false).sF - a : ℕ) : ℝ) * (u - U0c) * log 2 ≤ u * log u → u ≤ Cb)
    (hresx : ∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S)) :
    ∃ U : Finset (Cube D), U.card ≤ Cb ∧ Disjoint U F ∧ (∀ s, ∀ v ∈ (X s).Int', v.1 ∈ U) ∧
      (∀ s, ∃ w₀ : Cube D × Cube R → Cube D × Cube R → ℝ,
        (∀ a b, 0 ≤ w₀ a b) ∧ (∀ a b, w₀ a b = w₀ b a) ∧ (∀ a b, w₀ a b ≤ (X s).K / h) ∧
        (∀ a b, w₀ a b ≠ 0 →
          a ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (X s).Int' ∧
          b ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (X s).Int' ∧
          a.1 ∈ U ∧ b.1 ∈ U ∧ (boxHost D R).Adj a b ∧ ¬ (X s).P.Adj a b) ∧
        (∀ a ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (X s).Int', a.1 ∈ U →
          ∑ b, w₀ a b = 1) ∧
        (∀ b ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (X s).Int', b.1 ∈ U →
          ∑ a, w₀ a b = 1)) ∧
      ∀ Y : Finset (Cube D × Cube R), (∀ q ∈ Y, q.1 ∉ U) → Y.card ≤ sc →
        min a b * Y.card ≤ gBdry (boxHost D R) (U ×ˢ univ) Y := by
  have hB : ∀ s, ∃ Ch0 : Finset (Cube D), Ch0.card ≤ seedBound (X s) ∧
      (∀ v ∈ (X s).Int', v.1 ∈ Ch0) ∧ (∀ x ∈ Ch0, x ∉ F) ∧
      ∀ U : Finset (Cube D), Ch0 ⊆ U → ∃ w₀ : Cube D × Cube R → Cube D × Cube R → ℝ,
        (∀ a b, 0 ≤ w₀ a b) ∧ (∀ a b, w₀ a b = w₀ b a) ∧ (∀ a b, w₀ a b ≤ (X s).K / h) ∧
        (∀ a b, w₀ a b ≠ 0 →
          a ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (X s).Int' ∧
          b ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (X s).Int' ∧
          a.1 ∈ U ∧ b.1 ∈ U ∧ (boxHost D R).Adj a b ∧ ¬ (X s).P.Adj a b) ∧
        (∀ a ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (X s).Int', a.1 ∈ U →
          ∑ b, w₀ a b = 1) ∧
        (∀ b ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (X s).Int', b.1 ∈ U →
          ∑ a, w₀ a b = 1) := by
    intro s
    obtain ⟨Ch0, h1, h2, h3, h4⟩ := repair_box hBB (X s)
    rw [hXF s] at h3 h4
    exact ⟨Ch0, by unfold seedBound; convert h1, h2, h3, h4⟩
  choose Ch hChc hChI hChF hw using hB
  set N0 := univ.filter fun x : Cube D => x ∉ F
  have hNR : ∀ x, x ∈ N0 ↔ x ∉ F := fun x => by simp [N0]
  set U0 := Ch false ∪ Ch true
  have hU0N : U0 ⊆ N0 := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact (hNR x).mpr (hChF false x h)
    · exact (hNR x).mpr (hChF true x h)
  have hU0C : U0.card ≤ Cb :=
    (card_union_le _ _).trans ((add_le_add (hChc false) (hChc true)).trans hCb)
  have hdeg : ∀ x ∈ N0, D - (X false).sF ≤ (univ.filter fun i : Fin D => flip i x ∈ N0).card := by
    intro x _
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin D))) (fun i => flip i x ∈ N0)
    have h2 : (univ.filter fun i : Fin D => ¬ flip i x ∈ N0) = flagD F x := by
      ext i; simp [flagD, hNR]
    rw [h2, card_univ, Fintype.card_fin] at h1
    have := (X false).hsF x
    rw [hXF false] at this
    omega
  obtain ⟨U, hU0U, hUN, hUC, hclose⟩ :=
    erasure_closure N0 a (D - (X false).sF) sc Cb hdeg haδ U0 hU0N hU0C
      (fun u h1 h2 h3 => hnum u U0.card hU0C h1 h2 h3)
  have hChU : ∀ s, Ch s ⊆ U := by
    intro s x hx
    apply hU0U
    cases s
    · exact mem_union_left _ hx
    · exact mem_union_right _ hx
  refine ⟨U, hUC, ?_, fun s v hv => hChU s (hChI s v hv), fun s => hw s U (hChU s), ?_⟩
  · rw [Finset.disjoint_left]; intro x hxU hxF; exact (hNR x).mp (hUN hxU) hxF
  · intro Y hYU hYc
    exact box_cert hNR hUN hclose hresx Y hYU hYc

end X1362
