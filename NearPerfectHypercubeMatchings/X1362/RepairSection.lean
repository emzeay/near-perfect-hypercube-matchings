import X1362.RepairBox
import X1362.RepairClose
import X1362.RepairCert

/-!
# Internal repair and the surviving row boundary: the section output

`X1362-proof.md` l. 3167–3428. From `RepairHyp` (`repair_box`), close the
erasure in the background cube starting from the seed addresses
(`erasure_closure`, nonreserve degree at least `D - sF`), then obtain the
exact internal assignment on the final erasure `U` and the surviving-row
certificate (`box_cert`, from the closure boundary and the internal reserve
expansion `hresx`). The closure numerics `hnum` remain explicit hypotheses.
-/

namespace X1362

open Finset SimpleGraph Real

open Classical in
/-- **The output of the repair section.** -/
theorem repair_section (hBB : BonamiBeckner) {N D R h : ℕ} (X : RepairHyp N D R h)
    (a b sc Cb : ℕ) (haδ : a ≤ D - X.sF)
    (hCb : X.Int'.card + h * X.Int'.card *
        (2 * (2 * (⌈1 / X.q⌉₊ * (Nat.log 2 (univ.filter fun v :
          {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ X.F) \ X.Int'} =>
          X.col v = true).card + 1)) + 1) + 2) ≤ Cb)
    (hnum : ∀ u U0c : ℕ, U0c ≤ Cb → U0c ≤ u → u ≤ Cb + sc →
      ((D - X.sF - a : ℕ) : ℝ) * (u - U0c) * log 2 ≤ u * log u → u ≤ Cb)
    (hresx : ∀ S ⊆ X.F, S.card ≤ sc → b * S.card ≤ bdryTo S (X.F \ S)) :
    let Lv := (univ.filter fun q : Cube D × Cube R => q.1 ∉ X.F) \ X.Int'
    ∃ U : Finset (Cube D), U.card ≤ Cb ∧ Disjoint U X.F ∧ (∀ v ∈ X.Int', v.1 ∈ U) ∧
      (∃ w₀ : Cube D × Cube R → Cube D × Cube R → ℝ,
        (∀ a b, 0 ≤ w₀ a b) ∧ (∀ a b, w₀ a b = w₀ b a) ∧ (∀ a b, w₀ a b ≤ X.K / h) ∧
        (∀ a b, w₀ a b ≠ 0 → a ∈ Lv ∧ b ∈ Lv ∧ a.1 ∈ U ∧ b.1 ∈ U ∧ (boxHost D R).Adj a b ∧
          ¬ X.P.Adj a b) ∧
        (∀ a ∈ Lv, a.1 ∈ U → ∑ b, w₀ a b = 1) ∧
        (∀ b ∈ Lv, b.1 ∈ U → ∑ a, w₀ a b = 1)) ∧
      ∀ Y : Finset (Cube D × Cube R), (∀ q ∈ Y, q.1 ∉ U) → Y.card ≤ sc →
        min a b * Y.card ≤ gBdry (boxHost D R) (U ×ˢ univ) Y := by
  intro Lv
  obtain ⟨Ch0, hCh0c, hCh0I, hCh0F, hw⟩ := repair_box hBB X
  set N0 := univ.filter fun x : Cube D => x ∉ X.F
  have hNR : ∀ x, x ∈ N0 ↔ x ∉ X.F := fun x => by simp [N0]
  set U0 := Ch0.filter fun x => x ∉ X.F
  have hU0N : U0 ⊆ N0 := fun x hx => (hNR x).mpr (mem_filter.mp hx).2
  have hCb' : Ch0.card ≤ Cb := le_trans hCh0c (by convert hCb)
  have hU0C : U0.card ≤ Cb := (card_filter_le _ _).trans hCb'
  have hdeg : ∀ x ∈ N0, D - X.sF ≤ (univ.filter fun i : Fin D => flip i x ∈ N0).card := by
    intro x _
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin D))) (fun i => flip i x ∈ N0)
    have h2 : (univ.filter fun i : Fin D => ¬ flip i x ∈ N0) = flagD X.F x := by
      ext i; simp [flagD, hNR]
    rw [h2, card_univ, Fintype.card_fin] at h1
    have := X.hsF x
    omega
  obtain ⟨U, hU0U, hUN, hUC, hclose⟩ := erasure_closure N0 a (D - X.sF) sc Cb hdeg haδ U0 hU0N hU0C
    (fun u h1 h2 h3 => hnum u U0.card hU0C h1 h2 h3)
  -- `Ch0 ⊆ U`: the seeds are nonreserve
  have hCh0U : Ch0 ⊆ U := by
    intro x hx
    exact hU0U (mem_filter.mpr ⟨hx, hCh0F x hx⟩)
  refine ⟨U, hUC, ?_, fun v hv => hCh0U (hCh0I v hv), hw U hCh0U, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxU hxF; exact (hNR x).mp (hUN hxU) hxF
  · intro Y hYU hYc
    exact box_cert hNR hUN hclose hresx Y hYU hYc

end X1362
