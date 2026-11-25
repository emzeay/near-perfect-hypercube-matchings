import X1362.CellSplice

/-!
# A generic simultaneous choice from Haxell's theorem

Each request `r` has a candidate set `cand r`, and some pairs of candidates
of different requests conflict. If every candidate conflicts with at most
`Δ` candidates of other requests, and every request has at least `2Δ`
candidates, then one candidate per request can be chosen with no
conflicts. This is how Haxell's theorem is used in
`packet-transport.md` l. 215–221 and `directed-finish.md` l. 120–150.
-/

namespace X1362

open SimpleGraph Finset

/-- **Simultaneous choice.** -/
theorem haxell_choice (hHax : HaxellIT) {Rq Ω : Type} [Fintype Rq] [DecidableEq Rq] [Fintype Ω]
    [DecidableEq Ω] (cand : Rq → Finset Ω) (conf : Rq × Ω → Rq × Ω → Prop) [DecidableRel conf]
    (hsymm : ∀ v w, conf v w → conf w v) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hdeg : ∀ r, ∀ ω ∈ cand r, ((univ : Finset (Rq × Ω)).filter fun v =>
      v.1 ≠ r ∧ v.2 ∈ cand v.1 ∧ conf (r, ω) v).card ≤ Δ)
    (hbig : ∀ r, 2 * Δ ≤ (cand r).card) :
    ∃ f : Rq → Ω, (∀ r, f r ∈ cand r) ∧ ∀ r r', r ≠ r' → ¬ conf (r, f r) (r', f r') := by
  classical
  let V := {v : Rq × Ω // v.2 ∈ cand v.1}
  let G : SimpleGraph V :=
    { Adj := fun v w => v.1.1 ≠ w.1.1 ∧ conf v.1 w.1
      symm := ⟨fun v w h => ⟨h.1.symm, hsymm _ _ h.2⟩⟩
      loopless := ⟨fun v h => h.1 rfl⟩ }
  let e := Fintype.equivFin Rq
  let part : V → Fin (Fintype.card Rq) := fun v => e v.1.1
  have hdegG : ∀ v, G.degree v ≤ Δ := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    refine le_trans ?_ (hdeg v.1.1 v.1.2 v.2)
    apply card_le_card_of_injOn Subtype.val
    · intro w hw
      have hw' := (G.mem_neighborFinset _ _).mp (mem_coe.mp hw)
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hw'.1.symm, w.2, hw'.2⟩)
    · intro a _ b _ h; exact Subtype.ext h
  have hclass : ∀ i, 2 * Δ ≤ (univ.filter fun v : V => part v = i).card := by
    intro i
    refine (hbig (e.symm i)).trans ?_
    rw [← card_attach]
    apply card_le_card_of_injOn (fun ω => (⟨(e.symm i, ω.1), ω.2⟩ : V))
    · intro ω _
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, by simp [part]⟩)
    · intro a _ b _ h
      have := congrArg (fun v : V => v.1.2) h
      exact Subtype.ext this
  obtain ⟨t, ht, hind⟩ := hHax V G _ part Δ hΔ hdegG hclass
  have htr : ∀ r, (t (e r)).1.1 = r := fun r => e.injective (ht (e r))
  refine ⟨fun r => (t (e r)).1.2, fun r => by
    have := (t (e r)).2; rw [htr r] at this; exact this, fun r r' hrr h => ?_⟩
  apply hind (e r) (e r')
  refine ⟨by rw [htr, htr]; exact hrr, ?_⟩
  have h1 : (t (e r)).1 = (r, (t (e r)).1.2) := Prod.ext (htr r) rfl
  have h2 : (t (e r')).1 = (r', (t (e r')).1.2) := Prod.ext (htr r') rfl
  rw [h1, h2]; exact h

end X1362
