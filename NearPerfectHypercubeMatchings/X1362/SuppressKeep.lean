import X1362.ConnectColumns

/-!
# Pairs away from a suppression survive it

If `u` is not matched by `J` and neither is its `P`-mate, then `u` has the
same partner in the suppressed pairing as in `P`. Guards and their mates are
excluded from connection packs (`guarded-pure-deletions.md` l. 156–158), so
guards remain missing after each suppression.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem suppressed_adj_iff {host : SimpleGraph V} {W : Finset V} {P J : SimpleGraph V}
    (hS : SuppData host W P J) {u v : V} (hu : u ∈ unmatchedBy J W)
    (hmate : ∀ u', P.Adj u u' → ¬ ∃ z, J.Adj u' z) :
    (suppressed W P J).Adj u v ↔ P.Adj u v := by
  have huW := (mem_unmatchedBy.mp hu).1
  have huJ := (mem_unmatchedBy.mp hu).2
  obtain ⟨u', hu'⟩ := hS.pairing.exists huW
  have hPm := hS.pairing.isMatchingGraph
  have hu'J := hmate u' hu'
  constructor
  · rintro ⟨-, -, hne, ⟨p⟩⟩
    have key : ∀ a b (q : (P ⊔ J).Walk a b), (a = u ∨ a = u') → (b = u ∨ b = u') := by
      intro a b q
      induction q with
      | nil => exact id
      | cons h _ ih =>
        intro ha
        apply ih
        rcases h with h | h
        · rcases ha with rfl | rfl
          · exact Or.inr (hPm _ _ _ h hu')
          · exact Or.inl (hPm _ _ _ h hu'.symm)
        · rcases ha with rfl | rfl
          · exact absurd ⟨_, h⟩ huJ
          · exact absurd ⟨_, h⟩ hu'J
    rcases key u v p (Or.inl rfl) with rfl | rfl
    · exact absurd rfl hne
    · exact hu'
  · intro h
    have hvW := hS.pairing.mem_right h
    have hv : v ∈ unmatchedBy J W := mem_unmatchedBy.mpr ⟨hvW, hmate v h⟩
    exact ⟨hu, hv, h.ne, Adj.reachable (Or.inl h)⟩

end X1362
