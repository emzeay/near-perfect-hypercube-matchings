import X1362.FinishCand

/-!
# Directed finish: simultaneous choice with separated clusters

`directed-finish.md` l. 120–150. Requests `r` choose a tag `w` from
`cand r`. The resulting endpoints `ends r w` lie in the rows `rowsOf r`.
Two choices conflict if they have endpoints in the same row at Hamming
distance at most `ρ`, or endpoints paired by `P`. Suppose every row meets at
most `Λ` requests. Suppose also that, for a request, a row and a label, at
most `2V` tags put an endpoint of the request within `ρ` of that label in
that row. Then each choice conflicts with at most `8ΛV` others, and
Haxell's theorem gives a conflict-free choice once every request has
`16ΛV` candidates.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- Conflicting choices. -/
def conflict (P : SimpleGraph (Cube d × Cube m)) (ρ : ℕ) {Rq : Type*}
    (ends : Rq → Cube m → Finset (Cube d × Cube m)) (v v' : Rq × Cube m) : Prop :=
  ∃ p ∈ ends v.1 v.2, ∃ p' ∈ ends v'.1 v'.2, (p.1 = p'.1 ∧ hammingDist p.2 p'.2 ≤ ρ) ∨ P.Adj p p'

open Classical in
/-- **Separated simultaneous choice.** -/
theorem select_requests (hHax : HaxellIT) {Rq : Type} [Fintype Rq] [DecidableEq Rq]
    (P : SimpleGraph (Cube d × Cube m)) (hP : IsMatchingGraph P) (ρ : ℕ)
    (ends : Rq → Cube m → Finset (Cube d × Cube m)) (rowsOf : Rq → Finset (Cube d))
    (cand : Rq → Finset (Cube m)) (Λ V : ℕ)
    (hends2 : ∀ r w, (ends r w).card ≤ 2)
    (hrows : ∀ r w, ∀ p ∈ ends r w, p.1 ∈ rowsOf r)
    (hΛ : ∀ x, (univ.filter fun r => x ∈ rowsOf r).card ≤ Λ)
    (hV : ∀ r (q : Cube d × Cube m), (univ.filter fun w' =>
      ∃ p' ∈ ends r w', p'.1 = q.1 ∧ hammingDist p'.2 q.2 ≤ ρ).card ≤ 2 * V)
    (hbig : ∀ r, 2 * (8 * Λ * V) ≤ (cand r).card) (hΛV : 1 ≤ Λ * V) :
    ∃ f : Rq → Cube m, (∀ r, f r ∈ cand r) ∧
      ∀ r r', r ≠ r' → ¬ conflict P ρ ends (r, f r) (r', f r') := by
  classical
  apply haxell_choice hHax cand (conflict P ρ ends) _ (8 * Λ * V) (by nlinarith) _ hbig
  · rintro v v' ⟨p, hp, p', hp', h⟩
    refine ⟨p', hp', p, hp, ?_⟩
    rcases h with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1.symm, by rw [hammingDist_comm]; exact h2⟩
    · exact Or.inr h.symm
  · intro r w _
    -- the requests near a label
    let Near : Cube d × Cube m → Finset (Rq × Cube m) := fun q =>
      (univ.filter fun r' => q.1 ∈ rowsOf r').biUnion fun r' =>
        ({r'} : Finset Rq) ×ˢ (univ.filter fun w' =>
          ∃ p' ∈ ends r' w', p'.1 = q.1 ∧ hammingDist p'.2 q.2 ≤ ρ)
    have hNear : ∀ q, (Near q).card ≤ Λ * (2 * V) := by
      intro q
      refine card_biUnion_le.trans ?_
      calc ∑ r' ∈ univ.filter (fun r' => q.1 ∈ rowsOf r'), (({r'} : Finset Rq) ×ˢ
            (univ.filter fun w' => ∃ p' ∈ ends r' w', p'.1 = q.1 ∧ hammingDist p'.2 q.2 ≤ ρ)).card
          ≤ ∑ _r' ∈ univ.filter (fun r' => q.1 ∈ rowsOf r'), 2 * V := by
            apply sum_le_sum; intro r' _
            rw [card_product, card_singleton, one_mul]; exact hV r' q
        _ ≤ Λ * (2 * V) := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hΛ q.1)
    set E := ends r w
    let Tot : Finset (Rq × Cube m) := E.biUnion fun p =>
      Near p ∪ (univ.filter fun p' => P.Adj p p').biUnion Near
    have hsub : (univ.filter fun v : Rq × Cube m => v.1 ≠ r ∧ v.2 ∈ cand v.1 ∧
        conflict P ρ ends (r, w) v) ⊆ Tot := by
      rintro ⟨r', w'⟩ hv
      obtain ⟨-, -, p, hp, p', hp', h⟩ := (mem_filter.mp hv).2
      refine mem_biUnion.mpr ⟨p, hp, ?_⟩
      rcases h with ⟨h1, h2⟩ | h
      · refine mem_union_left _ (mem_biUnion.mpr ⟨r', mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩)
        · rw [h1]; exact hrows r' w' p' hp'
        · refine mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, p', hp', h1.symm, ?_⟩⟩
          rw [hammingDist_comm]; exact h2
      · refine mem_union_right _ (mem_biUnion.mpr ⟨p', mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩)
        refine mem_biUnion.mpr ⟨r', mem_filter.mpr ⟨mem_univ _, hrows r' w' p' hp'⟩, ?_⟩
        exact mem_product.mpr ⟨mem_singleton_self _, mem_filter.mpr ⟨mem_univ _, p', hp', rfl, by simp⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
    calc ∑ p ∈ E, (Near p ∪ (univ.filter fun p' => P.Adj p p').biUnion Near).card
        ≤ ∑ _p ∈ E, (Λ * (2 * V) + Λ * (2 * V)) := by
          apply sum_le_sum; intro p _
          refine (card_union_le _ _).trans (Nat.add_le_add (hNear p) ?_)
          refine card_biUnion_le.trans ?_
          have hm1 : (univ.filter fun p' => P.Adj p p').card ≤ 1 := by
            apply card_le_one.mpr; intro a ha b hb
            exact hP _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
          calc ∑ p' ∈ univ.filter (fun p' => P.Adj p p'), (Near p').card
              ≤ ∑ _p' ∈ univ.filter (fun p' => P.Adj p p'), Λ * (2 * V) := sum_le_sum fun p' _ => hNear p'
            _ ≤ Λ * (2 * V) := by
                rw [sum_const, smul_eq_mul]
                calc _ ≤ 1 * (Λ * (2 * V)) := Nat.mul_le_mul_right _ hm1
                  _ = _ := one_mul _
      _ ≤ 8 * Λ * V := by
          rw [sum_const, smul_eq_mul]
          calc E.card * (Λ * (2 * V) + Λ * (2 * V)) ≤ 2 * (Λ * (2 * V) + Λ * (2 * V)) :=
                Nat.mul_le_mul_right _ (hends2 r w)
            _ = 8 * Λ * V := by ring

end X1362
