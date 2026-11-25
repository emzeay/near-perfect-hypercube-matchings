import X1362.ClockHax1

/-!
# Opening closed components: many options per component
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {Rr : Type} [Fintype Rr] [DecidableEq Rr] {L : ℕ}
  [NeZero L] {W : Finset V} {P S : SimpleGraph V} {ω : V → Fin L × Bool} {rowR : V → Rr}
  {nb : V → Finset V} {g dm dn Rsz : ℕ}

open Classical in
/-- **Each closed component has at least `L g (g-3)` options.** -/
theorem card_class_opts (h : OpenHyp W P S ω rowR nb g dm dn Rsz) {v : V} (hv : v ∈ W)
    (hcl : ClosedV P S v) :
    L * (g * (g - 3)) ≤ ((opts P S ω rowR nb).filter fun t => (P ⊔ S).Reachable v t.1).card := by
  set Ex := univ.filter fun a => (P ⊔ S).Reachable v a ∧ exitF P ω a = true
  have hEx : L ≤ Ex.card := card_exits_ge h.pairing h.sW ω h.elig hv hcl
  choose! sm hsm using fun a (ha : (P ⊔ S).Reachable v a) => hcl a ha
  set good : V → V → Finset V := fun a r1 =>
    (nb (sm a)).filter fun r2 => rowR r1 ≠ rowR r2 ∧ ¬ (P ⊔ S).Reachable r1 r2
  have hgood : ∀ a ∈ Ex, ∀ r1 ∈ nb a, g - 3 ≤ (good a r1).card := by
    intro a ha r1 hr1
    have haR := (mem_filter.mp ha).2.1
    have hr1W := (h.nbW a r1 hr1).1
    have hg : g ≤ (nb (sm a)).card := h.nbg (sm a) ⟨a, (hsm a haR).symm⟩
    set bad1 := (nb (sm a)).filter fun r2 => rowR r1 = rowR r2
    set bad2 := univ.filter fun u => (P ⊔ S).Reachable r1 u ∧ ¬ ∃ y, S.Adj u y
    have hb1 : bad1.card ≤ 1 := by
      rw [card_le_one]; intro x hx y hy
      exact h.nbrow _ _ _ (mem_filter.mp hx).1 (mem_filter.mp hy).1
        ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    have hb2 : bad2.card ≤ 2 := card_unmatched_comp_le h.pairing h.smatch h.sW h.disj hr1W
    have hsub : nb (sm a) ⊆ good a r1 ∪ (bad1 ∪ bad2) := by
      intro r2 hr2
      by_cases hrow : rowR r1 = rowR r2
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hr2, hrow⟩))
      · by_cases hre : (P ⊔ S).Reachable r1 r2
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hre,
            (h.nbW _ _ hr2).2⟩))
        · exact mem_union_left _ (mem_filter.mpr ⟨hr2, hrow, hre⟩)
    have := card_le_card hsub
    have := card_union_le (good a r1) (bad1 ∪ bad2)
    have := card_union_le bad1 bad2
    omega
  set Tz := Ex.sigma fun a => (nb a).sigma fun r1 => good a r1
  have hTz : L * (g * (g - 3)) ≤ Tz.card := by
    rw [card_sigma]
    calc L * (g * (g - 3)) ≤ Ex.card * (g * (g - 3)) := Nat.mul_le_mul_right _ hEx
      _ = ∑ _a ∈ Ex, g * (g - 3) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ Ex, ((nb a).sigma fun r1 => good a r1).card := by
          apply sum_le_sum; intro a ha
          rw [card_sigma]
          have haR := (mem_filter.mp ha).2.1
          calc g * (g - 3) ≤ (nb a).card * (g - 3) :=
                Nat.mul_le_mul_right _ (h.nbg a ⟨sm a, hsm a haR⟩)
            _ = ∑ _r1 ∈ nb a, (g - 3) := by rw [sum_const, smul_eq_mul]
            _ ≤ ∑ r1 ∈ nb a, (good a r1).card := sum_le_sum fun r1 hr1 => hgood a ha r1 hr1
  refine hTz.trans (card_le_card_of_injOn (fun x => (x.1, sm x.1, x.2.1, x.2.2)) ?_ ?_)
  · intro x hx
    rw [mem_coe] at hx ⊢
    obtain ⟨ha, hx2⟩ := mem_sigma.mp hx
    obtain ⟨hr1, hr2⟩ := mem_sigma.mp hx2
    obtain ⟨haR, hex⟩ := (mem_filter.mp ha).2
    obtain ⟨hr2n, hrow, hre⟩ := mem_filter.mp hr2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, hex, hsm _ haR, hr1, hr2n, hrow, hre⟩, haR⟩
    exact fun w hw => hcl w (haR.trans hw)
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3, h4⟩ := hxy
    rcases x with ⟨a, r1, r2⟩
    rcases y with ⟨a', r1', r2'⟩
    simp only at h1 h3 h4
    subst h1 h3 h4; rfl

end X1362
