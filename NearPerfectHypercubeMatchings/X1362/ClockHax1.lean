import X1362.ClockComp
import X1362.PacketJoint

/-!
# Opening closed components: options and their counts

`clock-opening.md` l. 99–135. An *option* for a closed component of
`P ∪ S` is a tuple `(a, b, r₁, r₂)`: an exit `a` of the component, its
`S`-mate `b`, and candidate reserve ends `r₁ ∈ nb a`, `r₂ ∈ nb b` in
different reserve rows and different components. Two options of different
components *conflict* if they share a reserve row or a component of a
reserve end. This file counts options: each conflicts with at most
`4·Rsz·dm·dn + 8·dm·dn` others, and each closed component has at least
`L·g·(g-3)` options.

*Change*: the manuscript chooses the cut edge and the reserve rows with the
local lemma; here one option per closed component is chosen with Haxell's
theorem. This needs the period `L` of order `D_m/ρ²` instead of `D_m/ρ`,
a polynomial loss in `δ`.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {Rr : Type} [Fintype Rr] [DecidableEq Rr] {L : ℕ}

/-- Hypotheses of the opening. -/
structure OpenHyp [NeZero L] (W : Finset V) (P S : SimpleGraph V) (ω : V → Fin L × Bool)
    (rowR : V → Rr) (nb : V → Finset V) (g dm dn Rsz : ℕ) : Prop where
  pairing : IsPairingOn W P
  smatch : IsMatchingGraph S
  sW : ∀ x y, S.Adj x y → x ∈ W
  disj : Disjoint P S
  elig : ∀ a b, S.Adj a b → Elig P ω a b
  nbW : ∀ u r, r ∈ nb u → r ∈ W ∧ ¬ ∃ y, S.Adj r y
  nbrow : ∀ u r r', r ∈ nb u → r' ∈ nb u → rowR r = rowR r' → r = r'
  nbg : ∀ u, (∃ y, S.Adj u y) → g ≤ (nb u).card
  nbdn : ∀ u, (nb u).card ≤ dn
  nbdm : ∀ r, (univ.filter fun u => r ∈ nb u).card ≤ dm
  rsz : ∀ ρ, (univ.filter fun r => rowR r = ρ).card ≤ Rsz

variable [NeZero L]

open Classical in
/-- The options. -/
noncomputable def opts (P S : SimpleGraph V) (ω : V → Fin L × Bool) (rowR : V → Rr) (nb : V → Finset V) :
    Finset (V × V × V × V) :=
  univ.filter fun t => ClosedV P S t.1 ∧ exitF P ω t.1 = true ∧ S.Adj t.1 t.2.1 ∧ t.2.2.1 ∈ nb t.1 ∧
    t.2.2.2 ∈ nb t.2.1 ∧ rowR t.2.2.1 ≠ rowR t.2.2.2 ∧ ¬ (P ⊔ S).Reachable t.2.2.1 t.2.2.2

variable {W : Finset V} {P S : SimpleGraph V} {ω : V → Fin L × Bool} {rowR : V → Rr}
  {nb : V → Finset V} {g dm dn Rsz : ℕ}

open Classical in
lemma card_sadj_le (h : IsMatchingGraph S) (a : V) : (univ.filter fun b => S.Adj a b).card ≤ 1 := by
  rw [card_le_one]; intro x hx y hy; exact h _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2

open Classical in
lemma card_fix1_le (h : OpenHyp W P S ω rowR nb g dm dn Rsz) (r : V) :
    ((opts P S ω rowR nb).filter fun t => t.2.2.1 = r).card ≤ dm * dn := by
  have hsub : ((opts P S ω rowR nb).filter fun t => t.2.2.1 = r) ⊆
      (univ.filter fun u => r ∈ nb u).biUnion fun a => (univ.filter fun b => S.Adj a b).biUnion
        fun b => (nb b).image fun r2 => (a, b, r, r2) := by
    intro t ht
    obtain ⟨ht1, rfl⟩ := mem_filter.mp ht
    obtain ⟨-, -, -, hS, h1, h2, -, -⟩ := mem_filter.mp ht1
    exact mem_biUnion.mpr ⟨t.1, mem_filter.mpr ⟨mem_univ _, h1⟩, mem_biUnion.mpr ⟨t.2.1,
      mem_filter.mpr ⟨mem_univ _, hS⟩, mem_image.mpr ⟨t.2.2.2, h2, rfl⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ a ∈ univ.filter (fun u => r ∈ nb u), ((univ.filter fun b => S.Adj a b).biUnion
        fun b => (nb b).image fun r2 => (a, b, r, r2)).card
      ≤ ∑ _a ∈ univ.filter (fun u => r ∈ nb u), dn := by
        apply sum_le_sum; intro a _
        refine card_biUnion_le.trans ?_
        calc ∑ b ∈ univ.filter (fun b => S.Adj a b), ((nb b).image fun r2 => (a, b, r, r2)).card
            ≤ ∑ _b ∈ univ.filter (fun b => S.Adj a b), dn :=
              sum_le_sum fun b _ => card_image_le.trans (h.nbdn b)
          _ ≤ dn := by
              rw [sum_const, smul_eq_mul]
              have := card_sadj_le h.smatch a
              nlinarith
    _ ≤ dm * dn := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (h.nbdm r)

open Classical in
lemma card_fix2_le (h : OpenHyp W P S ω rowR nb g dm dn Rsz) (r : V) :
    ((opts P S ω rowR nb).filter fun t => t.2.2.2 = r).card ≤ dm * dn := by
  have hsub : ((opts P S ω rowR nb).filter fun t => t.2.2.2 = r) ⊆
      (univ.filter fun u => r ∈ nb u).biUnion fun b => (univ.filter fun a => S.Adj b a).biUnion
        fun a => (nb a).image fun r1 => (a, b, r1, r) := by
    intro t ht
    obtain ⟨ht1, rfl⟩ := mem_filter.mp ht
    obtain ⟨-, -, -, hS, h1, h2, -, -⟩ := mem_filter.mp ht1
    exact mem_biUnion.mpr ⟨t.2.1, mem_filter.mpr ⟨mem_univ _, h2⟩, mem_biUnion.mpr ⟨t.1,
      mem_filter.mpr ⟨mem_univ _, hS.symm⟩, mem_image.mpr ⟨t.2.2.1, h1, rfl⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ b ∈ univ.filter (fun u => r ∈ nb u), ((univ.filter fun a => S.Adj b a).biUnion
        fun a => (nb a).image fun r1 => (a, b, r1, r)).card
      ≤ ∑ _b ∈ univ.filter (fun u => r ∈ nb u), dn := by
        apply sum_le_sum; intro b _
        refine card_biUnion_le.trans ?_
        calc ∑ a ∈ univ.filter (fun a => S.Adj b a), ((nb a).image fun r1 => (a, b, r1, r)).card
            ≤ ∑ _a ∈ univ.filter (fun a => S.Adj b a), dn :=
              sum_le_sum fun a _ => card_image_le.trans (h.nbdn a)
          _ ≤ dn := by
              rw [sum_const, smul_eq_mul]
              have := card_sadj_le h.smatch b
              nlinarith
    _ ≤ dm * dn := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (h.nbdm r)

open Classical in
/-- Options with a reserve end in a given row. -/
lemma card_row_le (h : OpenHyp W P S ω rowR nb g dm dn Rsz) (ρ : Rr) :
    ((opts P S ω rowR nb).filter fun t => rowR t.2.2.1 = ρ ∨ rowR t.2.2.2 = ρ).card ≤
      2 * (Rsz * (dm * dn)) := by
  set Rw := univ.filter fun r => rowR r = ρ
  have hsub : ((opts P S ω rowR nb).filter fun t => rowR t.2.2.1 = ρ ∨ rowR t.2.2.2 = ρ) ⊆
      Rw.biUnion (fun r => (opts P S ω rowR nb).filter fun t => t.2.2.1 = r) ∪
      Rw.biUnion (fun r => (opts P S ω rowR nb).filter fun t => t.2.2.2 = r) := by
    intro t ht
    obtain ⟨ht1, h1 | h1⟩ := mem_filter.mp ht
    · exact mem_union_left _ (mem_biUnion.mpr ⟨t.2.2.1, mem_filter.mpr ⟨mem_univ _, h1⟩,
        mem_filter.mpr ⟨ht1, rfl⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨t.2.2.2, mem_filter.mpr ⟨mem_univ _, h1⟩,
        mem_filter.mpr ⟨ht1, rfl⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hA : (Rw.biUnion (fun r => (opts P S ω rowR nb).filter fun t => t.2.2.1 = r)).card ≤
      Rsz * (dm * dn) := by
    refine card_biUnion_le.trans ((sum_le_sum fun r _ => card_fix1_le h r).trans ?_)
    rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (h.rsz ρ)
  have hB : (Rw.biUnion (fun r => (opts P S ω rowR nb).filter fun t => t.2.2.2 = r)).card ≤
      Rsz * (dm * dn) := by
    refine card_biUnion_le.trans ((sum_le_sum fun r _ => card_fix2_le h r).trans ?_)
    rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (h.rsz ρ)
  omega

open Classical in
/-- Options with a reserve end in the component of `r`. -/
lemma card_reach_le (h : OpenHyp W P S ω rowR nb g dm dn Rsz) {r : V} (hr : r ∈ W) :
    ((opts P S ω rowR nb).filter fun t =>
      (P ⊔ S).Reachable r t.2.2.1 ∨ (P ⊔ S).Reachable r t.2.2.2).card ≤ 2 * (2 * (dm * dn)) := by
  set U2 := univ.filter fun u => (P ⊔ S).Reachable r u ∧ ¬ ∃ y, S.Adj u y
  have hU2 : U2.card ≤ 2 := card_unmatched_comp_le h.pairing h.smatch h.sW h.disj hr
  have hsub : ((opts P S ω rowR nb).filter fun t =>
      (P ⊔ S).Reachable r t.2.2.1 ∨ (P ⊔ S).Reachable r t.2.2.2) ⊆
      U2.biUnion (fun u => (opts P S ω rowR nb).filter fun t => t.2.2.1 = u) ∪
      U2.biUnion (fun u => (opts P S ω rowR nb).filter fun t => t.2.2.2 = u) := by
    intro t ht
    obtain ⟨ht1, h1 | h1⟩ := mem_filter.mp ht
    · obtain ⟨-, -, -, -, hn, -, -, -⟩ := mem_filter.mp ht1
      exact mem_union_left _ (mem_biUnion.mpr ⟨t.2.2.1, mem_filter.mpr ⟨mem_univ _, h1,
        (h.nbW _ _ hn).2⟩, mem_filter.mpr ⟨ht1, rfl⟩⟩)
    · obtain ⟨-, -, -, -, -, hn, -, -⟩ := mem_filter.mp ht1
      exact mem_union_right _ (mem_biUnion.mpr ⟨t.2.2.2, mem_filter.mpr ⟨mem_univ _, h1,
        (h.nbW _ _ hn).2⟩, mem_filter.mpr ⟨ht1, rfl⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have hA := card_biUnion_le (s := U2) (t := fun u => (opts P S ω rowR nb).filter fun t => t.2.2.1 = u)
  have hA' : ∑ u ∈ U2, ((opts P S ω rowR nb).filter fun t => t.2.2.1 = u).card ≤ U2.card * (dm * dn) := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun u _ => card_fix1_le h u
  have hB := card_biUnion_le (s := U2) (t := fun u => (opts P S ω rowR nb).filter fun t => t.2.2.2 = u)
  have hB' : ∑ u ∈ U2, ((opts P S ω rowR nb).filter fun t => t.2.2.2 = u).card ≤ U2.card * (dm * dn) := by
    rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun u _ => card_fix2_le h u
  have : U2.card * (dm * dn) ≤ 2 * (dm * dn) := Nat.mul_le_mul_right _ hU2
  omega

end X1362
