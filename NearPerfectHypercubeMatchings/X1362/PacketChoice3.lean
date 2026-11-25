import X1362.PacketChoice2

/-!
# Simultaneous physical choices

`packet-transport.md` l. 178–220.

Assume `m ≥ 128`, at most `L` requests incident to any row, and at most `F`
forbidden labels per request. Assume
`(288F + 4608)(4/5)^m ≤ 1/4` and `41472 L (4/5)^m ≤ 1`, and that each
request's prescribed-rung probability is below `1/128`. Then all packets can
be placed with pairwise distinct endpoints and no two endpoints paired by
`P`.

The proof applies Haxell's theorem (`HaxellIT`, published) to the graph of
admissible placements.
-/

namespace X1362

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

open Classical in
/-- **Simultaneous physical choices** (l. 178–220). -/
theorem simultaneous_choice (hHax : HaxellIT) (hm : 128 ≤ m) {Rq : Type} [Fintype Rq]
    [DecidableEq Rq] (req : Rq → PacketReq ι m) (P : SimpleGraph (ι × Cube m))
    (hP : IsMatchingGraph P) {L F : ℕ}
    (hL : ∀ x, (univ.filter fun r => (req r).src = x ∨ (req r).dst = x).card ≤ L)
    (hF : ∀ r, (req r).forb.card ≤ F)
    (hhit : ∀ r, 128 * ∑ J ∈ positions (req r).neg,
      ((univ : Finset (Fin m → Fin 5)).filter fun f =>
        labelOf (req r).z J f ∈ (req r).presc P).card ≤ 5 ^ m)
    (h1 : 128 * (9 * F + 144) * 4 ^ m ≤ 5 ^ m) (h2 : 41472 * L * 4 ^ m ≤ 5 ^ m) :
    ∃ f : Rq → (Fin m → Fin 5), (∀ r, (req r).Adm P (f r)) ∧
      ∀ r r', r ≠ r' → ∀ p ∈ (req r).ends (f r), ∀ p' ∈ (req r').ends (f r'),
        p ≠ p' ∧ ¬ P.Adj p p' := by
  -- the placements
  let V := {v : Rq × (Fin m → Fin 5) // (req v.1).Adm P v.2}
  let G : SimpleGraph V :=
    { Adj := fun v w => v.1.1 ≠ w.1.1 ∧ ∃ p ∈ (req v.1.1).ends v.1.2,
        ∃ p' ∈ (req w.1.1).ends w.1.2, p = p' ∨ P.Adj p p'
      symm := ⟨fun v w ⟨hne, p, hp, p', hp', h⟩ => ⟨hne.symm, p', hp', p, hp,
        h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩⟩
      loopless := ⟨fun v h => h.1 rfl⟩ }
  let e := Fintype.equivFin Rq
  let part : V → Fin (Fintype.card Rq) := fun v => e v.1.1
  set Δ := 324 * L * 4 ^ m
  -- degrees
  have hdeg : ∀ v, G.degree v ≤ Δ := by
    intro v
    rw [← G.card_neighborFinset_eq_degree]
    -- the labels a neighbour must select
    set T : Finset (ι × Cube m) := (req v.1.1).ends v.1.2 ∪
      ((req v.1.1).ends v.1.2).biUnion fun p => univ.filter fun p' => P.Adj p p'
    have hT : T.card ≤ 36 := by
      have h18 := (req v.1.1).card_ends_le v.1.2
      have hb : (((req v.1.1).ends v.1.2).biUnion fun p => univ.filter fun p' => P.Adj p p').card
          ≤ 18 := by
        refine card_biUnion_le.trans ?_
        calc ∑ p ∈ (req v.1.1).ends v.1.2, (univ.filter fun p' => P.Adj p p').card
            ≤ ∑ _p ∈ (req v.1.1).ends v.1.2, 1 := by
              apply sum_le_sum; intro p _
              rw [card_le_one]
              intro a ha b hb
              exact hP _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
          _ ≤ 18 := by rw [sum_const, smul_eq_mul, mul_one]; exact h18
      exact (card_union_le _ _).trans (by omega)
    -- the placements selecting a given label
    let S : ι × Cube m → Finset V := fun q =>
      univ.filter fun w => (q.1 = (req w.1.1).src ∨ q.1 = (req w.1.1).dst) ∧
        ∃ J ∈ positions (req w.1.1).neg, labelOf (req w.1.1).z J w.1.2 = q.2
    have hS : ∀ q, (S q).card ≤ L * (9 * 4 ^ m) := by
      intro q
      let R := univ.filter fun r => (req r).src = q.1 ∨ (req r).dst = q.1
      let tgt : Finset (Rq × (Fin m → Fin 5)) := R.biUnion fun r => ({r} : Finset Rq) ×ˢ
        ((positions (req r).neg).biUnion fun J =>
          univ.filter fun f => labelOf (req r).z J f = q.2)
      calc (S q).card ≤ tgt.card := by
            apply card_le_card_of_injOn Subtype.val
            · intro w hw
              obtain ⟨hrow, J, hJ, hl⟩ := (mem_filter.mp (mem_coe.mp hw)).2
              refine mem_coe.mpr (mem_biUnion.mpr ⟨w.1.1, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩)
              · rcases hrow with h | h
                · exact Or.inl h.symm
                · exact Or.inr h.symm
              · exact mem_product.mpr ⟨mem_singleton_self _, mem_biUnion.mpr ⟨J, hJ,
                  mem_filter.mpr ⟨mem_univ _, hl⟩⟩⟩
            · intro a _ b _ h; exact Subtype.ext h
        _ ≤ ∑ r ∈ R, (({r} : Finset Rq) ×ˢ ((positions (req r).neg).biUnion fun J =>
            univ.filter fun f => labelOf (req r).z J f = q.2)).card := card_biUnion_le
        _ ≤ ∑ _r ∈ R, 9 * 4 ^ m := by
            apply sum_le_sum; intro r _
            rw [card_product, card_singleton, one_mul]
            refine card_biUnion_le.trans ?_
            calc ∑ J ∈ positions (req r).neg,
                  (univ.filter fun f => labelOf (req r).z J f = q.2).card
                ≤ ∑ _J ∈ positions (req r).neg, 4 ^ m := by
                  apply sum_le_sum; intro J hJ
                  obtain ⟨-, -, h1, h4⟩ := positions_ok _ J hJ
                  exact card_label_le _ _ h1 h4
              _ ≤ 9 * 4 ^ m := by
                  rw [sum_const, smul_eq_mul]
                  exact Nat.mul_le_mul_right _ (card_positions_le _)
        _ ≤ L * (9 * 4 ^ m) := by
            rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hL q.1)
    have hsub : G.neighborFinset v ⊆ T.biUnion S := by
      intro w hw
      obtain ⟨-, p, hp, p', hp', h⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      -- `p'` is an endpoint of `w`
      unfold PacketReq.ends PacketReq.labs at hp'
      have hp'' : (p'.1 = (req w.1.1).src ∨ p'.1 = (req w.1.1).dst) ∧
          ∃ J ∈ positions (req w.1.1).neg, labelOf (req w.1.1).z J w.1.2 = p'.2 := by
        rcases mem_union.mp hp' with h' | h' <;> obtain ⟨l, hl, rfl⟩ := mem_image.mp h' <;>
          obtain ⟨J, hJ, rfl⟩ := mem_image.mp hl
        · exact ⟨Or.inl rfl, J, hJ, rfl⟩
        · exact ⟨Or.inr rfl, J, hJ, rfl⟩
      refine mem_biUnion.mpr ⟨p', ?_, mem_filter.mpr ⟨mem_univ _, hp''⟩⟩
      rcases h with rfl | h
      · exact mem_union_left _ hp
      · exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    calc (G.neighborFinset v).card ≤ (T.biUnion S).card := card_le_card hsub
      _ ≤ ∑ q ∈ T, (S q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ T, L * (9 * 4 ^ m) := sum_le_sum fun q _ => hS q
      _ ≤ 36 * (L * (9 * 4 ^ m)) := by
          rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hT
      _ = Δ := by simp only [Δ]; ring
  -- class sizes
  have hpart : ∀ i, 2 * Δ ≤ (univ.filter fun v => part v = i).card := by
    intro i
    set r := e.symm i
    have hadm := card_adm_ge (req r) P hP hm (hF r) (hhit r) h1
    have : ((univ : Finset (Fin m → Fin 5)).filter fun f => (req r).Adm P f).card ≤
        (univ.filter fun v => part v = i).card := by
      apply card_le_card_of_surjOn (fun v : V => v.1.2)
      intro f hf
      have hf' := (mem_filter.mp (mem_coe.mp hf)).2
      refine ⟨⟨(r, f), hf'⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), rfl⟩
      simp [part, r]
    have : 64 * (2 * Δ) ≤ 5 ^ m := by simp only [Δ]; nlinarith [h2]
    omega
  have hpart2 : ∀ i, 2 ≤ (univ.filter fun v => part v = i).card := by
    intro i
    set r := e.symm i
    have hadm := card_adm_ge (req r) P hP hm (hF r) (hhit r) h1
    have : ((univ : Finset (Fin m → Fin 5)).filter fun f => (req r).Adm P f).card ≤
        (univ.filter fun v => part v = i).card := by
      apply card_le_card_of_surjOn (fun v : V => v.1.2)
      intro f hf
      have hf' := (mem_filter.mp (mem_coe.mp hf)).2
      refine ⟨⟨(r, f), hf'⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩), rfl⟩
      simp [part, r]
    have h5 : 5 ^ 3 ≤ 5 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  -- Haxell
  obtain ⟨t, htp, hind⟩ := @hHax V _ _ G (fun v w => Classical.propDecidable _)
    (Fintype.card Rq) part (max Δ 1) (le_max_right _ _) (fun v => (hdeg v).trans (le_max_left _ _))
    (fun i => by
      have h1 := hpart i
      have h2 := hpart2 i
      rcases le_total Δ 1 with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; exact h1)
  have hr : ∀ r, (t (e r)).1.1 = r := fun r => e.injective (htp (e r))
  refine ⟨fun r => (t (e r)).1.2, fun r => ?_, ?_⟩
  · have := (t (e r)).2
    rw [hr r] at this; exact this
  · intro r r' hrr p hp p' hp'
    have h := hind (e r) (e r')
    have hne : (t (e r)).1.1 ≠ (t (e r')).1.1 := by rw [hr, hr]; exact hrr
    have hp1 : p ∈ (req (t (e r)).1.1).ends (t (e r)).1.2 := by rw [hr r]; exact hp
    have hp2 : p' ∈ (req (t (e r')).1.1).ends (t (e r')).1.2 := by rw [hr r']; exact hp'
    constructor
    · intro heq; exact h ⟨hne, p, hp1, p', hp2, Or.inl heq⟩
    · intro hadj; exact h ⟨hne, p, hp1, p', hp2, Or.inr hadj⟩

end X1362
