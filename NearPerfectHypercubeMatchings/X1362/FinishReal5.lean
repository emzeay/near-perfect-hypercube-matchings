import X1362.FinishReal4

/-!
# Directed finish: the realized deletion sets are phase-balanced

Given a conflict-free choice of tags, the new deletion set of a surviving
row is `D₀ x = A x ∪ (labels of crossings and of the used repairs)`. It is
phase-balanced (`realize_moments`).
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ} {U : Finset (Cube d)} {c : ReqCntG (SurvRow U) m} {mk : Cube d → Option (Fin m)}
  {Rep : ℕ}

open Classical in
/-- The crossing labels of a row. -/
noncomputable def crossLab (f : FRq U c mk Rep → Cube m) (x : Cube d) : Finset (Cube m) :=
  (univ : Finset (CrIdx U c)).biUnion fun r => tagsAt f (Sum.inl r) x

/-- The moment of the faults and crossings of a row on an axis. -/
noncomputable def crossMu (A : Cube d → Finset (Cube m)) (f : FRq U c mk Rep → Cube m) (x : Cube d)
    (i : Fin m) : ℤ :=
  rowMoment x (A x ∪ crossLab f x) (some i)

open Classical in
/-- The repairs used. -/
noncomputable def usedRep (A : Cube d → Finset (Cube m)) (f : FRq U c mk Rep → Cube m) :
    Finset (RpIdx U m mk Rep) :=
  univ.filter fun q => q.1.2.2.1 = needPhase q.1.1.1 (crossMu A f q.1.1.1 q.1.2.1) ∧
    q.1.2.2.2.val < (crossMu A f q.1.1.1 q.1.2.1).natAbs / 2

open Classical in
/-- The used requests. -/
noncomputable def usedReq (A : Cube d → Finset (Cube m)) (f : FRq U c mk Rep → Cube m) :
    Finset (FRq U c mk Rep) :=
  (univ : Finset (CrIdx U c)).map Function.Embedding.inl ∪ (usedRep A f).map Function.Embedding.inr

open Classical in
/-- The new deletion sets. -/
noncomputable def newDel (A : Cube d → Finset (Cube m)) (f : FRq U c mk Rep → Cube m) (x : Cube d) :
    Finset (Cube m) :=
  A x ∪ (usedReq A f).biUnion fun r => tagsAt f r x

section
variable {P : SimpleGraph (Cube d × Cube m)} {A : Cube d → Finset (Cube m)} {ρ : ℕ}
  {f : FRq U c mk Rep → Cube m}

lemma lab_notMem_A (hcand : ∀ r, f r ∈ fcand P A r) (r : FRq U c mk Rep) (x : Cube d) :
    ∀ w ∈ tagsAt f r x, w ∉ A x := by
  classical
  intro w hw
  have hc := hcand r
  cases r with
  | inl r =>
    rw [tagsAt_inl] at hw
    split_ifs at hw with h
    · rw [mem_singleton] at hw; subst hw
      simp only [fcand, crossCand, mem_filter, mem_univ, true_and] at hc
      rcases h with h | h
      · rw [← h]; exact hc.2.2.2.1
      · rw [← h]; exact hc.2.2.2.2.1
    · simp at hw
  | inr q =>
    rw [tagsAt_inr] at hw
    split_ifs at hw with h
    · simp only [fcand, repCand, mem_filter, mem_univ, true_and] at hc
      rw [← h]
      rcases mem_insert.mp hw with rfl | hw
      · exact hc.2.2.1
      · rw [mem_singleton] at hw; subst hw; exact hc.2.2.2.1
    · simp at hw

lemma sum_lab {β : Type*} [AddCommMonoid β] (hf : ∀ r r', r ≠ r' → ¬ conflict P ρ fends (r, f r) (r', f r'))
    (S : Finset (FRq U c mk Rep)) (x : Cube d) (g : Cube m → β) :
    ∑ w ∈ S.biUnion (fun r => tagsAt f r x), g w = ∑ r ∈ S, ∑ w ∈ tagsAt f r x, g w :=
  sum_biUnion fun r _ r' _ h => tagsAt_disj hf x h

lemma sum_newDel {β : Type*} [AddCommMonoid β] (hcand : ∀ r, f r ∈ fcand P A r)
    (hf : ∀ r r', r ≠ r' → ¬ conflict P ρ fends (r, f r) (r', f r')) (x : Cube d) (g : Cube m → β) :
    ∑ w ∈ newDel A f x, g w = ∑ w ∈ A x, g w + ∑ r : CrIdx U c, ∑ w ∈ tagsAt f (Sum.inl r) x, g w +
      ∑ q ∈ usedRep A f, ∑ w ∈ tagsAt f (Sum.inr q) x, g w := by
  classical
  unfold newDel
  rw [sum_union]
  · rw [sum_lab hf, usedReq, sum_union, sum_map, sum_map, add_assoc]
    · rfl
    · rw [Finset.disjoint_left]; intro r h1 h2
      obtain ⟨a, -, rfl⟩ := mem_map.mp h1
      obtain ⟨b, -, h⟩ := mem_map.mp h2
      cases h
  · rw [Finset.disjoint_left]; intro w hA hL
    obtain ⟨r, -, hr⟩ := mem_biUnion.mp hL
    exact lab_notMem_A hcand r x w hr hA

lemma sum_crossLab {β : Type*} [AddCommMonoid β] (hcand : ∀ r, f r ∈ fcand P A r)
    (hf : ∀ r r', r ≠ r' → ¬ conflict P ρ fends (r, f r) (r', f r')) (x : Cube d) (g : Cube m → β) :
    ∑ w ∈ A x ∪ crossLab f x, g w = ∑ w ∈ A x, g w + ∑ r : CrIdx U c, ∑ w ∈ tagsAt f (Sum.inl r) x, g w := by
  classical
  unfold crossLab
  rw [sum_union, sum_biUnion]
  · intro r _ r' _ h
    exact tagsAt_disj hf x (fun e => h (Sum.inl_injective e))
  · rw [Finset.disjoint_left]; intro w hA hL
    obtain ⟨r, -, hr⟩ := mem_biUnion.mp hL
    exact lab_notMem_A hcand (Sum.inl r) x w hr hA

end

open Classical in
lemma card_crossLab_le (f : FRq U c mk Rep → Cube m) (x : SurvRow U) :
    (crossLab f x.1).card ≤ loadG c x := by
  classical
  refine card_biUnion_le.trans ?_
  refine le_trans ?_ (card_crossTouch_le (c := c) x)
  rw [card_eq_sum_ones, sum_filter]
  apply sum_le_sum; intro r _
  rw [tagsAt_inl]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2; rcases h1 with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  · simp
  · simp

open Classical in
/-- **The realized deletion sets are phase-balanced.** -/
theorem realize_moments {P : SimpleGraph (Cube d × Cube m)} {A : Cube d → Finset (Cube m)} {ρ : ℕ}
    (hkept : ∀ x y t, 0 < c x y t → (keptG U (blockG P mk)).Adj x y)
    {f : FRq U c mk Rep → Cube m} (hcand : ∀ r, f r ∈ fcand P A r)
    (hf : ∀ r r', r ≠ r' → ¬ conflict P ρ fends (r, f r) (r', f r'))
    (hpar : ∀ x : SurvRow U, rowMoment x.1 (A x.1) none + netMomG c x none = 0)
    (hmark : ∀ x : SurvRow U, ∀ j, mk x.1 = some j →
      rowMoment x.1 (A x.1) (some j) + netMomG c x (some j) = 0)
    (hRep : ∀ x : SurvRow U, (A x.1).card + loadG c x ≤ 2 * Rep) (x : SurvRow U) :
    PhaseBal (newDel A f x.1) := by
  classical
  -- the crossing part realizes the formal moments on parity and the marked axis
  have hCP : ∀ k, (k = none ∨ k = mk x.1) →
      ∑ r : CrIdx U c, ∑ w ∈ tagsAt f (Sum.inl r) x.1, moment x.1 w k = netMomG c x k := by
    intro k hk
    rw [sum_congr rfl fun r _ => cross_moment hkept hcand r x k hk]
    exact cross_formal x (fun t => unitMom t k)
  -- the repair part
  have hRP : ∀ k, ∑ q ∈ usedRep A f, ∑ w ∈ tagsAt f (Sum.inr q) x.1, moment x.1 w k =
      ∑ q ∈ usedRep A f, (if q.1.1 = x ∧ k = some q.1.2.1 then
        2 * (psgn x.1 * (if needPhase x.1 (crossMu A f x.1 q.1.2.1) then 1 else -1)) else 0) := by
    intro k
    apply sum_congr rfl; intro q hq
    have hq' := (mem_filter.mp hq).2
    have hc := hcand (Sum.inr q)
    simp only [fcand, repCand, mem_filter, mem_univ, true_and] at hc
    obtain ⟨hw0, hph, -, -, -⟩ := hc
    rw [tagsAt_inr]
    by_cases hx : q.1.1.1 = x.1
    · have hx' : q.1.1 = x := Subtype.ext hx
      rw [if_pos hx, sum_insert (by
        rw [mem_singleton]; exact fun h => flip_ne_self _ _ h.symm), sum_singleton,
        repair_moment x.1 hw0 k, psgn_of_phase hw0 hph, hq'.1, hx]
      by_cases hk : k = some q.1.2.1
      · rw [if_pos hk, if_pos (⟨hx', hk⟩ : q.1.1 = x ∧ k = some q.1.2.1)]
      · rw [if_neg hk, if_neg (fun h => hk h.2)]
    · have hx' : ¬ q.1.1 = x := fun h => hx (congrArg Subtype.val h)
      rw [if_neg hx, sum_empty, if_neg (fun h => hx' h.1)]
  rw [phaseBal_iff_moment x.1]
  intro k
  unfold rowMoment
  rw [sum_newDel hcand hf x.1 (fun w => moment x.1 w k), hRP k]
  cases k with
  | none =>
    rw [hCP none (Or.inl rfl)]
    have : ∑ q ∈ usedRep A f, (if q.1.1 = x ∧ (none : Option (Fin m)) = some q.1.2.1 then
        2 * (psgn x.1 * (if needPhase x.1 (crossMu A f x.1 q.1.2.1) then 1 else -1)) else (0 : ℤ)) = 0 :=
      sum_eq_zero fun q _ => by simp
    rw [this, add_zero]; exact hpar x
  | some j =>
    by_cases hmj : mk x.1 = some j
    · rw [hCP (some j) (Or.inr hmj.symm)]
      have : ∑ q ∈ usedRep A f, (if q.1.1 = x ∧ (some j : Option (Fin m)) = some q.1.2.1 then
          2 * (psgn x.1 * (if needPhase x.1 (crossMu A f x.1 q.1.2.1) then 1 else -1)) else (0 : ℤ)) = 0 := by
        apply sum_eq_zero; intro q _
        rw [if_neg]; rintro ⟨h1, h2⟩
        apply q.2; rw [h1, hmj, h2]
      rw [this, add_zero]; exact hmark x j hmj
    · -- an unmarked axis: the repairs cancel `μ`
      set μ := crossMu A f x.1 j with hμ
      have hμdef : ∑ w ∈ A x.1, moment x.1 w (some j) +
          ∑ r : CrIdx U c, ∑ w ∈ tagsAt f (Sum.inl r) x.1, moment x.1 w (some j) = μ := by
        rw [hμ]; unfold crossMu rowMoment; rw [sum_crossLab hcand hf]
      rw [hμdef]
      -- parity of the faults and crossings
      have hpar0 : rowMoment x.1 (A x.1 ∪ crossLab f x.1) none = 0 := by
        unfold rowMoment; rw [sum_crossLab hcand hf, hCP none (Or.inl rfl)]; exact hpar x
      have hμe : Even μ := by
        have h1 := (rowMoment_none_iff x.1 _).mp hpar0
        have h2 := card_filter_add_card_filter_not (s := A x.1 ∪ crossLab f x.1) (fun w => IsEven w)
        have hc : (A x.1 ∪ crossLab f x.1).card = (A x.1 ∪ crossLab f x.1 |>.filter fun w => IsEven w).card +
            (A x.1 ∪ crossLab f x.1 |>.filter fun w => IsEven w).card := by omega
        have hev : Even ((A x.1 ∪ crossLab f x.1).card : ℤ) :=
          ⟨((A x.1 ∪ crossLab f x.1 |>.filter fun w => IsEven w).card : ℤ), by rw [hc]; push_cast; ring⟩
        have h3 := even_rowMoment_add x.1 (A x.1 ∪ crossLab f x.1) (some j)
        have := (Int.even_add.mp h3).mpr hev
        exact this
      -- the number of used repairs at `(x, j)`
      have hle : μ.natAbs / 2 ≤ Rep := by
        have h1 := abs_rowMoment_le x.1 (A x.1 ∪ crossLab f x.1) (some j)
        have h2 := card_union_le (A x.1) (crossLab f x.1)
        have h3 := card_crossLab_le f x
        have h4 := hRep x
        have : (μ.natAbs : ℤ) ≤ (A x.1 ∪ crossLab f x.1).card := by
          rw [Int.natCast_natAbs]; exact h1
        omega
      let emb : Fin Rep ↪ RpIdx U m mk Rep :=
        ⟨fun k => ⟨(x, j, needPhase x.1 μ, k), hmj⟩, by
          intro a b h; simp only [Subtype.mk.injEq, Prod.mk.injEq] at h; exact h.2.2.2⟩
      have hcount : (usedRep A f).filter (fun q => q.1.1 = x ∧ (some j : Option (Fin m)) = some q.1.2.1) =
          ((univ : Finset (Fin Rep)).filter fun k => k.val < μ.natAbs / 2).map emb := by
        ext q
        simp only [usedRep, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk,
          Option.some.injEq]
        constructor
        · rintro ⟨⟨he, hk⟩, hx, hj⟩
          refine ⟨q.1.2.2.2, by have := hk; rw [hx, ← hj] at this; rw [hμ]; exact this, ?_⟩
          apply Subtype.ext
          show (x, j, needPhase x.1 μ, q.1.2.2.2) = q.1
          rw [hμ, ← hx, hj, ← he]
        · rintro ⟨k, hk, rfl⟩
          exact ⟨⟨rfl, hk⟩, rfl, rfl⟩
      rw [← sum_filter, hcount, sum_map]
      have hconst : ∀ k ∈ ((univ : Finset (Fin Rep)).filter fun k => k.val < μ.natAbs / 2),
          2 * (psgn x.1 * (if needPhase x.1 (crossMu A f x.1 (emb k).1.2.1) then 1 else -1)) =
            2 * (psgn x.1 * if needPhase x.1 μ then 1 else -1) := by
        intro k _; rfl
      rw [sum_congr rfl hconst, sum_const, card_fin_lt hle, nsmul_eq_mul]
      rw [needPhase_eff x.1 hμe]; ring

end X1362
