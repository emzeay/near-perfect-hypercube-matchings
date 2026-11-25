import X1362.FG3

/-!
# Fixed guards, part 4: padding columns

`X1362-proof.md` l. 2966–2975. To cancel the slab imbalance, erase fully
covered columns of a prescribed projected sign whose footprints are pairwise
far apart: no neighbourhood `nbr t` meets two of them. Two footprints
*conflict* if some neighbourhood meets both; a column conflicts with at most
`9d²` columns (**`card_conf_le`**), so a greedy choice (**`greedy`**) finds
`m` pairwise non-conflicting candidates among `m(9d²+1)` (**`exists_pad`**).
Each tag then has at most three padding-footprint neighbours.
-/

namespace X1362

open Finset

variable {d : ℕ}

/-- **Greedy selection** of pairwise non-conflicting elements. -/
theorem greedy {α : Type*} [Fintype α] [DecidableEq α] (R : α → α → Prop) [DecidableRel R]
    (hR : ∀ a b, R a b → R b a) (B : ℕ) (hB : ∀ a, (univ.filter (R a)).card ≤ B) :
    ∀ (m : ℕ) (P : Finset α), m * (B + 1) ≤ P.card →
      ∃ S ⊆ P, S.card = m ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ R a b
  | 0, P, _ => ⟨∅, empty_subset _, rfl, by simp⟩
  | m + 1, P, h => by
    have hP : P.Nonempty := by
      rw [← card_pos]; have : 0 < (m + 1) * (B + 1) := by positivity
      omega
    obtain ⟨a, ha⟩ := hP
    set P' := (P.erase a).filter fun b => ¬ R a b
    have h1 := card_filter_add_card_filter_not (s := P.erase a) (R a)
    have h2 : ((P.erase a).filter (R a)).card ≤ B :=
      (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hB a)
    have h3 := card_erase_of_mem ha
    have hP' : m * (B + 1) ≤ P'.card := by
      have : (m + 1) * (B + 1) = m * (B + 1) + B + 1 := by ring
      simp only [P']; omega
    obtain ⟨S', hS', hc, hpair⟩ := greedy R hR B hB m P' hP'
    have haS : a ∉ S' := fun h => by
      have := (mem_filter.mp (hS' h)).1; simp at this
    refine ⟨insert a S', ?_, by rw [card_insert_of_notMem haS, hc], ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact ha
      · exact mem_of_mem_erase (mem_filter.mp (hS' hx)).1
    · intro x hx y hy hxy
      rcases mem_insert.mp hx with hxa | hx' <;> rcases mem_insert.mp hy with hya | hy'
      · exact absurd (hxa.trans hya.symm) hxy
      · rw [hxa]; exact (mem_filter.mp (hS' hy')).2
      · rw [hya]; exact fun h => (mem_filter.mp (hS' hx')).2 (hR _ _ h)
      · exact hpair x hx' y hy' hxy

namespace ErasedChart

variable (C : ErasedChart d)

/-- Two columns conflict if a neighbourhood meets both footprints. -/
def conf (c c' : Cube d) : Prop :=
  ∃ t, (C.foot {c} ∩ nbr t).Nonempty ∧ (C.foot {c'} ∩ nbr t).Nonempty

lemma conf_symm {c c' : Cube d} (h : C.conf c c') : C.conf c' c := by
  obtain ⟨t, h1, h2⟩ := h; exact ⟨t, h2, h1⟩

open Classical in
/-- **Conflict count.** -/
lemma card_conf_le (c : Cube d) : (univ.filter (C.conf c)).card ≤ 9 * d ^ 2 := by
  set cand : Cube d → Finset (Cube d) := fun y => {y, (C.mate (false, y)).2, (C.mate (true, y)).2}
  have hsub : univ.filter (C.conf c) ⊆
      (C.foot {c}).biUnion fun x => (nbr x).biUnion fun t => (nbr t).biUnion cand := by
    intro c' hc'
    obtain ⟨t, ⟨x, hx⟩, ⟨y, hy⟩⟩ := (mem_filter.mp hc').2
    rw [mem_inter] at hx hy
    refine mem_biUnion.mpr ⟨x, hx.1, mem_biUnion.mpr ⟨t, mem_nbr_comm.mp hx.2,
      mem_biUnion.mpr ⟨y, hy.2, ?_⟩⟩⟩
    simp only [cand, mem_insert, mem_singleton]
    rcases C.foot_cases hy.1 with h | h | h <;> rw [mem_singleton] at h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  refine (card_le_card hsub).trans ?_
  have hc3 : ∀ y, (cand y).card ≤ 3 := fun y => by
    simp only [cand]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  have h2 : ∀ x, ((nbr x).biUnion fun t => (nbr t).biUnion cand).card ≤ d * (d * 3) := by
    intro x
    have hin : ∀ t, ((nbr t).biUnion cand).card ≤ d * 3 := fun t =>
      (card_biUnion_le_card_mul _ _ 3 fun y _ => hc3 y).trans (by rw [card_nbr])
    exact (card_biUnion_le_card_mul _ _ (d * 3) fun t _ => hin t).trans (by rw [card_nbr])
  refine (card_biUnion_le_card_mul _ _ _ fun x _ => h2 x).trans ?_
  have := C.card_foot_le {c}
  rw [card_singleton] at this
  calc (C.foot {c}).card * (d * (d * 3)) ≤ 3 * (d * (d * 3)) := Nat.mul_le_mul_right _ this
    _ = 9 * d ^ 2 := by ring

/-- **The load of a conflict-free padding set.** -/
lemma card_foot_pad_le {S : Finset (Cube d)} (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ C.conf a b)
    (t : Cube d) : (C.foot S ∩ nbr t).card ≤ 3 := by
  classical
  have hS1 : S = S.biUnion fun c => ({c} : Finset (Cube d)) := by
    ext c; simp
  rw [hS1, foot_biUnion]
  by_cases he : ((S.biUnion fun c => C.foot {c}) ∩ nbr t).Nonempty
  · obtain ⟨y₀, hy₀⟩ := he
    rw [mem_inter, mem_biUnion] at hy₀
    obtain ⟨⟨c₀, hc₀, hy₀'⟩, hy₀t⟩ := hy₀
    have hsub : (S.biUnion fun c => C.foot {c}) ∩ nbr t ⊆ C.foot {c₀} := by
      intro y hy
      rw [mem_inter, mem_biUnion] at hy
      obtain ⟨⟨c, hc, hyc⟩, hyt⟩ := hy
      by_cases hcc : c₀ = c
      · rw [hcc]; exact hyc
      · exact absurd ⟨t, ⟨y₀, mem_inter.mpr ⟨hy₀', hy₀t⟩⟩, ⟨y, mem_inter.mpr ⟨hyc, hyt⟩⟩⟩
          (hS c₀ hc₀ c hc hcc)
    have := C.card_foot_le {c₀}
    rw [card_singleton] at this
    exact (card_le_card hsub).trans this
  · rw [not_nonempty_iff_eq_empty.mp he, card_empty]; omega

end ErasedChart

lemma sg_false (t : Cube d) : sg ((false, t) : Lab d) = if parity t = 0 then 1 else -1 := by
  simp [sg, lpar]

/-- Half of the tags have a given projected sign. -/
lemma card_sg_class (hd : 1 ≤ d) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    2 * (univ.filter fun t : Cube d => sg ((false, t) : Lab d) = σ).card = 2 ^ d := by
  have h1 := card_even_eq_card_odd hd (n := d)
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Cube d))) (fun x => IsEven x)
  rw [card_univ, Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin] at h2
  rcases hσ with rfl | rfl
  · have : (univ.filter fun t : Cube d => sg ((false, t) : Lab d) = 1) = univ.filter fun x => IsEven x := by
      ext t; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, sg_false]; unfold IsEven
      split_ifs with h <;> simp [h]
    rw [this]; omega
  · have : (univ.filter fun t : Cube d => sg ((false, t) : Lab d) = -1) =
        univ.filter fun x => ¬ IsEven x := by
      ext t; rw [mem_filter, mem_filter]; simp only [mem_univ, true_and, sg_false]; unfold IsEven
      split_ifs with h <;> simp [h]
    rw [this]; omega

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
/-- **Padding columns exist.** -/
theorem exists_pad (hd : 1 ≤ d) (X : Finset (Cube d)) (k : ℕ) (hk : C.OH.card ≤ 2 * k) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (m : ℕ) (h : m * (9 * d ^ 2 + 1) + 2 * k + X.card ≤ 2 ^ (d - 1)) :
    ∃ P : Finset (Cube d), P.card = m ∧ Disjoint P X ∧ (∀ t ∈ P, C.Cov (false, t) ∧ C.Cov (true, t)) ∧
      (∀ t ∈ P, sg ((false, t) : Lab d) = σ) ∧ ∀ t, (C.foot P ∩ nbr t).card ≤ 3 := by
  set Q := univ.filter fun t : Cube d => sg ((false, t) : Lab d) = σ ∧ t ∉ X ∧
    C.Cov (false, t) ∧ C.Cov (true, t)
  set Z := univ.filter fun t : Cube d => sg ((false, t) : Lab d) = σ
  have hZ := card_sg_class hd hσ
  have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simp [pow_succ]; ring
  have hsub : Z ⊆ (Q ∪ X) ∪ C.OH.image Prod.snd := by
    intro t ht
    have hs := (mem_filter.mp ht).2
    by_cases hX : t ∈ X
    · exact mem_union_left _ (mem_union_right _ hX)
    by_cases h0 : C.Cov (false, t)
    · by_cases h1 : C.Cov (true, t)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hs, hX, h0, h1⟩))
      · exact mem_union_right _ (mem_image.mpr ⟨(true, t), (C.mem_OH).mpr h1, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(false, t), (C.mem_OH).mpr h0, rfl⟩)
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (add_le_add (card_union_le _ _) (card_image_le (s := C.OH) (f := Prod.snd))))
  have hQ : m * (9 * d ^ 2 + 1) ≤ Q.card := by
    have hZ' : 2 * Z.card = 2 ^ d := hZ
    omega
  obtain ⟨P, hPQ, hPc, hPconf⟩ := greedy C.conf (fun a b h => C.conf_symm h) (9 * d ^ 2)
    C.card_conf_le m Q hQ
  refine ⟨P, hPc, ?_, ?_, ?_, C.card_foot_pad_le hPconf⟩
  · rw [disjoint_left]; intro t ht; exact (mem_filter.mp (hPQ ht)).2.2.1
  · intro t ht; exact ⟨(mem_filter.mp (hPQ ht)).2.2.2.1, (mem_filter.mp (hPQ ht)).2.2.2.2⟩
  · intro t ht; exact (mem_filter.mp (hPQ ht)).2.1

end ErasedChart

end X1362
