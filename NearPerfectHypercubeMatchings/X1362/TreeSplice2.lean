import X1362.TreeSplice1
import X1362.Gluing

/-!
# Lemma 10, part 2: splicing two companion cycles

`tree-splice.md` l. 74–80. Take two disjoint sides with companion cycles
`P₁ ∪ C₁` and `P₂ ∪ C₂`. Cut the edge `u₁ v₁` of `C₁` and the edge `u₂ v₂`
of `C₂`, and rejoin by the host edges `u₁ u₂` and `v₁ v₂`. The result is one
companion of `P₁ ∪ P₂`.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma reach_of_adj_reach {G₁ G₂ : SimpleGraph V} (h : ∀ x y, G₁.Adj x y → G₂.Reachable x y)
    {u v : V} (huv : G₁.Reachable u v) : G₂.Reachable u v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- In a companion cycle, every vertex reaches a cut end without the cut edge. -/
lemma reach_cut_of_mem {host : SimpleGraph V} {W : Finset V} {P C : SimpleGraph V}
    (hc : IsCompanionOn host W P C) (hP : IsPairingOn W P) {u v : V} (huv : C.Adj u v)
    {x : V} (hx : x ∈ W) : (P ⊔ cutEdge C u v).Reachable x u := by
  have huW : u ∈ W := hc.pairing.supp _ _ huv
  have hr := hc.conn x hx u huW
  apply reach_of_adj_reach _ hr
  rintro a b (h | h)
  · exact Adj.reachable (Or.inl h)
  · by_cases h1 : a = u ∧ b = v
    · obtain ⟨rfl, rfl⟩ := h1; exact reach_cutEdge hc hP huv
    by_cases h2 : a = v ∧ b = u
    · obtain ⟨rfl, rfl⟩ := h2; exact (reach_cutEdge hc hP huv).symm
    · exact Adj.reachable (Or.inr ⟨h, h1, h2⟩)

/-- **Splicing two companion cycles.** -/
theorem companion_splice {host : SimpleGraph V} {W₁ W₂ : Finset V} (hW : Disjoint W₁ W₂)
    {P₁ P₂ C₁ C₂ : SimpleGraph V} (hP₁ : IsPairingOn W₁ P₁) (hP₂ : IsPairingOn W₂ P₂)
    (hc₁ : IsCompanionOn host W₁ P₁ C₁) (hc₂ : IsCompanionOn host W₂ P₂ C₂)
    {u₁ v₁ u₂ v₂ : V} (h₁ : C₁.Adj u₁ v₁) (h₂ : C₂.Adj u₂ v₂)
    (hu : host.Adj u₁ u₂) (hv : host.Adj v₁ v₂) :
    IsCompanionOn host (W₁ ∪ W₂) (P₁ ⊔ P₂)
      (cutEdge C₁ u₁ v₁ ⊔ cutEdge C₂ u₂ v₂ ⊔ pairGraph u₁ u₂ ⊔ pairGraph v₁ v₂) := by
  have hu₁ : u₁ ∈ W₁ := hc₁.pairing.supp _ _ h₁
  have hv₁ : v₁ ∈ W₁ := hc₁.pairing.mem_right h₁
  have hu₂ : u₂ ∈ W₂ := hc₂.pairing.supp _ _ h₂
  have hv₂ : v₂ ∈ W₂ := hc₂.pairing.mem_right h₂
  have hn : ∀ x, x ∈ W₁ → x ∉ W₂ := fun x hx hx' => Finset.disjoint_left.mp hW hx hx'
  have hne₁ : u₁ ≠ v₁ := h₁.ne
  have hne₂ : u₂ ≠ v₂ := h₂.ne
  have hpg : ∀ {a b x y : V}, (pairGraph a b).Adj x y → (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
    intro a b x y h
    rw [pairGraph_adj, Sym2.eq_iff] at h; exact h.1
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- host edges
    rintro x y (((h | h) | h) | h)
    · exact hc₁.le h.1
    · exact hc₂.le h.1
    · rcases hpg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hu, hu.symm]
    · rcases hpg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hv, hv.symm]
  · -- support
    rintro x y (((h | h) | h) | h)
    · exact mem_union_left _ (hc₁.pairing.supp _ _ h.1)
    · exact mem_union_right _ (hc₂.pairing.supp _ _ h.1)
    · rcases hpg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [mem_union_left _ hu₁, mem_union_right _ hu₂]
    · rcases hpg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [mem_union_left _ hv₁, mem_union_right _ hv₂]
  · -- each vertex has one new partner
    intro x hx
    -- generic description of the new neighbours
    have key : ∀ (W W' : Finset V) (C C' : SimpleGraph V) (u v u' v' : V),
        IsPairingOn W C → IsPairingOn W' C' → (∀ z, z ∈ W → z ∉ W') → C.Adj u v →
        u' ∈ W' → v' ∈ W' → x ∈ W →
        ∃! y, (cutEdge C u v ⊔ cutEdge C' u' v' ⊔ pairGraph u u' ⊔ pairGraph v v').Adj x y := by
      intro W W' C C' u v u' v' hC hC' hn' huv hu' hv' hxW
      have huW := hC.supp _ _ huv
      have hvW := hC.mem_right huv
      have hxW' : x ∉ W' := hn' x hxW
      by_cases hxu : x = u
      · subst hxu
        refine ⟨u', Or.inl (Or.inr (pairGraph_adj.mpr ⟨rfl, fun h => hxW' (h ▸ hu')⟩)), ?_⟩
        rintro y (((h | h) | h) | h)
        · exact absurd ⟨rfl, hC.eq h.1 huv⟩ h.2.1
        · exact absurd (hC'.supp _ _ h.1) hxW'
        · rcases hpg h with ⟨-, rfl⟩ | ⟨h', -⟩; rfl; exact absurd (h' ▸ hu') hxW'
        · rcases hpg h with ⟨h', -⟩ | ⟨h', -⟩
          · exact absurd h' huv.ne
          · exact absurd (h' ▸ hv') hxW'
      by_cases hxv : x = v
      · subst hxv
        refine ⟨v', Or.inr (pairGraph_adj.mpr ⟨rfl, fun h => hxW' (h ▸ hv')⟩), ?_⟩
        rintro y (((h | h) | h) | h)
        · exact absurd ⟨rfl, hC.eq h.1 huv.symm⟩ h.2.2
        · exact absurd (hC'.supp _ _ h.1) hxW'
        · rcases hpg h with ⟨h', -⟩ | ⟨h', -⟩
          · exact absurd h'.symm huv.ne
          · exact absurd (h' ▸ hu') hxW'
        · rcases hpg h with ⟨-, rfl⟩ | ⟨h', -⟩; rfl; exact absurd (h' ▸ hv') hxW'
      · obtain ⟨y, hy, hyu⟩ := hC.unique x hxW
        refine ⟨y, Or.inl (Or.inl (Or.inl ⟨hy, fun h => hxu h.1, fun h => hxv h.1⟩)), ?_⟩
        rintro z (((h | h) | h) | h)
        · exact hyu z h.1
        · exact absurd (hC'.supp _ _ h.1) hxW'
        · rcases hpg h with ⟨h', -⟩ | ⟨h', -⟩
          · exact absurd h' hxu
          · exact absurd (h' ▸ hu') hxW'
        · rcases hpg h with ⟨h', -⟩ | ⟨h', -⟩
          · exact absurd h' hxv
          · exact absurd (h' ▸ hv') hxW'
    rcases mem_union.mp hx with hx | hx
    · exact key W₁ W₂ C₁ C₂ u₁ v₁ u₂ v₂ hc₁.pairing hc₂.pairing hn h₁ hu₂ hv₂ hx
    · -- the symmetric arrangement
      obtain ⟨y, hy, hyu⟩ := key W₂ W₁ C₂ C₁ u₂ v₂ u₁ v₁ hc₂.pairing hc₁.pairing
        (fun z hz hz' => hn z hz' hz) h₂ hu₁ hv₁ hx
      have heq : ∀ y, (cutEdge C₂ u₂ v₂ ⊔ cutEdge C₁ u₁ v₁ ⊔ pairGraph u₂ u₁ ⊔
          pairGraph v₂ v₁).Adj x y ↔
          (cutEdge C₁ u₁ v₁ ⊔ cutEdge C₂ u₂ v₂ ⊔ pairGraph u₁ u₂ ⊔ pairGraph v₁ v₂).Adj x y := by
        intro y
        simp only [sup_adj, pairGraph_adj, Sym2.eq_swap (a := u₂), Sym2.eq_swap (a := v₂)]
        tauto
      exact ⟨y, (heq y).mp hy, fun z hz => hyu z ((heq z).mpr hz)⟩
  · -- disjoint from the pairing
    rw [disjoint_iff_inf_le]
    rintro x y ⟨hP | hP, ((h | h) | h) | h⟩
    · exact (disjoint_iff_inf_le.mp hc₁.disj) ⟨hP, h.1⟩
    · exact hn _ (hP₁.supp _ _ hP) (hc₂.pairing.supp _ _ h.1)
    · rcases hpg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn _ (hP₁.mem_right hP) hu₂
      · exact hn _ (hP₁.supp _ _ hP) hu₂
    · rcases hpg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn _ (hP₁.mem_right hP) hv₂
      · exact hn _ (hP₁.supp _ _ hP) hv₂
    · exact hn _ (hc₁.pairing.supp _ _ h.1) (hP₂.supp _ _ hP)
    · exact (disjoint_iff_inf_le.mp hc₂.disj) ⟨hP, h.1⟩
    · rcases hpg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn _ hu₁ (hP₂.supp _ _ hP)
      · exact hn _ hu₁ (hP₂.mem_right hP)
    · rcases hpg h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn _ hv₁ (hP₂.supp _ _ hP)
      · exact hn _ hv₁ (hP₂.mem_right hP)
  · -- connected
    set G := (P₁ ⊔ P₂) ⊔ (cutEdge C₁ u₁ v₁ ⊔ cutEdge C₂ u₂ v₂ ⊔ pairGraph u₁ u₂ ⊔
      pairGraph v₁ v₂)
    have hG₁ : P₁ ⊔ cutEdge C₁ u₁ v₁ ≤ G := sup_le_sup le_sup_left
      (le_sup_left.trans (le_sup_left.trans le_sup_left))
    have hG₂ : P₂ ⊔ cutEdge C₂ u₂ v₂ ≤ G := sup_le_sup le_sup_right
      (le_sup_right.trans (le_sup_left.trans le_sup_left))
    have hbridge : G.Adj u₁ u₂ :=
      Or.inr (Or.inl (Or.inr (pairGraph_adj.mpr ⟨rfl, fun h => hn _ hu₁ (h ▸ hu₂)⟩)))
    have hto : ∀ x ∈ W₁ ∪ W₂, G.Reachable x u₁ := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact (reach_cut_of_mem hc₁ hP₁ h₁ hx).mono hG₁
      · exact ((reach_cut_of_mem hc₂ hP₂ h₂ hx).mono hG₂).trans hbridge.reachable.symm
    intro x hx y hy
    exact (hto x hx).trans (hto y hy).symm

end X1362
