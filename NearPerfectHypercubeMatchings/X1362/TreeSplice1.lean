import X1362.Transport
import X1362.Suppression
import X1362.RowCells

/-!
# Lemma 10, part 1: cutting one edge of a companion cycle

`tree-splice.md` l. 76–80. "Cutting a single edge from each child cycle":
in a companion cycle `P ⊔ F` on `W`, deleting a companion edge `u v` leaves a
path from `u` to `v` through all of `W`.
-/

namespace X1362

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The companion with one edge removed. -/
def cutEdge (F : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := F.Adj x y ∧ ¬ (x = u ∧ y = v) ∧ ¬ (x = v ∧ y = u)
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, fun ⟨a, b⟩ => h2 ⟨b, a⟩, fun ⟨a, b⟩ => h1 ⟨b, a⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma cutEdge_le (F : SimpleGraph V) (u v : V) : cutEdge F u v ≤ F := fun _ _ h => h.1

/-- **Cutting an edge of a companion cycle keeps its ends connected.** -/
theorem reach_cutEdge {host : SimpleGraph V} {W : Finset V} {P F : SimpleGraph V}
    (hc : IsCompanionOn host W P F) (hP : IsPairingOn W P) {u v : V} (huv : F.Adj u v) :
    (P ⊔ cutEdge F u v).Reachable u v := by
  classical
  set K := P ⊔ cutEdge F u v
  have huW : u ∈ W := hc.pairing.supp _ _ huv
  have hvW : v ∈ W := hc.pairing.mem_right huv
  have hne : u ≠ v := huv.ne
  -- degrees in `K`
  have hdeg : ∀ w ∈ W, K.degree w = if w = u ∨ w = v then 1 else 2 := by
    intro w hw
    obtain ⟨p, hp, hpu⟩ := hP.unique w hw
    obtain ⟨f, hf, hfu⟩ := hc.pairing.unique w hw
    have hpf : p ≠ f := by
      intro h; subst h
      exact (disjoint_iff_inf_le.mp hc.disj) ⟨hp, hf⟩
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hw'
    · -- the neighbours are just the `P` mate
      rw [card_eq_one]; refine ⟨p, ?_⟩
      ext z; simp only [mem_neighborFinset, mem_singleton]
      constructor
      · rintro (h | ⟨h, h1, h2⟩)
        · exact hpu z h
        · exfalso
          rcases hw' with rfl | rfl
          · have := hc.pairing.eq h huv; subst this; exact h1 ⟨rfl, rfl⟩
          · have := hc.pairing.eq h huv.symm; subst this; exact h2 ⟨rfl, rfl⟩
      · rintro rfl; exact Or.inl hp
    · push Not at hw'
      rw [card_eq_two]; refine ⟨p, f, hpf, ?_⟩
      ext z; simp only [mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro (h | ⟨h, -, -⟩)
        · exact Or.inl (hpu z h)
        · exact Or.inr (hfu z h)
      · rintro (rfl | rfl)
        · exact Or.inl hp
        · exact Or.inr ⟨hf, fun h => hw'.1 h.1, fun h => hw'.2 h.1⟩
  -- the component of `u` stays in `W`
  set c := K.connectedComponentMk u
  have hstay : ∀ x y, K.Adj x y → x ∈ W := by
    rintro x y (h | h)
    · exact hP.supp _ _ h
    · exact hc.pairing.supp _ _ h.1
  have hsupp : ∀ w ∈ c.supp, w ∈ W := by
    intro w hw
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hw
    obtain ⟨p⟩ := hw
    cases p with
    | nil => exact huW
    | cons h _ => exact hstay _ _ h
  have hdeg' : ∀ w ∈ c.supp, K.degree w = 1 ∨ K.degree w = 2 := by
    intro w hw; rw [hdeg w (hsupp w hw)]; split_ifs <;> simp
  have hu1 : u ∈ c.supp.toFinset.filter fun w => K.degree w = 1 := by
    simp [c, hdeg u huW]
  rcases component_leaves K c hdeg' with h0 | h2
  · rw [card_eq_zero] at h0; rw [h0] at hu1; simp at hu1
  · obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp h2
    -- the leaves of the component are `u` and `v`
    have hleaf : ∀ w, w ∈ c.supp.toFinset.filter (fun w => K.degree w = 1) → w = u ∨ w = v := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := mem_filter.mp hw
      have := hdeg w (hsupp w (by simpa using hw1))
      rw [this] at hw2
      split_ifs at hw2 with h
      · exact h
      · simp at hw2
    have hab' : a ∈ c.supp.toFinset.filter (fun w => K.degree w = 1) := by rw [hS]; simp
    have hbb' : b ∈ c.supp.toFinset.filter (fun w => K.degree w = 1) := by rw [hS]; simp
    -- one of the two leaves is `v`
    have hv : v ∈ c.supp := by
      rcases hleaf a hab' with ha | ha <;> rcases hleaf b hbb' with hb | hb
      · exact absurd (ha.trans hb.symm) hab
      · rw [← hb]; simpa using (mem_filter.mp hbb').1
      · rw [← ha]; simpa using (mem_filter.mp hab').1
      · exact absurd (ha.trans hb.symm) hab
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hv
    exact hv.symm

end X1362
