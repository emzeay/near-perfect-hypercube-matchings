import X1362.SF1

/-!
# Survivor forest, part 2: guard switching on a matching

`X1362-proof.md` l. 3117–3122. Data: a host graph `G`, the old matching `M`,
a selected matching `K` (no common edge with `M`, `M ⊔ K` acyclic, every
hole saturated), and a set `A` of holes each of which has its `K` edge to
`a u` (its current arm); the other arm `b u` is adjacent to `u` in `G`, not a
hole and `K`-unmatched, and `b` is injective on `A`.

The switched graph `swG K A a b` removes the edges `u – a u` and adds the
edges `u – b u` (`u ∈ A`). **`swG_props`**: it is a matching inside `G`
avoiding `M`, `M ⊔ swG` is acyclic (each switched hole is a leaf), every hole
is saturated; adjacency is unchanged away from `A`, `a '' A`, `b '' A`; the
labels `a u` become unmatched and the labels `b u` become matched; every edge
of `swG` at `v` is a `K` edge unless `v ∈ A` or `v = b u`.
-/

set_option linter.unusedSectionVars false

namespace X1362

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `if_pos` without the deprecation. -/
theorem sfP {c : Prop} [Decidable c] (h : c) {α : Sort*} {t e : α} : ite c t e = t := by simp [h]

/-- `if_neg` without the deprecation. -/
theorem sfN {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} {t e : α} : ite c t e = e := by simp [h]

/-- **The switched selected graph**: remove `u – a u`, add `u – b u` for `u ∈ A`. -/
def swG (K : SimpleGraph V) (A : Finset V) (a b : V → V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ((K.Adj x y ∧ ¬ (x ∈ A ∧ y = a x) ∧ ¬ (y ∈ A ∧ x = a y)) ∨
    (x ∈ A ∧ y = b x) ∨ (y ∈ A ∧ x = b y))
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rcases h.2 with ⟨h1, h2, h3⟩ | h | h
    · exact Or.inl ⟨h1.symm, h3, h2⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Switch

variable (G M K : SimpleGraph V) (holes A : Finset V) (a b : V → V)

/-- **Guard switching on a matching.** -/
theorem swG_props
    (hK : IsMatchingGraph K) (hKG : K ≤ G) (hMK : ∀ x y, K.Adj x y → ¬ M.Adj x y)
    (hacyc : (M ⊔ K).IsAcyclic) (hHM : ∀ h ∈ holes, ∀ u, ¬ M.Adj h u)
    (hsat : ∀ h ∈ holes, ∃ u, K.Adj h u)
    (hAh : A ⊆ holes) (ha : ∀ u ∈ A, K.Adj u (a u)) (hah : ∀ u ∈ A, a u ∉ holes)
    (hbG : ∀ u ∈ A, G.Adj u (b u)) (hbh : ∀ u ∈ A, b u ∉ holes)
    (hbK : ∀ u ∈ A, ∀ z, ¬ K.Adj (b u) z)
    (hbinj : ∀ u ∈ A, ∀ w ∈ A, b u = b w → u = w) :
    let K' := swG K A a b
    IsMatchingGraph K' ∧ K' ≤ G ∧ (∀ x y, K'.Adj x y → ¬ M.Adj x y) ∧ (M ⊔ K').IsAcyclic ∧
      (∀ h ∈ holes, ∃ u, K'.Adj h u) ∧
      (∀ u ∈ A, K'.Adj u (b u)) ∧ (∀ u ∈ A, ∀ z, ¬ K'.Adj (a u) z) ∧
      (∀ v, v ∉ A → (∀ u ∈ A, v ≠ a u ∧ v ≠ b u) → ∀ y, (K'.Adj v y ↔ K.Adj v y)) ∧
      (∀ v z, K'.Adj v z → K.Adj v z ∨ v ∈ A ∨ ∃ u ∈ A, v = b u) := by
  intro K'
  have hbne : ∀ u ∈ A, u ≠ b u := fun u hu he => hbh u hu (he ▸ hAh hu)
  -- the edges of `K'` at a switched hole
  have hat : ∀ u ∈ A, ∀ y, K'.Adj u y → y = b u := by
    rintro u hu y ⟨-, h⟩
    rcases h with ⟨h1, h2, -⟩ | ⟨-, rfl⟩ | ⟨hy, he⟩
    · exact absurd ⟨hu, hK _ _ _ h1 (ha u hu)⟩ h2
    · rfl
    · exact absurd (he ▸ hAh hu) (hbh y hy)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- matching
    intro x y z hy hz
    by_cases hx : x ∈ A
    · rw [hat x hx y hy, hat x hx z hz]
    · have hx' : ∀ y, K'.Adj x y → K.Adj x y ∨ (y ∈ A ∧ x = b y) := by
        rintro y ⟨-, h1 | ⟨h2, -⟩ | h3⟩
        · exact Or.inl h1.1
        · exact absurd h2 hx
        · exact Or.inr h3
      rcases hx' y hy with h1 | ⟨h1, e1⟩ <;> rcases hx' z hz with h2 | ⟨h2, e2⟩
      · exact hK _ _ _ h1 h2
      · exact absurd (e2 ▸ h1) (hbK z h2 y)
      · exact absurd (e1 ▸ h2) (hbK y h1 z)
      · exact hbinj y h1 z h2 (e1.symm.trans e2)
  · -- inside the host
    rintro x y ⟨-, h1 | ⟨hx, rfl⟩ | ⟨hy, rfl⟩⟩
    · exact hKG h1.1
    · exact hbG x hx
    · exact (hbG y hy).symm
  · -- avoiding `M`
    rintro x y ⟨-, h1 | ⟨hx, rfl⟩ | ⟨hy, rfl⟩⟩
    · exact hMK x y h1.1
    · exact hHM x (hAh hx) _
    · exact fun h => hHM y (hAh hy) _ h.symm
  · -- acyclic
    let K0 : SimpleGraph V :=
      { Adj := fun x y => K.Adj x y ∧ ¬ (x ∈ A ∧ y = a x) ∧ ¬ (y ∈ A ∧ x = a y)
        symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h => h.1.ne rfl⟩ }
    let N : SimpleGraph V := SimpleGraph.fromRel fun x y => x ∈ A ∧ y = b x
    have e : M ⊔ K' = (M ⊔ K0) ⊔ N := by
      ext x y
      simp only [sup_adj, K', swG, N, K0, fromRel_adj]
      constructor
      · rintro (h | ⟨hne, h1 | h2 | h3⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨hne, Or.inl h2⟩
        · exact Or.inr ⟨hne, Or.inr h3⟩
      · rintro ((h | h) | ⟨hne, h2 | h3⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h.1.ne, Or.inl h⟩
        · exact Or.inr ⟨hne, Or.inr (Or.inl h2)⟩
        · exact Or.inr ⟨hne, Or.inr (Or.inr h3)⟩
    rw [e]
    have hle : M ⊔ K0 ≤ M ⊔ K := sup_le_sup_left (fun x y h => h.1) M
    apply SFR.isAcyclic_sup_leaf (hacyc.anti hle)
    intro x y hxy
    simp only [N, fromRel_adj] at hxy
    rw [← e]
    rcases hxy.2 with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · left
      intro z hz
      rcases hz with hM | hz
      · exact absurd hM (hHM x (hAh hx) z)
      · exact hat x hx z hz
    · right
      intro z hz
      rcases hz with hM | hz
      · exact absurd hM (hHM y (hAh hy) z)
      · exact hat y hy z hz
  · -- saturation
    intro h hh
    by_cases hA : h ∈ A
    · exact ⟨b h, hbne h hA, Or.inr (Or.inl ⟨hA, rfl⟩)⟩
    · obtain ⟨u, hu⟩ := hsat h hh
      refine ⟨u, hu.ne, Or.inl ⟨hu, fun h' => hA h'.1, ?_⟩⟩
      rintro ⟨huA, rfl⟩
      exact hah u huA hh
  · intro u hu; exact ⟨hbne u hu, Or.inr (Or.inl ⟨hu, rfl⟩)⟩
  · -- the old arms become unmatched
    rintro u hu z ⟨-, h⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨hx, -⟩ | ⟨hz, he⟩
    · have : z = u := hK _ _ _ h1 (ha u hu).symm
      subst this
      exact h3 ⟨hu, rfl⟩
    · exact hah u hu (hAh hx)
    · exact hbK z hz u (he ▸ (ha u hu).symm)
  · -- unchanged away from the switch
    intro v hvA hv y
    constructor
    · rintro ⟨-, h1 | ⟨hx, -⟩ | ⟨hy, he⟩⟩
      · exact h1.1
      · exact absurd hx hvA
      · exact absurd he (hv y hy).2
    · intro hy
      refine ⟨hy.ne, Or.inl ⟨hy, fun h => hvA h.1, ?_⟩⟩
      rintro ⟨hyA, he⟩
      exact (hv y hyA).1 he
  · -- edges of `K'`
    rintro v z ⟨-, h1 | ⟨hx, -⟩ | ⟨hz, he⟩⟩
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨z, hz, he⟩)

end Switch

end X1362
