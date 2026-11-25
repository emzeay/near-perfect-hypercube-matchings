import X1362.PacketLaw

/-!
# Joint position law and Haxell's theorem

`packet-transport.md` l. 199–211. For two distinct nonempty symbol sets
`J ≠ J'`, the second label equals any prescribed function of the first for
at most `4^m` assignments. In each coordinate, one value of the first bit
occurs with both values of the second.

Haxell's independent transversal theorem is published (Haxell, *Combin.
Probab. Comput.* 10 (2001); exact form: Haxell–Wdowinski, *J. Graph Theory*,
Theorem 1). It is stated as the named hypothesis `HaxellIT`.
-/

namespace X1362

open Finset

variable {m : ℕ}

/-- **Haxell's independent transversal theorem** (published): in a finite
graph of maximum degree at most `Δ ≥ 1` whose vertices are partitioned into
classes of size at least `2Δ`, there is an independent transversal. (The
condition `Δ ≥ 1` is part of the theorem: for `Δ = 0` a class could be
empty.) -/
def HaxellIT : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (part : V → Fin n) (Δ : ℕ), 1 ≤ Δ → (∀ v, G.degree v ≤ Δ) →
    (∀ i, 2 * Δ ≤ (Finset.univ.filter fun v => part v = i).card) →
    ∃ t : Fin n → V, (∀ i, part (t i) = i) ∧ ∀ i j, ¬ G.Adj (t i) (t j)

/-- The number of symbols with prescribed membership in `J` and `J'`. -/
def nJoint (J J' : Finset (Fin 5)) (α β : Bool) : ℕ :=
  ((univ : Finset (Fin 5)).filter fun c => decide (c ∈ J) = α ∧ decide (c ∈ J') = β).card

/-- The larger of the two counts for a value of the first bit. -/
def mJoint (J J' : Finset (Fin 5)) (α : Bool) : ℕ := max (nJoint J J' α true) (nJoint J J' α false)

lemma nJoint_sum (J J' : Finset (Fin 5)) (α : Bool) :
    nJoint J J' α true + nJoint J J' α false =
      ((univ : Finset (Fin 5)).filter fun c => decide (c ∈ J) = α).card := by
  classical
  unfold nJoint
  rw [← card_union_of_disjoint]
  · congr 1; ext c; simp only [mem_union, mem_filter, mem_univ, true_and]
    cases decide (c ∈ J') <;> simp
  · rw [Finset.disjoint_left]; intro c h1 h2
    simp only [mem_filter] at h1 h2; rw [h1.2.2] at h2; simp at h2

/-- **One value of the first bit occurs with both values of the second**
(l. 204–207): for distinct nonempty `J, J'` avoiding the unused symbol,
`M(true) + M(false) ≤ 4`. -/
lemma mJoint_sum (J J' : Finset (Fin 5)) (hJ : J ≠ J') (h0 : 0 ∉ J) (h0' : 0 ∉ J')
    (hne : J.Nonempty) (hne' : J'.Nonempty) : mJoint J J' true + mJoint J J' false ≤ 4 := by
  classical
  have htot : nJoint J J' true true + nJoint J J' true false + (nJoint J J' false true +
      nJoint J J' false false) = 5 := by
    rw [nJoint_sum, nJoint_sum, ← card_union_of_disjoint]
    · rw [show ((univ : Finset (Fin 5)).filter fun c => decide (c ∈ J) = true) ∪
          (univ.filter fun c => decide (c ∈ J) = false) = univ by ext c; by_cases h : c ∈ J <;> simp [h]]
      rfl
    · rw [Finset.disjoint_left]; intro c h1 h2
      simp only [mem_filter] at h1 h2; rw [h1.2] at h2; simp at h2
  have hpos : ∀ α β, (∃ c, decide (c ∈ J) = α ∧ decide (c ∈ J') = β) → 1 ≤ nJoint J J' α β := by
    rintro α β ⟨c, hc⟩
    exact card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
  have h00 : 1 ≤ nJoint J J' false false := hpos _ _ ⟨0, by simp [h0, h0']⟩
  unfold mJoint
  by_cases hsub : J' ⊆ J
  · -- some symbol of `J` is outside `J'`, and `J'` is nonempty
    obtain ⟨c, hcJ, hcJ'⟩ : ∃ c ∈ J, c ∉ J' := by
      by_contra h; push Not at h; exact hJ (Subset.antisymm h hsub)
    obtain ⟨c', hc'⟩ := hne'
    have h1 : 1 ≤ nJoint J J' true false := hpos _ _ ⟨c, by simp [hcJ, hcJ']⟩
    have h2 : 1 ≤ nJoint J J' true true := hpos _ _ ⟨c', by simp [hsub hc', hc']⟩
    omega
  · obtain ⟨c, hcJ', hcJ⟩ : ∃ c ∈ J', c ∉ J := by
      by_contra h; push Not at h; exact hsub h
    have h1 : 1 ≤ nJoint J J' false true := hpos _ _ ⟨c, by simp [hcJ, hcJ']⟩
    omega

/-- The assignments with prescribed labels at two positions form a product
set. -/
lemma card_two_labels (z ℓ ℓ' : Cube m) (J J' : Finset (Fin 5)) :
    ((univ : Finset (Fin m → Fin 5)).filter fun f =>
        labelOf z J f = ℓ ∧ labelOf z J' f = ℓ').card =
      ∏ i, nJoint J J' (xor (ℓ i) (z i)) (xor (ℓ' i) (z i)) := by
  classical
  unfold nJoint
  rw [← Fintype.card_piFinset]
  congr 1
  ext f
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩ i
    have e1 := congrFun h1 i; have e2 := congrFun h2 i
    unfold labelOf at e1 e2
    rw [← e1, ← e2]
    cases z i <;> simp
  · intro h
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> obtain ⟨h1, h2⟩ := h i <;> unfold labelOf
    · rw [h1]; cases ℓ i <;> cases z i <;> rfl
    · rw [h2]; cases ℓ' i <;> cases z i <;> rfl

/-- **The joint bound** (l. 207–210): for distinct nonempty `J, J'` avoiding
the unused symbol and any `φ`, at most `4^m` assignments have
`label_{J'} = φ(label_J)`. -/
theorem card_joint_le (z : Cube m) {J J' : Finset (Fin 5)} (hJ : J ≠ J') (h0 : 0 ∉ J)
    (h0' : 0 ∉ J') (hne : J.Nonempty) (hne' : J'.Nonempty) (φ : Cube m → Cube m) :
    ((univ : Finset (Fin m → Fin 5)).filter fun f =>
        labelOf z J' f = φ (labelOf z J f)).card ≤ 4 ^ m := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun f => labelOf z J f) (t := univ)
    (fun _ _ => mem_univ _)]
  have hfib : ∀ ℓ : Cube m, ((univ.filter fun f : Fin m → Fin 5 =>
      labelOf z J' f = φ (labelOf z J f)).filter fun f => labelOf z J f = ℓ).card ≤
      ∏ i, mJoint J J' (xor (ℓ i) (z i)) := by
    intro ℓ
    have : ((univ.filter fun f : Fin m → Fin 5 =>
        labelOf z J' f = φ (labelOf z J f)).filter fun f => labelOf z J f = ℓ) =
        univ.filter fun f => labelOf z J f = ℓ ∧ labelOf z J' f = φ ℓ := by
      ext f; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2, h1⟩
    rw [this, card_two_labels]
    apply prod_le_prod' ; intro i _
    unfold mJoint
    cases xor (φ ℓ i) (z i)
    · exact le_max_right _ _
    · exact le_max_left _ _
  calc ∑ ℓ, ((univ.filter fun f : Fin m → Fin 5 =>
        labelOf z J' f = φ (labelOf z J f)).filter fun f => labelOf z J f = ℓ).card
      ≤ ∑ ℓ : Cube m, ∏ i, mJoint J J' (xor (ℓ i) (z i)) := sum_le_sum fun ℓ _ => hfib ℓ
    _ = ∏ i : Fin m, ∑ b : Bool, mJoint J J' (xor b (z i)) :=
        (Fintype.prod_sum (fun i b => mJoint J J' (xor b (z i)))).symm
    _ ≤ ∏ _i : Fin m, 4 := by
        apply prod_le_prod' ; intro i _
        have := mJoint_sum J J' hJ h0 h0' hne hne'
        cases z i <;> simp [Fintype.sum_bool] <;> omega
    _ = 4 ^ m := by simp

end X1362
