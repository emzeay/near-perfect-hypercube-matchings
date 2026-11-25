import X1362.RootAcyclic
import X1362.T7Rows

/-!
# Local root selection, part 1: heavy directions in a subcube

`tree-splice.md` l. 21–26. In an intact subcube `Q` of dimension `ℓ`, the
prescribed `Q`-edges of a matching number at most `2^{ℓ-1}`. So fewer than
eight directions are heavy, i.e. carry more than `2^{ℓ-4}` prescribed edges.
-/

namespace X1362

open SimpleGraph Finset

variable {ι : Type*} {m : ℕ}

/-- The prescribed edges of direction `j` in the subcube `Q` at row `a`,
indexed by their end with `j`-th bit `false`. -/
noncomputable def prescIn (P : SimpleGraph (ι × Cube m)) (a : ι) (Q : Finset (Cube m))
    (j : Fin m) : Finset (Cube m) := by
  classical exact Q.filter fun w => w j = false ∧ P.Adj (a, w) (a, flip j w)

lemma flip_mem_rowOf' {T : Finset (Fin m)} {t y : Cube m} {k : Fin m} (hk : k ∉ T)
    (hy : y ∈ rowOf T t) : flip k y ∈ rowOf T t := flip_mem_rowOf hk hy

/-- **The prescribed `Q`-edges of a matching** number at most `2^{ℓ-1}`. -/
theorem sum_prescIn_le {P : SimpleGraph (ι × Cube m)} (hP : IsMatchingGraph P) (a : ι)
    (Λ : Finset (Fin m)) (ζ : Cube m) :
    2 * ∑ j ∈ Λ, (prescIn P a (rowOf Λᶜ ζ) j).card ≤ 2 ^ Λ.card := by
  classical
  set Q := rowOf Λᶜ ζ
  set T := Λ.biUnion fun j => prescIn P a Q j
  -- the sets are disjoint (a vertex has one mate)
  have hdisj : ∀ j ∈ Λ, ∀ j' ∈ Λ, j ≠ j' → Disjoint (prescIn P a Q j) (prescIn P a Q j') := by
    intro j _ j' _ hjj
    rw [Finset.disjoint_left]
    intro w h h'
    have e1 := (mem_filter.mp h).2.2
    have e2 := (mem_filter.mp h').2.2
    have := hP _ _ _ e1 e2
    exact hjj (flip_eq_flip_iff.mp (Prod.mk.inj this).2)
  have hT : T.card = ∑ j ∈ Λ, (prescIn P a Q j).card :=
    card_biUnion (fun j hj j' hj' h => hdisj j hj j' hj' h)
  -- the mates of `T`
  set M := Λ.biUnion fun j => (prescIn P a Q j).image (flip j)
  have hTM : Disjoint T M := by
    rw [Finset.disjoint_left]
    intro w hw hwM
    obtain ⟨j, hj, hwj⟩ := mem_biUnion.mp hw
    obtain ⟨j', hj', hw'⟩ := mem_biUnion.mp hwM
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hw'
    have h1 := (mem_filter.mp hwj).2
    have h2 := (mem_filter.mp hv).2
    -- `flip j' v` is paired with `v` and with `flip j (flip j' v)`
    have := hP _ _ _ h2.2.symm h1.2
    have hj : j = j' := by
      by_contra hne
      have e : v = flip j (flip j' v) := (Prod.mk.inj this).2
      have := congrFun e j'
      rw [flip_apply_ne (Ne.symm hne), flip_apply_self] at this
      revert this; cases v j' <;> decide
    subst hj
    have := h1.1; rw [flip_apply_self, h2.1] at this; simp at this
  have hMcard : M.card = T.card := by
    rw [hT]
    rw [card_biUnion]
    · apply sum_congr rfl; intro j _
      exact card_image_of_injective _ (flip_injective j)
    · intro j hj j' hj' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w h h'
      obtain ⟨v, hv, rfl⟩ := mem_image.mp h
      obtain ⟨v', hv', he⟩ := mem_image.mp h'
      have e1 := (mem_filter.mp hv).2.2
      have e2 := (mem_filter.mp hv').2.2
      have := hP _ _ _ e1.symm (he ▸ e2.symm)
      have hv'' : v' = flip j' (flip j v) := by rw [← he, flip_flip]
      have : v = flip j' (flip j v) := (Prod.mk.inj this).2.trans (by rw [hv''])
      have := congrFun this j
      rw [flip_apply_ne hne, flip_apply_self] at this
      revert this; cases v j <;> decide
  have hsub : T ∪ M ⊆ Q := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · obtain ⟨j, -, hj⟩ := mem_biUnion.mp h; exact (mem_filter.mp hj).1
    · obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp h
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hj'
      exact flip_mem_rowOf (by simpa using hj) (mem_filter.mp hv).1
  have hQ : Q.card = 2 ^ Λ.card := by
    rw [card_rowOf, card_compl, Fintype.card_fin]
    congr 1; have := card_le_univ Λ; simp at this; omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hTM, hMcard, hQ] at this
  omega

/-- **Fewer than eight heavy directions** at a row. -/
theorem card_heavy_lt {P : SimpleGraph (ι × Cube m)} (hP : IsMatchingGraph P) (a : ι)
    (Λ : Finset (Fin m)) (ζ : Cube m) (hℓ : 4 ≤ Λ.card) :
    (Λ.filter fun j => 2 ^ (Λ.card - 4) < (prescIn P a (rowOf Λᶜ ζ) j).card).card ≤ 7 := by
  classical
  set H := Λ.filter fun j => 2 ^ (Λ.card - 4) < (prescIn P a (rowOf Λᶜ ζ) j).card
  have hsum := sum_prescIn_le hP a Λ ζ
  have h1 : H.card * (2 ^ (Λ.card - 4) + 1) ≤ ∑ j ∈ Λ, (prescIn P a (rowOf Λᶜ ζ) j).card := by
    calc H.card * (2 ^ (Λ.card - 4) + 1) = ∑ _j ∈ H, (2 ^ (Λ.card - 4) + 1) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ H, (prescIn P a (rowOf Λᶜ ζ) j).card :=
          sum_le_sum fun j hj => (mem_filter.mp hj).2
      _ ≤ ∑ j ∈ Λ, (prescIn P a (rowOf Λᶜ ζ) j).card :=
          sum_le_sum_of_subset (filter_subset _ _)
  have h16 : 2 ^ Λ.card = 16 * 2 ^ (Λ.card - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  by_contra h; push Not at h
  have : 8 * (2 ^ (Λ.card - 4) + 1) ≤ H.card * (2 ^ (Λ.card - 4) + 1) :=
    Nat.mul_le_mul_right _ h
  omega

end X1362
