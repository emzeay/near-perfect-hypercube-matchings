import X1362.CubePerm

/-!
# Coarsening: moving heavy outer axes into the buffer

`guarded-pure-deletions.md` l. 18–24 and `packet-transport.md` l. 170–176.
In cube form, with outer coordinates `O`, the prescribed density of an outer
axis `k` depends only on `P` and `k`: it is `2/2^n` times the number of
`P`-pairs along `k` (`expect_dirDens_split`). The densities sum to at most
`1`, so fewer than `1/η` axes are heavy. Removing them from `O`
(`O' = O \ S`) makes every remaining axis light. Each new row is a union of
`2^{|S|}` old rows (`card_agree_le`).
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

lemma expect_dirDens_eq {d m : ℕ} (P : SimpleGraph (Cube d × Cube m)) (i : Fin d) :
    expect (dirDens P i) = 2 / (2 ^ d * 2 ^ m) * ((presRungs P).filter fun t => t.1 = i).card := by
  classical
  unfold expect dirDens ind
  have hc : ((presRungs P).filter fun t => t.1 = i).card =
      ∑ w : Cube m, ∑ x ∈ univ.filter (fun x : Cube d => x i = false),
        (if w ∈ presCol P x i then (1 : ℕ) else 0) := by
    rw [sum_comm]
    simp_rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter]
    rw [← card_sigma]
    apply card_nbij' (fun t => ⟨t.2.1, t.2.2⟩) (fun p => (i, p.1, p.2))
    · intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨i', x, w⟩ := t
      simp only at ht2; subst ht2
      obtain ⟨h1, h2⟩ := mem_presRungs.mp ht1
      simp [presCol, h1, h2]
    · rintro ⟨x, w⟩ hp
      simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_filter, mem_univ, true_and,
        presCol] at hp
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe]
      exact ⟨mem_presRungs.mpr hp, trivial⟩
    · intro t ht
      obtain ⟨ht1, ht2⟩ := mem_filter.mp (mem_coe.mp ht)
      obtain ⟨i', x, w⟩ := t
      simp only at ht2; subst ht2; rfl
    · intro p _; rfl
  rw [hc]; push_cast
  rw [mul_sum, sum_div]
  apply sum_congr rfl; intro w _
  field_simp

/-- The pairing transported to a split. -/
noncomputable def splitP (O : Finset (Fin n)) (P : SimpleGraph (Cube n)) :
    SimpleGraph (Cube O.card × Cube (n - O.card)) := P.comap (splitO O).symm

open Classical in
/-- The number of `P`-pairs along the axis `k`. -/
noncomputable def axisCount (P : SimpleGraph (Cube n)) (k : Fin n) : ℕ :=
  (univ.filter fun u : Cube n => u k = false ∧ P.Adj u (flip k u)).card

lemma splitO_symm_flip (O : Finset (Fin n)) (x : Cube O.card) (w : Cube (n - O.card)) (i : Fin O.card) :
    (splitO O).symm (flip i x, w) = flip (outO O i) ((splitO O).symm (x, w)) := by
  apply (splitO O).injective
  rw [Equiv.apply_symm_apply, splitO_flip_out, Equiv.apply_symm_apply]

open Classical in
lemma card_presRungs_split (O : Finset (Fin n)) (P : SimpleGraph (Cube n)) (i : Fin O.card) :
    ((presRungs (splitP O P)).filter fun t => t.1 = i).card = axisCount P (outO O i) := by
  classical
  unfold axisCount
  apply card_nbij' (fun t => (splitO O).symm (t.2.1, t.2.2)) (fun u => (i, splitO O u))
  · intro t ht
    obtain ⟨ht1, ht2⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨i', x, w⟩ := t
    simp only at ht2; subst ht2
    obtain ⟨h1, h2⟩ := mem_presRungs.mp ht1
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · have := splitO_fst O ((splitO O).symm (x, w)) i'
      rw [Equiv.apply_symm_apply] at this
      show (splitO O).symm (x, w) (outO O i') = false
      rw [← this]; exact h1
    · rw [← splitO_symm_flip]; exact h2
  · intro u hu
    obtain ⟨-, h1, h2⟩ := mem_filter.mp (mem_coe.mp hu)
    rw [mem_coe, mem_filter]
    refine ⟨mem_presRungs.mpr ⟨show (splitO O u).1 i = false by rw [splitO_fst]; exact h1, ?_⟩, rfl⟩
    show P.Adj ((splitO O).symm (splitO O u)) ((splitO O).symm (flip i (splitO O u).1, (splitO O u).2))
    rw [splitO_symm_flip, Prod.mk.eta, Equiv.symm_apply_apply]; exact h2
  · intro t ht
    obtain ⟨-, ht2⟩ := mem_filter.mp (mem_coe.mp ht)
    obtain ⟨i', x, w⟩ := t
    simp only at ht2; subst ht2
    simp
  · intro u _; simp

/-- **The density of an outer axis does not depend on the split.** -/
theorem expect_dirDens_split (O : Finset (Fin n)) (P : SimpleGraph (Cube n)) (i : Fin O.card) :
    expect (dirDens (splitP O P) i) = 2 / 2 ^ n * axisCount P (outO O i) := by
  rw [expect_dirDens_eq, card_presRungs_split, ← pow_add]
  have : O.card + (n - O.card) = n := by have := card_le_univ O; simp at this; omega
  rw [this]

/-! ## Rows of a coarser split -/

lemma card_agree_insert (A : Finset (Cube n)) (B : Finset (Fin n)) (k : Fin n) (u₀ : Cube n) :
    (A.filter fun u => ∀ i ∈ B, u i = u₀ i).card ≤
      (A.filter fun u => ∀ i ∈ insert k B, u i = u₀ i).card +
        (A.filter fun u => ∀ i ∈ insert k B, u i = flip k u₀ i).card := by
  classical
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro u hu
  obtain ⟨huA, hB⟩ := mem_filter.mp hu
  by_cases hk : u k = u₀ k
  · refine mem_union_left _ (mem_filter.mpr ⟨huA, fun i hi => ?_⟩)
    rcases mem_insert.mp hi with rfl | hi
    · exact hk
    · exact hB i hi
  · refine mem_union_right _ (mem_filter.mpr ⟨huA, fun i hi => ?_⟩)
    rcases mem_insert.mp hi with rfl | hi
    · rw [flip_apply_self]; cases h : u₀ i <;> cases h' : u i <;> simp_all
    · by_cases hik : i = k
      · subst hik; rw [flip_apply_self]; cases h : u₀ i <;> cases h' : u i <;> simp_all
      · rw [flip_apply_ne hik]; exact hB i hi

/-- **Rows of a coarser split.** -/
theorem card_agree_le (A : Finset (Cube n)) {M : ℕ} :
    ∀ (D B : Finset (Fin n)), (∀ u₀ : Cube n, (A.filter fun u => ∀ i ∈ B ∪ D, u i = u₀ i).card ≤ M) →
      ∀ u₀ : Cube n, (A.filter fun u => ∀ i ∈ B, u i = u₀ i).card ≤ 2 ^ D.card * M := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty => intro B h u₀; simpa using h u₀
  | insert k D hk ih =>
    intro B h u₀
    have h' : ∀ u₀ : Cube n, (A.filter fun u => ∀ i ∈ insert k B ∪ D, u i = u₀ i).card ≤ M := by
      intro v; have := h v
      rwa [show insert k B ∪ D = B ∪ insert k D by ext x; simp only [mem_union, mem_insert]; tauto]
    have h1 := ih (insert k B) h' u₀
    have h2 := ih (insert k B) h' (flip k u₀)
    have h3 := card_agree_insert A B k u₀
    rw [card_insert_of_notMem hk, pow_succ]
    calc (A.filter fun u => ∀ i ∈ B, u i = u₀ i).card ≤ 2 ^ D.card * M + 2 ^ D.card * M := by omega
      _ = 2 ^ D.card * 2 * M := by ring

end X1362
