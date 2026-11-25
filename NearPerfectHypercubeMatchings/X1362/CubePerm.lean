import X1362.T11Light

/-!
# Relabelling and splitting coordinates

Coordinate permutations of `Q_n` are graph isomorphisms that preserve phase
balance. A set `O` of outer coordinates splits `Q_n ≅ Q_{|O|} □ Q_{n-|O|}`
(`splitO`). Changing the outer set is how the coarsening step of
`guarded-pure-deletions.md` l. 18–24 is formalized.
-/

namespace X1362

open SimpleGraph Finset

variable {n n' : ℕ}

/-- Relabelling the coordinates. -/
def cubeEquiv (σ : Fin n ≃ Fin n') : Cube n ≃ Cube n' := Equiv.arrowCongr σ (Equiv.refl Bool)

@[simp] lemma cubeEquiv_apply (σ : Fin n ≃ Fin n') (u : Cube n) (j : Fin n') :
    cubeEquiv σ u j = u (σ.symm j) := rfl

lemma hammingDist_cubeEquiv (σ : Fin n ≃ Fin n') (u v : Cube n) :
    hammingDist (cubeEquiv σ u) (cubeEquiv σ v) = hammingDist u v := by
  classical
  unfold hammingDist
  apply Finset.card_nbij' (fun j => σ.symm j) (fun i => σ i)
  · intro j hj; rw [mem_coe, mem_filter] at hj ⊢; exact ⟨mem_univ _, by simpa using hj.2⟩
  · intro i hi; rw [mem_coe, mem_filter] at hi ⊢; exact ⟨mem_univ _, by simpa using hi.2⟩
  · intro j _; simp
  · intro i _; simp

/-- A coordinate relabelling is a cube isomorphism. -/
def cubePermIso (σ : Fin n ≃ Fin n') : cubeGraph n ≃g cubeGraph n' where
  toEquiv := cubeEquiv σ
  map_rel_iff' := by
    intro u v
    show hammingDist (cubeEquiv σ u) (cubeEquiv σ v) = 1 ↔ hammingDist u v = 1
    rw [hammingDist_cubeEquiv]

lemma parity_cubeEquiv (σ : Fin n ≃ Fin n') (u : Cube n) : parity (cubeEquiv σ u) = parity u := by
  unfold parity
  exact Equiv.sum_comp σ.symm (fun i => if u i then (1 : ZMod 2) else 0)

lemma isEven_cubeEquiv (σ : Fin n ≃ Fin n') (u : Cube n) : IsEven (cubeEquiv σ u) ↔ IsEven u := by
  unfold IsEven; rw [parity_cubeEquiv]

lemma update_cubeEquiv (σ : Fin n ≃ Fin n') (u : Cube n) (j : Fin n') (b : Bool) :
    Function.update (cubeEquiv σ u) j b = cubeEquiv σ (Function.update u (σ.symm j) b) := by
  funext k
  simp only [cubeEquiv_apply]
  by_cases h : k = j
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne]; · rfl
    exact fun e => h (σ.symm.injective e)

lemma inPhase_cubeEquiv (σ : Fin n ≃ Fin n') (u : Cube n) (j : Fin n') (e : Bool) :
    inPhase j e (cubeEquiv σ u) ↔ inPhase (σ.symm j) e u := by
  unfold inPhase outEven
  rw [update_cubeEquiv, isEven_cubeEquiv]

/-- **Phase balance is invariant under relabelling.** -/
theorem phaseBal_map (σ : Fin n ≃ Fin n') {D : Finset (Cube n)} (h : PhaseBal D) :
    PhaseBal (D.map (cubeEquiv σ).toEmbedding) := by
  classical
  obtain ⟨h1, h2⟩ := h
  have hf : ∀ (p : Cube n' → Prop) [DecidablePred p], ((D.map (cubeEquiv σ).toEmbedding).filter p).card =
      (D.filter fun u => p (cubeEquiv σ u)).card := by
    intro p _
    rw [filter_map, card_map]; rfl
  refine ⟨?_, fun j e => ?_⟩
  · rw [hf, hf]; simp_rw [isEven_cubeEquiv]; exact h1
  · rw [hf, hf]; simp_rw [inPhase_cubeEquiv]; exact h2 _ e

/-! ## Splitting by an outer set -/

/-- The complement of `O` has `n - |O|` elements. -/
lemma card_compl_O (O : Finset (Fin n)) : Fintype.card {i // i ∉ O} = n - O.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]

/-- The coordinate equivalence of a split. -/
noncomputable def splitFin (O : Finset (Fin n)) : Fin n ≃ Fin (O.card + (n - O.card)) :=
  (Equiv.sumCompl (fun i => i ∈ O)).symm.trans
    ((Equiv.sumCongr O.equivFin (Fintype.equivFinOfCardEq (card_compl_O O))).trans finSumFinEquiv)

/-- The `i`-th outer coordinate. -/
noncomputable def outO (O : Finset (Fin n)) (i : Fin O.card) : Fin n := (O.equivFin.symm i : Fin n)

/-- The `j`-th inner coordinate. -/
noncomputable def inO (O : Finset (Fin n)) (j : Fin (n - O.card)) : Fin n :=
  ((Fintype.equivFinOfCardEq (card_compl_O O)).symm j : Fin n)

lemma splitFin_symm_castAdd (O : Finset (Fin n)) (i : Fin O.card) :
    (splitFin O).symm (Fin.castAdd (n - O.card) i) = outO O i := by
  simp [splitFin, outO]

lemma splitFin_symm_natAdd (O : Finset (Fin n)) (j : Fin (n - O.card)) :
    (splitFin O).symm (Fin.natAdd O.card j) = inO O j := by
  simp [splitFin, inO]

lemma outO_mem (O : Finset (Fin n)) (i : Fin O.card) : outO O i ∈ O := (O.equivFin.symm i).2

lemma inO_notMem (O : Finset (Fin n)) (j : Fin (n - O.card)) : inO O j ∉ O :=
  ((Fintype.equivFinOfCardEq (card_compl_O O)).symm j).2

lemma outO_injective (O : Finset (Fin n)) : Function.Injective (outO O) := fun a b h =>
  O.equivFin.symm.injective (Subtype.ext h)

lemma outO_surj (O : Finset (Fin n)) {k : Fin n} (hk : k ∈ O) : ∃ i, outO O i = k :=
  ⟨O.equivFin ⟨k, hk⟩, by simp [outO]⟩

/-- **The split** `Q_n ≅ Q_{|O|} □ Q_{n-|O|}`. -/
noncomputable def splitO (O : Finset (Fin n)) : Cube n ≃ Cube O.card × Cube (n - O.card) :=
  (cubeEquiv (splitFin O)).trans boxSplit

lemma splitO_fst (O : Finset (Fin n)) (u : Cube n) (i : Fin O.card) :
    (splitO O u).1 i = u (outO O i) := by
  simp only [splitO, Equiv.trans_apply]
  rw [boxSplit_fst, cubeEquiv_apply, splitFin_symm_castAdd]

lemma splitO_snd (O : Finset (Fin n)) (u : Cube n) (j : Fin (n - O.card)) :
    (splitO O u).2 j = u (inO O j) := by
  simp only [splitO, Equiv.trans_apply]
  rw [boxSplit_snd, cubeEquiv_apply, splitFin_symm_natAdd]

/-- The split as a graph isomorphism. -/
noncomputable def splitIsoO (O : Finset (Fin n)) : cubeGraph n ≃g boxHost O.card (n - O.card) :=
  (cubePermIso (splitFin O)).trans boxIso

lemma splitIsoO_apply (O : Finset (Fin n)) (u : Cube n) : splitIsoO O u = splitO O u := rfl

/-- Two labels lie in the same row of the split iff they agree on `O`. -/
lemma splitO_fst_eq_iff (O : Finset (Fin n)) (u v : Cube n) :
    (splitO O u).1 = (splitO O v).1 ↔ ∀ k ∈ O, u k = v k := by
  constructor
  · intro h k hk
    obtain ⟨i, rfl⟩ := outO_surj O hk
    have := congrFun h i; rwa [splitO_fst, splitO_fst] at this
  · intro h; funext i; rw [splitO_fst, splitO_fst]; exact h _ (outO_mem O i)

/-- Phase balance read through a split. -/
lemma phaseBalBox_splitO (O : Finset (Fin n)) {A : Finset (Cube n)} (h : PhaseBal A) :
    PhaseBalBox (A.map (splitO O).toEmbedding) := by
  unfold PhaseBalBox
  have : (A.map (splitO O).toEmbedding).map boxSplit.symm.toEmbedding =
      A.map (cubeEquiv (splitFin O)).toEmbedding := by
    rw [Finset.map_map]; congr 1; ext u; simp [splitO]
  rw [this]
  exact phaseBal_map _ h

/-- A flip of an outer coordinate is a flip of the row. -/
lemma splitO_flip_out (O : Finset (Fin n)) (u : Cube n) (i : Fin O.card) :
    splitO O (flip (outO O i) u) = (flip i (splitO O u).1, (splitO O u).2) := by
  apply Prod.ext
  · funext i'
    show (splitO O (flip (outO O i) u)).1 i' = flip i (splitO O u).1 i'
    rw [splitO_fst]
    by_cases h : i' = i
    · subst h; rw [flip_apply_self, flip_apply_self, splitO_fst]
    · rw [flip_apply_ne (fun e => h (outO_injective O e)), flip_apply_ne h, splitO_fst]
  · funext j
    show (splitO O (flip (outO O i) u)).2 j = (splitO O u).2 j
    rw [splitO_snd, flip_apply_ne, splitO_snd]
    intro e; exact inO_notMem O j (e ▸ outO_mem O i)

end X1362
