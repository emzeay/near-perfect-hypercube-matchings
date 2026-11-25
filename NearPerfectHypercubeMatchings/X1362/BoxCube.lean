import X1362.BoxRows

/-!
# The box as a cube

`Q_{d+m} ≅ Q_d □ Q_m`, splitting a label into its first `d` and last `m`
coordinates.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- Splitting a label of `Q_{d+m}`. -/
def boxSplit : Cube (d + m) ≃ Cube d × Cube m :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

lemma boxSplit_fst (x : Cube (d + m)) (i : Fin d) : (boxSplit x).1 i = x (Fin.castAdd m i) := by
  simp [boxSplit, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]

lemma boxSplit_snd (x : Cube (d + m)) (j : Fin m) : (boxSplit x).2 j = x (Fin.natAdd d j) := by
  simp [boxSplit, Equiv.sumArrowEquivProdArrow, Equiv.arrowCongr]

lemma hammingDist_split (x y : Cube (d + m)) :
    hammingDist x y = hammingDist (boxSplit x).1 (boxSplit y).1 +
      hammingDist (boxSplit x).2 (boxSplit y).2 := by
  classical
  unfold hammingDist
  rw [← card_map ⟨Fin.castAdd m, Fin.castAdd_injective d m⟩,
    ← card_map ⟨Fin.natAdd d, Fin.natAdd_injective m d⟩, ← card_union_of_disjoint]
  · congr 1
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_map, Function.Embedding.coeFn_mk,
      boxSplit_fst, boxSplit_snd]
    constructor
    · intro h
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k h
      · intro h'; exact Or.inl ⟨i, h', rfl⟩
      · intro h'; exact Or.inr ⟨j, h', rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
  · rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [mem_map, Function.Embedding.coeFn_mk] at hk hk'
    obtain ⟨i, -, rfl⟩ := hk
    obtain ⟨j, -, he⟩ := hk'
    have := Fin.castAdd_lt m i
    have h2 := congrArg Fin.val he
    simp at h2; omega

/-- **`Q_{d+m} ≅ Q_d □ Q_m`.** -/
def boxIso : cubeGraph (d + m) ≃g boxHost d m where
  toEquiv := boxSplit
  map_rel_iff' := by
    intro x y
    show (cubeGraph d □ cubeGraph m).Adj (boxSplit x) (boxSplit y) ↔ (cubeGraph (d + m)).Adj x y
    rw [boxProd_adj]
    show (hammingDist (boxSplit x).1 (boxSplit y).1 = 1 ∧ (boxSplit x).2 = (boxSplit y).2 ∨
      hammingDist (boxSplit x).2 (boxSplit y).2 = 1 ∧ (boxSplit x).1 = (boxSplit y).1) ↔
      hammingDist x y = 1
    rw [hammingDist_split, ← hammingDist_eq_zero (x := (boxSplit x).2),
      ← hammingDist_eq_zero (x := (boxSplit x).1)]
    omega

/-- **Fink on the box** (Theorem 11, case `a = 0`): every pairing of
`Q_d □ Q_m`, `d + m ≥ 2`, has a companion. -/
theorem box_fink (hFink : FinkPerfectPairing) (h2 : 2 ≤ d + m) (P : SimpleGraph (Cube d × Cube m))
    (hP : IsPairingOn univ P) : ∃ C, IsCompanionOn (boxHost d m) univ P C := by
  classical
  let φ : Cube (d + m) ↪ Cube d × Cube m := boxSplit.toEmbedding
  have hmap : (univ : Finset (Cube (d + m))).map φ = univ := by
    ext p; simp only [mem_map, mem_univ, true_and, iff_true]
    exact ⟨boxSplit.symm p, by simp [φ]⟩
  have hQ : IsPairing (P.comap φ) := by
    intro x
    obtain ⟨y, hy, hyu⟩ := hP.unique (φ x) (mem_univ _)
    refine ⟨boxSplit.symm y, by simpa [φ] using hy, fun z hz => ?_⟩
    have := hyu _ hz
    simp [φ] at this ⊢
    rw [← this]; simp
  obtain ⟨C, hC⟩ := hFink (d + m) h2 _ hQ
  have hC' : IsCompanionOn (cubeGraph (d + m)) univ (P.comap φ) C :=
    ⟨hC.le_host, isPairingOn_univ_iff.mpr hC.perfect, hC.disjoint,
      fun u _ v _ => hC.connected.preconnected u v⟩
  have hL : IsPairingOn ((univ : Finset _).map φ) P := by rw [hmap]; exact hP
  have := companion_map φ (cubeGraph (d + m)) (boxHost d m)
    (fun a b h => (boxIso.map_adj_iff).mpr h) hL hC'
  rw [hmap] at this
  exact ⟨_, this⟩

end X1362
