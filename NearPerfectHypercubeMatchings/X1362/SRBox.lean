import X1362.SurvReady
import X1362.RepairGlue
import X1362.MomentBalance
import X1362.MomentParts

/-!
# The actual forest on the clock box

From the survivor output: the forest `M ⊔ J` of `Q_n` with ends the exposed
labels and end pairing `P_n` is a path forest (`pathData_exposedBy`). Read
through `splitO O` it is the forest of the clock box, and through
`splitO Ob` it gives the pairing and internal labels of the repair box
(**`surv_box`**): the compatibility `hPP`, `hW` of `clockIn_of_repair` and the
parity balance `hbal` of the internal labels, from the exact slab balance.
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ}

lemma isMatchingGraph_spanningCoe {M : (cubeGraph n).Subgraph} (hM : M.IsMatching) :
    IsMatchingGraph M.spanningCoe := by
  intro x y z hy hz
  rw [Subgraph.spanningCoe_adj] at hy hz
  obtain ⟨w, -, hw⟩ := hM (M.edge_vert hy)
  exact (hw y hy).trans (hw z hz).symm

lemma psgn_cubeEquiv {n' : ℕ} (σ : Fin n ≃ Fin n') (u : Cube n) : psgn (cubeEquiv σ u) = psgn u := by
  unfold psgn
  exact Fintype.prod_equiv σ.symm _ _ (fun i => by simp)

lemma psgn_splitO (O : Finset (Fin n)) (u : Cube n) :
    psgn (splitO O u).1 * psgn (splitO O u).2 = psgn u := by
  have h := psgn_boxSplit_symm (splitO O u).1 (splitO O u).2
  rw [Prod.mk.eta] at h
  rw [← h]
  show psgn (boxSplit.symm (boxSplit (cubeEquiv (splitFin O) u))) = psgn u
  rw [Equiv.symm_apply_apply, psgn_cubeEquiv]

lemma psgn_eq_psg (u : Cube n) : psgn u = psg u := by
  unfold psg
  split_ifs with h
  · exact (psgn_eq_one_iff u).mpr h
  · rcases psgn_cases u with h' | h'
    · exact absurd ((psgn_eq_one_iff u).mp h') h
    · exact h'

open Classical in
lemma sum_psg_univ (hn : 1 ≤ n) : ∑ u : Cube n, psg u = 0 := by
  have h := card_even_eq_card_odd hn
  unfold psg
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg, mul_one]
  have : (univ.filter fun u : Cube n => IsEven u).card = (univ.filter fun u : Cube n => ¬ IsEven u).card := by
    convert h using 2
  rw [this]; ring

variable {M : (cubeGraph n).Subgraph} {J : SimpleGraph (Cube n)}

open Classical in
/-- **The actual forest on the clock and repair boxes.** -/
theorem surv_box (hn : 1 ≤ n) (hM : M.IsMatching) (Ob O : Finset (Fin n)) (hOO : Ob ⊆ O)
    (hJ : IsMatchingGraph J) (hJc : J ≤ cubeGraph n) (hJM : ∀ x y, J.Adj x y → ¬ M.spanningCoe.Adj x y)
    (hac : (M.spanningCoe ⊔ J).IsAcyclic) (hcov : ∀ v, (∃ y, M.spanningCoe.Adj v y) ∨ ∃ y, J.Adj v y)
    (j : Fin n)
    (hbal : ∀ s : Bool, ∑ v ∈ univ.filter (fun v : Cube n => v j = s),
      (if v ∈ exposedBy M.spanningCoe J then psg v else 0) = 0) :
    let G := M.spanningCoe ⊔ J
    let Wn := exposedBy M.spanningCoe J
    let Pn := endPairing G Wn
    PathData (G.comap (splitO O).symm) (Pn.comap (splitO O).symm) (Wn.map (splitO O).toEmbedding) ∧
      G.comap (splitO O).symm ≤ boxHost O.card (n - O.card) ∧
      (∀ u v, M.Adj u v → (G.comap (splitO O).symm).Adj (splitO O u) (splitO O v)) ∧
      (∀ p q, (Pn.comap (splitO Ob).symm).Adj (boxOO Ob O p) (boxOO Ob O q) ↔
        (Pn.comap (splitO O).symm).Adj p q) ∧
      (∀ q, q ∈ Wn.map (splitO O).toEmbedding ↔
        boxOO Ob O q ∉ (univ.filter fun u => u ∉ Wn).map (splitO Ob).toEmbedding) ∧
      (∀ k, KeptMom (∅ : Finset (Fin (n - O.card))) k →
        ∑ q ∈ (Wn.map (splitO O).toEmbedding)ᶜ, moment q.1 q.2 k = 0) := by
  intro G Wn Pn
  have hMg := isMatchingGraph_spanningCoe hM
  have hd : Disjoint M.spanningCoe J := by
    rw [disjoint_iff_inf_le]; intro x y ⟨h1, h2⟩; exact hJM x y h2 h1
  have hPD := pathData_exposedBy hMg hJ hd hac hcov
  have hPD' := hPD.comap (splitO O).symm
  have hmapW : Wn.map (splitO O).symm.symm.toEmbedding = Wn.map (splitO O).toEmbedding := by
    simp
  rw [hmapW] at hPD'
  have hGc : G ≤ cubeGraph n := by
    intro x y h
    rcases h with h | h
    · exact (M.adj_sub (by simpa using h))
    · exact hJc h
  have hmemW : ∀ q, q ∈ Wn.map (splitO O).toEmbedding ↔ (splitO O).symm q ∈ Wn := by
    intro q; simp only [mem_map_equiv]
  refine ⟨hPD', ?_, ?_, ?_, ?_, ?_⟩
  · intro p q h
    have := hGc h
    have := ((splitIsoO O).map_adj_iff (v := (splitO O).symm p) (w := (splitO O).symm q)).mpr this
    simpa [splitIsoO_apply] using this
  · intro u v h
    show G.Adj ((splitO O).symm (splitO O u)) ((splitO O).symm (splitO O v))
    simp only [Equiv.symm_apply_apply]
    exact Or.inl (by simpa using h)
  · intro p q
    simp only [comap_adj, boxOO_apply, Equiv.symm_apply_apply]
  · intro q
    rw [hmemW]
    simp only [mem_map, Finset.mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding, boxOO_apply]
    constructor
    · rintro hq ⟨u, hu, he⟩
      have := (splitO Ob).injective he; subst this; exact hu hq
    · intro h; by_contra hq; exact h ⟨_, hq, rfl⟩
  · intro k hk
    rcases hk with rfl | ⟨j', hj', -⟩
    · -- the parity moment: internal labels are balanced
      have hre : ∑ q ∈ (Wn.map (splitO O).toEmbedding)ᶜ, moment q.1 q.2 none =
          ∑ u ∈ Wnᶜ, psg u := by
        symm
        apply Finset.sum_equiv (splitO O)
        · intro u
          simp only [mem_compl, mem_map_equiv, Equiv.symm_apply_apply]
        · intro u _
          simp only [moment]
          rw [psgn_splitO, psgn_eq_psg]
      rw [hre]
      have hall := sum_psg_univ hn
      rw [← sum_add_sum_compl Wn] at hall
      have hW0 : ∑ u ∈ Wn, psg u = 0 := by
        have h0 := hbal false; have h1 := hbal true
        have : ∑ u ∈ Wn, psg u = ∑ v ∈ univ.filter (fun v : Cube n => v j = false),
            (if v ∈ Wn then psg v else 0) + ∑ v ∈ univ.filter (fun v : Cube n => v j = true),
            (if v ∈ Wn then psg v else 0) := by
          rw [sum_ite_mem, sum_ite_mem, ← sum_union]
          · apply sum_congr _ (fun _ _ => rfl)
            ext v; simp only [mem_inter, mem_union, Finset.mem_filter, mem_univ, true_and]
            cases v j <;> simp
          · rw [Finset.disjoint_left]; intro v h1 h2
            simp only [mem_inter, Finset.mem_filter, mem_univ, true_and] at h1 h2
            rw [h1.1] at h2; exact absurd h2.1 (by simp)
        rw [this, h0, h1, add_zero]
      linarith
    · simp at hj'

end X1362
