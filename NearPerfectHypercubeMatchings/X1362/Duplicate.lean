import X1362.Contraction

/-!
# Duplicating the holes of a maximal matching, and contracting back

Formalizes `main-proof.md`, lines 10–26, for an arbitrary finite simple graph
`G` (specialized to the cube in `X1362.SmallHole`).

* `holes M` – the uncovered set of a matching `M` (`main-proof.md` l. 11–13).
* `IsMaximalMatching` – inclusion-maximal matching; its holes are independent
  (`IsMaximalMatching.holes_indep`, `main-proof.md` l. 13).
* `signedHost G H A` – the signed host of `sparse-signed-completion.md`
  l. 9–11: duplicate every label of `H` (the copy has the same surviving
  neighbours), delete `A`.
* `dupHost M`, `dupPairing M` – the duplicated host with no deletions and the
  pairing "twin pairs together with `M`" (`main-proof.md` l. 16–19).
* `duplicate_and_contract` – the projection lemma (`main-proof.md` l. 22–26).
-/

namespace X1362

open SimpleGraph

variable {V : Type*}

section Holes

variable {G : SimpleGraph V}

/-- The uncovered vertices (holes) of a subgraph `M`. -/
noncomputable def holes [Fintype V] (M : G.Subgraph) : Finset V := by
  classical exact Finset.univ.filter (· ∉ M.verts)

@[simp] lemma mem_holes [Fintype V] {M : G.Subgraph} {v : V} : v ∈ holes M ↔ v ∉ M.verts := by
  classical simp [holes]

/-- An inclusion-maximal matching of `G`. -/
def IsMaximalMatching (M : G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ M' : G.Subgraph, M'.IsMatching → M ≤ M' → M' = M

/-- The holes of an inclusion-maximal matching are independent: any edge
between two holes could be added to the matching. -/
lemma IsMaximalMatching.indep {M : G.Subgraph} (hM : IsMaximalMatching M) {u v : V}
    (hu : u ∉ M.verts) (hv : v ∉ M.verts) : ¬ G.Adj u v := by
  intro huv
  set N := M ⊔ G.subgraphOfAdj huv with hN
  have hNm : N.IsMatching := by
    intro w hw
    rcases hw with hw | hw
    · obtain ⟨z, hz, hzu⟩ := hM.1 hw
      refine ⟨z, Or.inl hz, ?_⟩
      rintro z' (hz' | hz')
      · exact hzu z' hz'
      · exfalso
        rw [subgraphOfAdj_adj] at hz'
        rcases Sym2.eq_iff.mp hz' with h | h
        · exact hu (h.1 ▸ hw)
        · exact hv (h.2 ▸ hw)
    · simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      have hne : u ≠ v := huv.ne
      rcases hw with hw | hw <;> subst hw
      · refine ⟨v, Or.inr (by simp), ?_⟩
        rintro z (hz | hz)
        · exact absurd (M.edge_vert hz) hu
        · rw [subgraphOfAdj_adj] at hz
          rcases Sym2.eq_iff.mp hz with h | h
          · exact h.2.symm
          · exact absurd h.2.symm hne
      · refine ⟨u, Or.inr (by simp [Sym2.eq_swap]), ?_⟩
        rintro z (hz | hz)
        · exact absurd (M.edge_vert hz) hv
        · rw [subgraphOfAdj_adj] at hz
          rcases Sym2.eq_iff.mp hz with h | h
          · exact absurd h.1 hne
          · exact h.1.symm
  have hle : M ≤ N := le_sup_left
  have heq := hM.2 N hNm hle
  have : u ∈ N.verts := Or.inr (by simp)
  rw [heq] at this
  exact hu this

lemma IsMaximalMatching.holes_indep [Fintype V] {M : G.Subgraph} (hM : IsMaximalMatching M) :
    ∀ u ∈ holes M, ∀ v ∈ holes M, ¬ G.Adj u v := by
  intro u hu v hv
  exact hM.indep (mem_holes.mp hu) (mem_holes.mp hv)

end Holes

section SignedHost

/-- Vertices of the signed host: the surviving original labels, plus one new
copy of each label of `H`. -/
abbrev SignedVert (H A : Finset V) := {v // v ∉ A} ⊕ {v // v ∈ H}

/-- The label (original vertex) of a signed-host vertex. -/
def SignedVert.proj {H A : Finset V} : SignedVert H A → V
  | Sum.inl v => v.1
  | Sum.inr v => v.1

/-- The signed host (`sparse-signed-completion.md` l. 9–11): delete `A`, and
duplicate each label of `H`, the copy having the same surviving neighbours.
Two host vertices are adjacent iff their labels are adjacent in `G`. -/
def signedHost (G : SimpleGraph V) (H A : Finset V) : SimpleGraph (SignedVert H A) :=
  G.comap SignedVert.proj

end SignedHost

section Duplicate

variable [Fintype V] {G : SimpleGraph V}

/-- The duplicated host of a matching: duplicate each hole, delete nothing. -/
noncomputable def dupHost (G : SimpleGraph V) (M : G.Subgraph) :
    SimpleGraph (SignedVert (holes M) ∅) :=
  signedHost G (holes M) ∅

/-- The prescribed pairing: the two copies of each hole, together with `M` on
the covered vertices. -/
def dupPairing (M : G.Subgraph) : SimpleGraph (SignedVert (holes M) ∅) where
  Adj x y := (x ≠ y ∧ x.proj = y.proj) ∨ M.Adj x.proj y.proj
  symm := ⟨fun _ _ h => h.elim (fun h => Or.inl ⟨h.1.symm, h.2.symm⟩) (fun h => Or.inr h.symm)⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.1 rfl) (fun h => h.ne rfl)⟩

/-- The original copy of a label. -/
def orig {H : Finset V} (v : V) : SignedVert H ∅ := Sum.inl ⟨v, Finset.notMem_empty v⟩

omit [Fintype V] in
@[simp] lemma proj_orig {H : Finset V} (v : V) : (orig v : SignedVert H ∅).proj = v := rfl

/-- The fibre of a covered label is its original copy only. -/
lemma eq_orig_of_covered {M : G.Subgraph} {x : SignedVert (holes M) ∅}
    (hx : x.proj ∈ M.verts) : x = orig x.proj := by
  rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
  · rfl
  · exact absurd hx (mem_holes.mp hv)

omit [Fintype V] in
/-- The fibre of any label has at most the original and the copy. -/
lemma fibre_cases {H : Finset V} (x : SignedVert H ∅) :
    x = orig x.proj ∨ ∃ h : x.proj ∈ H, x = Sum.inr ⟨x.proj, h⟩ := by
  rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hv, rfl⟩

lemma dupPairing_isPairing {M : G.Subgraph} (hM : M.IsMatching) :
    IsPairing (dupPairing M) := by
  intro x
  by_cases hc : x.proj ∈ M.verts
  · -- covered: partner is the original copy of the `M`-mate
    obtain ⟨w, hw, hwu⟩ := hM hc
    refine ⟨orig w, Or.inr hw, ?_⟩
    rintro y (⟨hne, heq⟩ | hy)
    · exfalso
      have hy : y.proj ∈ M.verts := heq ▸ hc
      exact hne ((eq_orig_of_covered hc).trans ((congrArg orig heq).trans
        (eq_orig_of_covered hy).symm))
    · have := hwu _ hy
      have hy' : y.proj ∈ M.verts := this ▸ M.edge_vert hw.symm
      rw [eq_orig_of_covered hy', this]
  · -- hole: partner is the twin
    have hh : x.proj ∈ holes M := mem_holes.mpr hc
    let t : SignedVert (holes M) ∅ :=
      match x with
      | Sum.inl v => Sum.inr ⟨v.1, hh⟩
      | Sum.inr v => orig v.1
    have ht : t ≠ x ∧ t.proj = x.proj := by
      rcases x with v | v <;> simp [t, SignedVert.proj, orig]
    refine ⟨t, Or.inl ⟨ht.1.symm, ht.2.symm⟩, ?_⟩
    rintro y (⟨hne, heq⟩ | hy)
    · rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> rcases y with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
        simp_all [SignedVert.proj, t, orig]
    · exact absurd (M.edge_vert hy) hc

/-- **Projection lemma (duplicate and contract), graph-generic form.**
Let `M` be a matching of `G` whose holes are independent.  If the pairing
"twin pairs ∪ `M`" has a companion in the duplicated host, contracting the
twin pairs gives a Hamiltonian cycle of `G` containing every edge of `M`. -/
theorem duplicate_and_contract_of_indep [DecidableEq V] (M : G.Subgraph) (hM : M.IsMatching)
    (hind : ∀ u ∈ holes M, ∀ v ∈ holes M, ¬ G.Adj u v)
    (F : SimpleGraph (SignedVert (holes M) ∅)) (hF : IsCompanion (dupHost G M) (dupPairing M) F) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges := by
  have hP := dupPairing_isPairing hM
  -- a vertex with a twin lies over a hole
  have twin_hole : ∀ x : SignedVert (holes M) ∅, (∃ x', x' ≠ x ∧ x'.proj = x.proj) →
      x.proj ∈ holes M := by
    rintro x ⟨x', hne, heq⟩
    rw [mem_holes]
    intro hc
    exact hne ((eq_orig_of_covered (heq ▸ hc : x'.proj ∈ M.verts)).trans
      (by rw [heq]; exact (eq_orig_of_covered hc).symm))
  have hyp : ContractionHyp G SignedVert.proj (dupPairing M) F :=
    { surj := fun v => ⟨orig v, rfl⟩
      pairing := hP
      companion_perfect := hF.perfect
      disjoint := hF.disjoint
      connected := hF.connected
      twin_paired := fun x y hne heq => Or.inl ⟨hne, heq⟩
      companion_phys := fun x y hxy => hF.le_host hxy
      pair_phys := by
        rintro x y (⟨-, heq⟩ | hM') hne
        · exact absurd heq hne
        · exact M.adj_sub hM'
      separated := fun x y hxy hx hy =>
        hind _ (twin_hole x hx) _ (twin_hole y hy) (hF.le_host hxy) }
  obtain ⟨a, p, hp, -, hM'⟩ := hyp.exists_hamiltonianCycle
  refine ⟨a, p, hp, fun u v huv => ?_⟩
  exact hM' (orig u) (orig v) (Or.inr huv) huv.ne

/-- **Projection lemma for a maximal matching.**  For an inclusion-maximal
matching the holes are independent, so the hypothesis of
`duplicate_and_contract_of_indep` holds automatically. -/
theorem duplicate_and_contract [DecidableEq V] (M : G.Subgraph) (hM : IsMaximalMatching M)
    (F : SimpleGraph (SignedVert (holes M) ∅)) (hF : IsCompanion (dupHost G M) (dupPairing M) F) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges :=
  duplicate_and_contract_of_indep M hM.1 hM.holes_indep F hF

end Duplicate

end X1362
