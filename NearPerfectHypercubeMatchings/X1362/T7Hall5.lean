import X1362.T7Hall4

/-!
# Theorem 7, stage H: paying a deficient phase (assembly)

`sparse-signed-completion.md` l. 223–241.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

open Classical in
/-- A sub-selection with exactly `k` rungs. -/
lemma AcyclicSel.trim {P : SimpleGraph (SignedVert H A)} {j : Fin n} {e : Bool}
    {Jm : SimpleGraph (SignedVert H A)} (h : AcyclicSel P j e Jm) {k : ℕ}
    (hk : k ≤ Jm.edgeFinset.card) :
    ∃ Jw, AcyclicSel P j e Jw ∧ Jw.edgeFinset.card = k := by
  obtain ⟨Es, hEs, hcard⟩ := exists_subset_card_eq hk
  set Jw := SimpleGraph.fromEdgeSet (Es : Set (Sym2 (SignedVert H A)))
  have hle : Jw ≤ Jm := by
    intro x y hxy
    rw [fromEdgeSet_adj] at hxy
    have := hEs (mem_coe.mp hxy.1)
    rwa [mem_edgeFinset, mem_edgeSet] at this
  refine ⟨Jw, ⟨hle.trans h.host, fun x y hxy => h.rung x y (hle hxy),
    fun x y z h1 h2 => h.matching x y z (hle h1) (hle h2), h.disj.mono_right hle,
    h.acyclic.anti (sup_le_sup_left hle _)⟩, ?_⟩
  rw [← hcard]
  congr 1
  ext g
  simp only [SimpleGraph.edgeFinset, Set.mem_toFinset]
  constructor
  · intro hg
    have : g ∈ Jw.edgeSet := hg
    rw [edgeSet_fromEdgeSet] at this
    exact mem_coe.mp this.1
  · intro hg
    show g ∈ Jw.edgeSet
    rw [edgeSet_fromEdgeSet]
    refine ⟨mem_coe.mpr hg, ?_⟩
    have := hEs hg
    rw [mem_edgeFinset] at this
    exact Jm.not_isDiag_of_mem_edgeSet this

open Classical in
/-- A graph meets at most twice as many vertices as it has edges. -/
lemma card_endVerts_le (G : SimpleGraph (SignedVert H A)) :
    (endVerts G).card ≤ 2 * G.edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  calc (endVerts G).card = ∑ v ∈ endVerts G, 1 := by simp
    _ ≤ ∑ v ∈ endVerts G, G.degree v := by
        apply sum_le_sum; intro v hv
        obtain ⟨y, hy⟩ := (mem_filter.mp hv).2
        exact (G.degree_pos_iff_exists_adj v).mpr ⟨y, hy⟩
    _ ≤ ∑ v, G.degree v := sum_le_sum_of_subset (subset_univ _)

lemma endVerts_bot : endVerts (⊥ : SimpleGraph (SignedVert H A)) = ∅ := by
  classical
  ext x; simp [endVerts]

lemma endLabels_bot : endLabels (⊥ : SimpleGraph (SignedVert H A)) = ∅ := by
  simp [endLabels, endVerts_bot]

lemma eq_of_proj_eq_of_notMem {x y : SignedVert H A} (h : x.proj = y.proj) (hH : x.proj ∉ H) :
    x = y := by
  rcases x with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases y with ⟨b, hb⟩ | ⟨b, hb⟩
  · simp only [SignedVert.proj] at h; subst h; rfl
  · simp only [SignedVert.proj] at h hH; subst h; exact absurd hb hH
  · simp only [SignedVert.proj] at hH; exact absurd ha hH
  · simp only [SignedVert.proj] at hH; exact absurd ha hH

lemma proj_notMem_A (x : SignedVert H A) (hdisj : Disjoint H A) : x.proj ∉ A := by
  rcases x with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact ha
  · exact fun h => Finset.disjoint_left.mp hdisj ha h

open Classical in
/-- **The witness interfaces pay the demand** (l. 229–241): in the second
projection the witness rungs give `|J|` distinct interfaces of the deficient
base half between nonterminal rows, none in the reduced blocking matching. -/
theorem witness_count {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
    {Jw : SimpleGraph (SignedVert H A)} {e : Bool}
    {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
    (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) (j : Fin S.card) (β : Bool)
    (hJw : AcyclicSel P (baseEquiv S j) e Jw) (he : e = phaseOf β q) :
    Jw.edgeFinset.card ≤ (cSet (termRows H A S dir) (blockedGraph P S q (termRows H A S dir)
      (fun ρ ρ' => ∃ x y, Jw.Adj x y ∧ baseProj S x.proj = ρ ∧ baseProj S y.proj = ρ')) j β).card := by
  set I : Fin n := (baseEquiv S j : Fin n)
  set F := termRows H A S dir
  set Ev := evenHalf S.card j β
  -- rows of witness ends
  have hend : ∀ x y, Jw.Adj x y → x.proj ∈ endLabels Jw :=
    fun x y h => mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, y, h⟩, rfl⟩
  have hpar : ∀ x y, Jw.Adj x y → (IsEven (bufProj S x.proj) ↔ q = true) := fun x y h =>
    hprep.par _ (mem_union_left _ (mem_union_right _ (hend x y h)))
  have hrow_flip : ∀ x y, Jw.Adj x y → baseProj S y.proj = flip j (baseProj S x.proj) := by
    intro x y h
    have hI : I ∈ S := (baseEquiv S j).2
    have hj : (baseEquiv S).symm ⟨I, hI⟩ = j := by simp [I]
    rcases (hJw.rung x y h).1 with h1 | h1
    · rw [h1, flip_baseProj_of_mem hI, hj]
    · rw [h1, flip_baseProj_of_mem hI, hj, flip_flip]
  have hrow_phase : ∀ x y, Jw.Adj x y → InBasePhase j β (baseProj S x.proj) := by
    intro x y h
    have := (hJw.rung x y h).2
    rw [he] at this
    exact (inPhase_iff_inBasePhase S j β q (hpar x y h)).mp this
  have hnotF : ∀ x y, Jw.Adj x y → baseProj S x.proj ∉ F := by
    intro x y h hF
    obtain ⟨t, ht, hteq⟩ := mem_image.mp hF
    have hxE := hend x y h
    have hne : t ≠ x.proj := by
      intro heq
      rcases mem_union.mp ht with h1 | h1
      · exact proj_notMem_A x hyp.disj (heq ▸ h1)
      · obtain ⟨u, hu, hu'⟩ := mem_image.mp h1
        exact (hprep.centers u hu).1 (mem_union_right _ (by rw [hu', heq]; exact hxE))
    exact hne (baseProj_injOn_of_sep hprep.sep (terminals_sub hprep ht)
      (mem_union_left _ (mem_union_right _ hxE)) hteq)
  have hrung : ∀ z w, Jw.Adj z w → w.proj = flip I z.proj := by
    intro z w h
    rcases (hJw.rung z w h).1 with h1 | h1
    · exact h1
    · rw [h1, flip_flip]
  -- each edge has exactly one end in an even row of the half
  have hexists : ∀ x y, Jw.Adj x y → baseProj S x.proj ∈ Ev ∨ baseProj S y.proj ∈ Ev := by
    intro x y h
    rcases hrow_phase x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact mem_filter.mpr ⟨mem_univ _, h1, h2⟩
    · right
      rw [hrow_flip x y h]
      refine mem_filter.mpr ⟨mem_univ _, (isEven_flip _ _).mpr h1, ?_⟩
      rw [flip_apply_self]; cases h3 : baseProj S x.proj j <;> cases β <;> simp_all
  -- the even-side end of an edge
  have hside : ∀ g ∈ Jw.edgeFinset, ∃ z w, Jw.Adj z w ∧ g = s(z, w) ∧
      baseProj S z.proj ∈ Ev := by
    intro g hg
    induction g using Sym2.ind with
    | h x y =>
    have hxy : Jw.Adj x y := (mem_edgeFinset.mp hg)
    rcases hexists x y hxy with h1 | h1
    · exact ⟨x, y, hxy, rfl, h1⟩
    · exact ⟨y, x, hxy.symm, Sym2.eq_swap, h1⟩
  rcases Jw.edgeFinset.eq_empty_or_nonempty with h0 | ⟨g0, hg0⟩
  · rw [h0, card_empty]; exact Nat.zero_le _
  haveI : Nonempty (SignedVert H A) := by
    obtain ⟨z, -, -, -, -⟩ := hside g0 hg0; exact ⟨z⟩
  choose! zf wf hzw hgz hzEv using hside
  -- the map to interfaces
  refine card_le_card_of_injOn (fun g => baseProj S (zf g).proj) ?_ ?_
  · intro g hg
    have hg' := mem_coe.mp hg
    have hadj := hzw g hg'
    have hEv := hzEv g hg'
    obtain ⟨he1, he2⟩ := (mem_filter.mp hEv).2
    rw [mem_coe, mem_cSet]
    refine ⟨he1, he2, hnotF _ _ hadj, ?_, ?_⟩
    · rw [← hrow_flip _ _ hadj]; exact hnotF _ _ hadj.symm
    · rintro ⟨-, -, -, -, hWI, -⟩
      exact hWI ⟨zf g, wf g, hadj, rfl, hrow_flip _ _ hadj⟩
  · intro g₁ hg₁ g₂ hg₂ heq
    have hg₁' := mem_coe.mp hg₁
    have hg₂' := mem_coe.mp hg₂
    have h₁ := hzw g₁ hg₁'
    have h₂ := hzw g₂ hg₂'
    beta_reduce at heq
    -- the even ends have the same label
    have hz : (zf g₁).proj = (zf g₂).proj :=
      baseProj_injOn_of_sep hprep.sep (mem_union_left _ (mem_union_right _ (hend _ _ h₁)))
        (mem_union_left _ (mem_union_right _ (hend _ _ h₂))) heq
    have hw : (wf g₁).proj = (wf g₂).proj := by rw [hrung _ _ h₁, hrung _ _ h₂, hz]
    rw [hgz g₁ hg₁', hgz g₂ hg₂']
    by_cases hH : (zf g₁).proj ∈ H
    · have hwH : (wf g₁).proj ∉ H := by
        intro hwH
        apply hyp.indep _ hH _ hwH
        rw [hrung _ _ h₁]; exact adj_flip I _
      have hw' : wf g₁ = wf g₂ := eq_of_proj_eq_of_notMem hw hwH
      have hz' : zf g₁ = zf g₂ := by
        rw [hw'] at h₁
        exact hJw.matching _ _ _ h₁.symm h₂.symm
      rw [hz', hw']
    · have hz' : zf g₁ = zf g₂ := eq_of_proj_eq_of_notMem hz hH
      have hw' : wf g₁ = wf g₂ := by
        rw [hz'] at h₁
        exact hJw.matching _ _ _ h₁ h₂
      rw [hz', hw']

end X1362
