import X1362.GluingT

/-!
# Connecting two components of the block quotient

`guarded-pure-deletions.md` l. 151–175. Take two cells `a, b` in different
components of the crossing graph, and outer rungs `u_k v_k` (`u_k ∈ a`,
`v_k ∈ b`). Assume no pair of `P` joins two of their ends, and no end lies
on a protected pair (a crossing pair of a spanning forest of the quotient).
Suppress the rungs. The new pairs join the two old components through the
outside mates, and the protected pairs preserve each old component.
-/

namespace X1362

open SimpleGraph Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- The shrunken cells after suppressing `J`. -/
noncomputable def shrunk (cell : ι → Finset V) (J : SimpleGraph V) (W : Finset V) (i : ι) :
    Finset V := cell i ∩ unmatchedBy J W

/-- **The connection step.** -/
theorem connect_step {cell : ι → Finset V} {I : Finset ι} {P J : SimpleGraph V}
    {host : SimpleGraph V} (hS : SuppData host (I.biUnion cell) P J)
    (hdisj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    {a b : I} (hab : ¬ (crossGraph P cell I).Reachable a b)
    {u v : V} (huv : J.Adj u v) (hu : u ∈ cell a.1) (hv : v ∈ cell b.1)
    -- the mates of `u` and `v` are not matched by `J`
    (hmu : ∀ x, P.Adj u x → ¬ ∃ y, J.Adj x y) (hmv : ∀ x, P.Adj v x → ¬ ∃ y, J.Adj x y)
    (Rep : SimpleGraph V) (hRepP : Rep ≤ P) (hRepJ : ∀ x y, Rep.Adj x y → ¬ ∃ z, J.Adj x z)
    (hRep : ∀ c c' : I, (crossGraph P cell I).Reachable c c' → (crossGraph Rep cell I).Reachable c c') :
    (∀ c c' : I, (crossGraph P cell I).Reachable c c' →
      (crossGraph (suppressed (I.biUnion cell) P J) (shrunk cell J (I.biUnion cell)) I).Reachable c c') ∧
    (crossGraph (suppressed (I.biUnion cell) P J) (shrunk cell J (I.biUnion cell)) I).Reachable a b := by
  classical
  set W := I.biUnion cell
  set K := crossGraph P cell I
  set K' := crossGraph (suppressed W P J) (shrunk cell J W) I
  -- protected pairs survive
  have hrep : ∀ c c' : I, (crossGraph Rep cell I).Adj c c' → K'.Adj c c' := by
    rintro c c' ⟨hne, x, hx, y, hy, hxy⟩
    have hxyP := hRepP hxy
    have hxW : x ∈ W := hS.pairing.supp _ _ hxyP
    have hyW : y ∈ W := hS.pairing.mem_right hxyP
    have hxu : x ∈ unmatchedBy J W := mem_unmatchedBy.mpr ⟨hxW, hRepJ x y hxy⟩
    have hyu : y ∈ unmatchedBy J W := mem_unmatchedBy.mpr ⟨hyW, hRepJ y x hxy.symm⟩
    exact ⟨hne, x, mem_inter.mpr ⟨hx, hxu⟩, y, mem_inter.mpr ⟨hy, hyu⟩,
      ⟨hxu, hyu, hxyP.ne, Adj.reachable (Or.inl hxyP)⟩⟩
  have hkeep : ∀ c c' : I, K.Reachable c c' → K'.Reachable c c' := by
    intro c c' h
    obtain ⟨p⟩ := hRep c c' h
    clear h
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (Adj.reachable (hrep _ _ hadj)).trans ih
  refine ⟨hkeep, ?_⟩
  -- the new pair between the outside mates
  have huW : u ∈ W := hS.jW _ _ huv
  have hvW : v ∈ W := hS.jW _ _ huv.symm
  obtain ⟨x, hux⟩ := hS.pairing.exists huW
  obtain ⟨y, hvy⟩ := hS.pairing.exists hvW
  have hxW : x ∈ W := hS.pairing.mem_right hux
  have hyW : y ∈ W := hS.pairing.mem_right hvy
  have hxu : x ∈ unmatchedBy J W := mem_unmatchedBy.mpr ⟨hxW, hmu x hux⟩
  have hyu : y ∈ unmatchedBy J W := mem_unmatchedBy.mpr ⟨hyW, hmv y hvy⟩
  obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hxW
  obtain ⟨d, hd, hyd⟩ := mem_biUnion.mp hyW
  -- `c` lies with `a`, `d` with `b`
  have hac : K.Reachable a ⟨c, hc⟩ := by
    by_cases h : a.1 = c
    · have : a = ⟨c, hc⟩ := Subtype.ext h
      rw [this]
    · exact Adj.reachable ⟨fun e => h (congrArg Subtype.val e), u, hu, x, hxc, hux⟩
  have hbd : K.Reachable b ⟨d, hd⟩ := by
    by_cases h : b.1 = d
    · have : b = ⟨d, hd⟩ := Subtype.ext h
      rw [this]
    · exact Adj.reachable ⟨fun e => h (congrArg Subtype.val e), v, hv, y, hyd, hvy⟩
  have hcd : (⟨c, hc⟩ : I) ≠ ⟨d, hd⟩ := by
    intro h
    apply hab
    exact hac.trans (h ▸ hbd.symm)
  have hxy : x ≠ y := by
    intro h; subst h
    apply hcd
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj c d hne) hxc hyd
  have hreach : (P ⊔ J).Reachable x y :=
    (Adj.reachable (Or.inl hux.symm)).trans ((Adj.reachable (Or.inr huv)).trans
      (Adj.reachable (Or.inl hvy)))
  have hK' : K'.Adj ⟨c, hc⟩ ⟨d, hd⟩ :=
    ⟨hcd, x, mem_inter.mpr ⟨hxc, hxu⟩, y, mem_inter.mpr ⟨hyd, hyu⟩, ⟨hxu, hyu, hxy, hreach⟩⟩
  exact (hkeep _ _ hac).trans ((Adj.reachable hK').trans (hkeep _ _ hbd).symm)

/-- **A protected spanning forest** of the block quotient: one representative
pair per direction of each forest edge. Reachability is preserved, and there
are fewer than `2|I|` representatives. -/
theorem protected_forest (P : SimpleGraph V) (cell : ι → Finset V) (I : Finset ι) :
    ∃ Rep : SimpleGraph V, Rep ≤ P ∧
      (∀ c c' : I, (crossGraph P cell I).Reachable c c' → (crossGraph Rep cell I).Reachable c c') ∧
      Rep.edgeSet.ncard ≤ 2 * I.card := by
  classical
  set K := crossGraph P cell I
  rcases isEmpty_or_nonempty V with hV | hV
  · refine ⟨⊥, bot_le, fun c c' h => ?_, by simp⟩
    obtain ⟨p⟩ := h
    cases p with
    | nil => rfl
    | cons hadj _ => obtain ⟨-, x, -, -⟩ := hadj; exact isEmptyElim x
  obtain ⟨F, hFK, hFac, hFr⟩ := K.exists_isAcyclic_reachable_eq_le
  have hrep : ∀ c c' : I, F.Adj c c' → ∃ x ∈ cell c.1, ∃ y ∈ cell c'.1, P.Adj x y :=
    fun c c' h => (hFK h).2
  choose! rx hrx ry hry hrxy using hrep
  let Rep : SimpleGraph V :=
    { Adj := fun x y => x ≠ y ∧ ∃ c c' : I, F.Adj c c' ∧
        ((x = rx c c' ∧ y = ry c c') ∨ (y = rx c c' ∧ x = ry c c'))
      symm := ⟨fun x y ⟨hne, c, c', h, h'⟩ => ⟨hne.symm, c, c', h, h'.symm⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  refine ⟨Rep, ?_, ?_, ?_⟩
  · rintro x y ⟨-, c, c', h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hrxy c c' h
    · exact (hrxy c c' h).symm
  · intro c c' hcc
    rw [← hFr] at hcc
    obtain ⟨p⟩ := hcc
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      refine (Adj.reachable ?_).trans ih
      exact ⟨hadj.ne, _, hrx _ _ hadj, _, hry _ _ hadj, ⟨(hrxy _ _ hadj).ne, _, _, hadj,
        Or.inl ⟨rfl, rfl⟩⟩⟩
  · -- at most two representatives per forest edge
    have hsub : Rep.edgeSet ⊆ (↑((univ.filter fun p : I × I => F.Adj p.1 p.2).image
        fun p => s(rx p.1 p.2, ry p.1 p.2)) : Set (Sym2 V)) := by
      intro e he
      induction e using Sym2.ind with
      | h x y =>
      obtain ⟨-, c, c', h, hxy⟩ := (mem_edgeSet _).mp he
      refine mem_coe.mpr (mem_image.mpr ⟨(c, c'), mem_filter.mpr ⟨mem_univ _, h⟩, ?_⟩)
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Sym2.eq_swap
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    refine h1.trans (card_image_le.trans ?_)
    -- ordered adjacent pairs of a forest
    have hdeg : (univ.filter fun p : I × I => F.Adj p.1 p.2).card = 2 * F.edgeFinset.card := by
      rw [← sum_degrees_eq_twice_card_edges]
      have heq : (univ.filter fun p : I × I => F.Adj p.1 p.2) =
          ((univ : Finset I).sigma (fun c => univ.filter (F.Adj c))).map
            (Equiv.sigmaEquivProd I I).toEmbedding := by
        ext ⟨c, c'⟩; simp
      rw [heq, card_map, card_sigma]
      apply sum_congr rfl; intro c _
      rw [← card_neighborFinset_eq_degree]; congr 1; ext c'; simp
    rw [hdeg]
    rcases isEmpty_or_nonempty I with hI | hI
    · have : F.edgeFinset = ∅ := by
        ext e; induction e using Sym2.ind with | h x y => exact isEmptyElim x
      rw [this]; simp
    · have := hFac.ncard_edgeSet_add_one_le_card
      rw [Nat.card_eq_fintype_card, Fintype.card_coe] at this
      have he : F.edgeFinset.card = F.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, coe_edgeFinset]
      omega

/-- **A boundary interface** (l. 151–153): if every block contains a row of a
connected row graph and the block quotient is disconnected, some edge of the
row graph joins rows whose blocks lie in different components. -/
theorem exists_boundary {R : Type*} (Tr : SimpleGraph R) (hTr : Tr.Connected) {I : Finset ι}
    (K : SimpleGraph I) (blk : R → I) (hsurj : ∀ c : I, ∃ x, blk x = c) (hK : ¬ K.Connected)
    (hne : I.Nonempty) :
    ∃ x y, Tr.Adj x y ∧ ¬ K.Reachable (blk x) (blk y) := by
  by_contra h
  push Not at h
  apply hK
  haveI : Nonempty I := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  refine ⟨fun c c' => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj c
  obtain ⟨y, rfl⟩ := hsurj c'
  obtain ⟨p⟩ := hTr.preconnected x y
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

end X1362
