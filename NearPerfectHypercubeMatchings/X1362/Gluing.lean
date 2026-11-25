import X1362.GluingPairs

/-!
# Lemma 4 (guarded gluing)

`signed-cell-preliminaries.md` l. 169–231.

Cells are `cell i` for `i : ι`.  Each cell carries a finite family `forb i`
of forbidden edge sets (for a punctured cube: its intact half-layers) and the
hypothesis `good`: a pairing of the cell that contains no forbidden set
entirely has a companion in the host.  Pairing-Hamiltonian cells have
`forb i = ∅`.  This abstracts the two cell types of Lemma 4; the
punctured-cube case is supplied by the Fink–Mütze two-fault theorem
(`X1362.FinkMutzeTwoFault`).
-/

namespace X1362

open SimpleGraph Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Host edges internal to individual cells. -/
def cellHost (G : SimpleGraph V) (cell : ι → Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ i, u ∈ cell i ∧ v ∈ cell i
  symm := ⟨fun _ _ ⟨h, i, hu, hv⟩ => ⟨h.symm, i, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The crossing graph on the active cells `I`: adjacency by crossing pairs. -/
def crossGraph (P : SimpleGraph V) (cell : ι → Finset V) (I : Finset ι) : SimpleGraph I where
  Adj a b := a ≠ b ∧ ∃ u ∈ cell a.1, ∃ v ∈ cell b.1, P.Adj u v
  symm := ⟨fun _ _ ⟨h, u, hu, v, hv, huv⟩ => ⟨h.symm, v, hv, u, hu, huv.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Fixed data of Lemma 4. -/
structure GluingSetup (G : SimpleGraph V) (cell : ι → Finset V)
    (forb : ι → Finset (Finset (Sym2 V))) (s : ℕ) : Prop where
  disj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  even : ∀ i, Even (cell i).card
  forb_card : ∀ i, (forb i).card ≤ s
  good : ∀ i (L : SimpleGraph V), IsPairingOn (cell i) L →
    (∀ H ∈ forb i, ∃ e ∈ H, e ∉ L.edgeSet) → ∃ F, IsCompanionOn G (cell i) L F

/-- Guards: designated edges `Γ i H ⊆ H` inside cell `i`, with pairwise
disjoint endpoints in each cell (l. 171–172). -/
structure GuardFamily (cell : ι → Finset V) (forb : ι → Finset (Finset (Sym2 V)))
    (Γ : ι → Finset (Sym2 V) → Finset (Sym2 V)) : Prop where
  sub : ∀ i, ∀ H ∈ forb i, Γ i H ⊆ H
  mem : ∀ i, ∀ H ∈ forb i, ∀ g ∈ Γ i H, ∀ x ∈ g, x ∈ cell i
  disj : ∀ i, ∀ H₁ ∈ forb i, ∀ H₂ ∈ forb i, ∀ g₁ ∈ Γ i H₁, ∀ g₂ ∈ Γ i H₂,
    (H₁ ≠ H₂ ∨ g₁ ≠ g₂) → ∀ x ∈ g₁, x ∉ g₂

/-- At least `t` guards of every forbidden set of every active cell are still
missing from the current pairing. -/
def GuardInv (forb : ι → Finset (Finset (Sym2 V))) (Γ : ι → Finset (Sym2 V) → Finset (Sym2 V))
    (I : Finset ι) (P : SimpleGraph V) (t : ℕ) : Prop := by
  classical exact ∀ i ∈ I, ∀ H ∈ forb i, t ≤ ((Γ i H).filter fun g => g ∉ P.edgeSet).card

/-! ## Leaves of the crossing graph -/

/-- A leaf whose removal keeps the crossing graph connected (Mathlib's
non-cut-vertex lemma). -/
lemma exists_leaf (P : SimpleGraph V) (cell : ι → Finset V) (I : Finset ι) (hI : 2 ≤ I.card)
    (hc : (crossGraph P cell I).Connected) :
    ∃ c ∈ I, (crossGraph P cell (I.erase c)).Connected := by
  have : Nontrivial I := by
    rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; omega
  obtain ⟨v, hv⟩ := hc.exists_connected_induce_compl_singleton_of_finite_nontrivial
  refine ⟨v.1, v.2, ?_⟩
  let e : ((crossGraph P cell I).induce ({v}ᶜ : Set I)) ≃g crossGraph P cell (I.erase v.1) :=
    { toFun := fun a => ⟨a.1.1, mem_erase.mpr ⟨fun h => a.2 (Subtype.ext h), a.1.2⟩⟩
      invFun := fun a => ⟨⟨a.1, (mem_erase.mp a.2).2⟩, fun h => (mem_erase.mp a.2).1
        (congrArg Subtype.val h)⟩
      left_inv := fun a => rfl
      right_inv := fun a => rfl
      map_rel_iff' := by
        intro a b
        simp only [crossGraph, comap_adj, Function.Embedding.coe_subtype, Equiv.coe_fn_mk, ne_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun h => h1 ?_, h2⟩
          ext; exact congrArg (fun x : I => x.1) h
        · rintro ⟨h1, h2⟩
          refine ⟨fun h => h1 ?_, h2⟩
          apply Subtype.ext
          exact congrArg (fun x : (I.erase v.1) => x.1) h }
  exact e.connected_iff.mp hv

/-- A cell of a connected crossing graph with at least two cells has a
crossing pair. -/
lemma exists_cross (P : SimpleGraph V) (cell : ι → Finset V) (I : Finset ι) (hI : 2 ≤ I.card)
    (hconn : (crossGraph P cell I).Connected) {c : ι} (hcI : c ∈ I) :
    ∃ d ∈ I, d ≠ c ∧ ∃ u ∈ cell c, ∃ v ∈ cell d, P.Adj u v := by
  obtain ⟨w, hw, hwc⟩ := exists_mem_ne (by omega : 1 < I.card) c
  obtain ⟨p⟩ := hconn.preconnected ⟨c, hcI⟩ ⟨w, hw⟩
  cases p with
  | nil => exact absurd rfl hwc
  | cons h _ => exact ⟨_, (Subtype.property _), fun e => h.1 (Subtype.ext e.symm), h.2⟩

/-! ## The restricted pairing and the ports -/

section Ports

variable {W C : Finset V} {P : SimpleGraph V}

omit [Fintype ι] [DecidableEq ι] in
lemma restrict_isPairing (hP : IsPairingOn W P) (hCW : C ⊆ W) :
    IsPairingOn (C \ ports P C) (restrictPairs P C) := by
  constructor
  · rintro x y ⟨hxy, hx, hy⟩
    refine mem_sdiff.mpr ⟨hx, fun hp => ?_⟩
    obtain ⟨-, u, hu, huC⟩ := mem_ports.mp hp
    exact huC (hP.eq hxy hu ▸ hy)
  · intro x hx
    obtain ⟨hxC, hxB⟩ := mem_sdiff.mp hx
    obtain ⟨m, hm⟩ := hP.exists (hCW hxC)
    have hmC : m ∈ C := by
      by_contra h; exact hxB (mem_ports.mpr ⟨hxC, m, hm, h⟩)
    exact ⟨m, ⟨hm, hxC, hmC⟩, fun y hy => hP.eq hy.1 hm⟩

omit [Fintype ι] [DecidableEq ι] in
lemma ports_sub : ports P C ⊆ C := fun _ h => (mem_ports.mp h).1

omit [Fintype ι] [DecidableEq ι] in
lemma ports_even (hP : IsPairingOn W P) (hCW : C ⊆ W) (hC : Even C.card) :
    Even (ports P C).card := by
  have h1 := (restrict_isPairing hP hCW).even_card
  have h2 := card_sdiff_of_subset (ports_sub (P := P) (C := C))
  have h3 := card_le_card (ports_sub (P := P) (C := C))
  rcases h1 with ⟨a, ha⟩; rcases hC with ⟨b, hb⟩
  exact ⟨b - a, by omega⟩

end Ports

omit [Fintype ι] in
lemma biUnion_erase_eq (cell : ι → Finset V) (hdisj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (I : Finset ι) (c : ι) :
    (I.erase c).biUnion cell = I.biUnion cell \ cell c := by
  ext x
  simp only [mem_biUnion, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨i, ⟨hic, hi⟩, hx⟩
    exact ⟨⟨i, hi, hx⟩, fun hxc => Finset.disjoint_left.mp (hdisj i c hic) hx hxc⟩
  · rintro ⟨⟨i, hi, hx⟩, hxc⟩
    exact ⟨i, ⟨fun h => hxc (h ▸ hx), hi⟩, hx⟩

omit [Fintype V] [DecidableEq V] in
lemma sym2_map_injOn {W : Finset V} {m : V → V} (hinj : ∀ x ∈ W, ∀ y ∈ W, m x = m y → x = y)
    {e₁ e₂ : Sym2 V} (h₁ : ∀ x ∈ e₁, x ∈ W) (h₂ : ∀ x ∈ e₂, x ∈ W)
    (heq : Sym2.map m e₁ = Sym2.map m e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | h a b =>
  induction e₂ using Sym2.ind with
  | h c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq
  have ha := h₁ a (Sym2.mem_mk_left a b); have hb := h₁ b (Sym2.mem_mk_right a b)
  have hc := h₂ c (Sym2.mem_mk_left c d); have hd := h₂ d (Sym2.mem_mk_right c d)
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hinj a ha c hc h1, hinj b hb d hd h2]
  · rw [hinj a ha d hd h1, hinj b hb c hc h2, Sym2.eq_swap]

section Main

variable {G : SimpleGraph V} {cell : ι → Finset V} {forb : ι → Finset (Finset (Sym2 V))} {s : ℕ}
  {Γ : ι → Finset (Sym2 V) → Finset (Sym2 V)}

omit [Fintype ι] [DecidableEq ι] in
lemma le_cellHost_of_companion {i : ι} {L F : SimpleGraph V}
    (hF : IsCompanionOn G (cell i) L F) : F ≤ cellHost G cell :=
  fun _ _ h => ⟨hF.le h, i, hF.pairing.supp _ _ h, hF.pairing.mem_right h⟩

/-- All guards of the active cells `I`. -/
def allGuards (forb : ι → Finset (Finset (Sym2 V))) (Γ : ι → Finset (Sym2 V) → Finset (Sym2 V))
    (I : Finset ι) : Finset (Sym2 V) := I.biUnion fun i => (forb i).biUnion (Γ i)

omit [Fintype V] [Fintype ι] in
lemma mem_allGuards {I : Finset ι} {g : Sym2 V} :
    g ∈ allGuards forb Γ I ↔ ∃ i ∈ I, ∃ H ∈ forb i, g ∈ Γ i H := by
  simp [allGuards]

/-- The guards lost in a transfer: missing from `P`, present in `P'`. -/
noncomputable def lostGuards (forb : ι → Finset (Finset (Sym2 V)))
    (Γ : ι → Finset (Sym2 V) → Finset (Sym2 V)) (I : Finset ι) (P P' : SimpleGraph V) :
    Finset (Sym2 V) := by
  classical exact (allGuards forb Γ I).filter fun g => g ∉ P.edgeSet ∧ g ∈ P'.edgeSet

open Classical in
/-- **One elimination step** (l. 173–212): a leaf `c` with ports and at least
two missing guards per forbidden set has a temporary pairing and a local
completion whose transfer loses at most `s + 1` outside guards. -/
theorem elim_step (hS : GluingSetup G cell forb s) (hΓ : GuardFamily cell forb Γ)
    {I : Finset ι} {c : ι} (hcI : c ∈ I) {P : SimpleGraph V}
    (hP : IsPairingOn (I.biUnion cell) P) (hports : (ports P (cell c)).Nonempty)
    (hinv : ∀ H ∈ forb c, 2 ≤ ((Γ c H).filter fun g => g ∉ P.edgeSet).card) :
    ∃ J FC, ∃ h : TransferData (I.biUnion cell) (cell c) P J FC, FC ≤ cellHost G cell ∧
      (lostGuards forb Γ (I.erase c) P
        (inducedPairing P (cell c) (pathPairing (ports P (cell c)) (restrictPairs P (cell c) ⊔ FC))
          (fun _ _ _ => h.pairing.eq))).card ≤ s + 1 := by
  classical
  set W := I.biUnion cell
  set C := cell c
  set B := ports P C
  have hCW : C ⊆ W := subset_biUnion_of_mem cell hcI
  have hBe : Even B.card := ports_even hP hCW (hS.even c)
  have hrestr := restrict_isPairing hP hCW
  choose! m hm using fun x (hx : x ∈ W) => hP.exists hx
  have mmate : ∀ x ∈ W, ∀ y, P.Adj x y → m x = y := fun x hx y h => hP.eq (hm x hx) h
  have minj : ∀ x ∈ W, ∀ y ∈ W, m x = m y → x = y := by
    intro x hx y hy hxy
    have h1 := (hm x hx).symm; have h2 := (hm y hy).symm
    rw [hxy] at h1
    exact hP.eq h1 h2
  have hguardW : ∀ g ∈ allGuards forb Γ I, ∀ x ∈ g, x ∈ W := by
    intro g hg x hx
    obtain ⟨i, hi, H, hH, hgH⟩ := mem_allGuards.mp hg
    exact mem_biUnion.mpr ⟨i, hi, hΓ.mem i H hH g hgH x hx⟩
  have hsubG : allGuards forb Γ (I.erase c) ⊆ allGuards forb Γ I := by
    intro g hg
    obtain ⟨i, hi, H, hH, hgH⟩ := mem_allGuards.mp hg
    exact mem_allGuards.mpr ⟨i, (mem_erase.mp hi).2, H, hH, hgH⟩
  -- building the local completion from a good temporary pairing
  have mk : ∀ J, IsPairingOn B J → (∀ H ∈ forb c, ∃ e ∈ H, e ∉ (restrictPairs P C ⊔ J).edgeSet) →
      ∃ FC, TransferData W C P J FC ∧ FC ≤ cellHost G cell := by
    intro J hJ hgd
    have hL : IsPairingOn C (restrictPairs P C ⊔ J) := by
      have := hrestr.sup hJ sdiff_disjoint
      rwa [sdiff_union_of_subset ports_sub] at this
    obtain ⟨FC, hFC⟩ := hS.good c _ hL hgd
    exact ⟨FC, ⟨hCW, hP, ⟨ports_sub, hports, hrestr, hJ, hFC.pairing,
      hFC.disj.mono_left le_sup_left, hFC.conn⟩⟩, le_cellHost_of_companion hFC⟩
  -- lost guards come from path pairs of their preimages
  have lost_pre : ∀ J FC (h : TransferData W C P J FC),
      ∀ g ∈ lostGuards forb Γ (I.erase c) P
        (inducedPairing P C (pathPairing B (restrictPairs P C ⊔ FC)) (fun _ _ _ => h.pairing.eq)),
      ∃ p p', Sym2.map m g = s(p, p') ∧ (pathPairing B (restrictPairs P C ⊔ FC)).Adj p p' := by
    intro J FC h g hg
    simp only [lostGuards, mem_filter] at hg
    obtain ⟨hgA, hgP, hgP'⟩ := hg
    have hgW := hguardW g (hsubG hgA)
    induction g using Sym2.ind with
    | h u w =>
    rw [mem_edgeSet] at hgP hgP'
    rcases hgP' with ⟨huw, -, -⟩ | ⟨p, p', hπ, hpu, hp'w⟩
    · exact absurd huw hgP
    · refine ⟨p, p', ?_, hπ⟩
      rw [Sym2.map_mk, mmate u (hgW u (Sym2.mem_mk_left u w)) p hpu.symm,
        mmate w (hgW w (Sym2.mem_mk_right u w)) p' hp'w.symm]
  have lost_inj : ∀ (L : Finset (Sym2 V)), L ⊆ allGuards forb Γ I → Set.InjOn (Sym2.map m) L :=
    fun L hL e₁ he₁ e₂ he₂ heq =>
      sym2_map_injOn minj (hguardW e₁ (hL he₁)) (hguardW e₂ (hL he₂)) heq
  have lost_sub : ∀ (P' : SimpleGraph V), lostGuards forb Γ (I.erase c) P P' ⊆ allGuards forb Γ I :=
    fun P' g hg => hsubG (mem_filter.mp hg).1
  -- two missing guards of each forbidden set of the leaf
  have hsel : ∀ H ∈ forb c, ∃ g ∈ Γ c H, g ∉ P.edgeSet := by
    intro H hH
    obtain ⟨g, hg⟩ := card_pos.mp (by have := hinv H hH; omega :
      0 < ((Γ c H).filter fun g => g ∉ P.edgeSet).card)
    exact ⟨g, (mem_filter.mp hg).1, (mem_filter.mp hg).2⟩
  have hBpos : 0 < B.card := card_pos.mpr hports
  by_cases hb2 : B.card = 2
  · -- two ports: the unique temporary pair
    obtain ⟨p₁, p₂, h12, hB12⟩ := card_eq_two.mp hb2
    have hJ : IsPairingOn B (pairGraph p₁ p₂) := by rw [hB12]; exact isPairingOn_pair h12
    have hgd : ∀ H ∈ forb c, ∃ e ∈ H, e ∉ (restrictPairs P C ⊔ pairGraph p₁ p₂).edgeSet := by
      intro H hH
      obtain ⟨g₁, g₂, hg₁, hg₂, hne⟩ := one_lt_card_iff.mp (by have := hinv H hH; omega :
        1 < ((Γ c H).filter fun g => g ∉ P.edgeSet).card)
      have key : ∀ g ∈ (Γ c H).filter (fun g => g ∉ P.edgeSet), g ≠ s(p₁, p₂) →
          ∃ e ∈ H, e ∉ (restrictPairs P C ⊔ pairGraph p₁ p₂).edgeSet := by
        intro g hg hgne
        obtain ⟨hgΓ, hgP⟩ := mem_filter.mp hg
        refine ⟨g, hΓ.sub c H hH hgΓ, ?_⟩
        induction g using Sym2.ind with
        | h x y =>
        rw [mem_edgeSet]
        rintro (h | h)
        · exact hgP ((mem_edgeSet _).mpr h.1)
        · exact hgne (pairGraph_adj.mp h).1
      by_cases h1 : g₁ = s(p₁, p₂)
      · exact key g₂ hg₂ (fun h2 => hne (h1.trans h2.symm))
      · exact key g₁ hg₁ h1
    obtain ⟨FC, htd, hFCle⟩ := mk _ hJ hgd
    refine ⟨_, FC, htd, hFCle, ?_⟩
    set P' := inducedPairing P C (pathPairing B (restrictPairs P C ⊔ FC))
      (fun _ _ _ => htd.pairing.eq)
    have hsub : (lostGuards forb Γ (I.erase c) P P').image (Sym2.map m) ⊆ {s(p₁, p₂)} := by
      intro e he
      obtain ⟨g, hg, rfl⟩ := mem_image.mp he
      obtain ⟨p, p', hpp, hπ⟩ := lost_pre _ FC htd g hg
      rw [hpp, mem_singleton]
      have hp : p ∈ B := hπ.1
      have hp' : p' ∈ B := hπ.2.1
      rw [hB12] at hp hp'
      simp only [mem_insert, mem_singleton] at hp hp'
      rcases hp with rfl | rfl <;> rcases hp' with rfl | rfl
      · exact absurd rfl hπ.2.2.1
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hπ.2.2.1
    have := card_le_card hsub
    rw [card_image_of_injOn (lost_inj _ (lost_sub _)), card_singleton] at this
    omega
  · -- at least four ports: blockers and planted preimages
    have hB4 : 4 ≤ B.card := by
      rcases hBe with ⟨r, hr⟩; omega
    have : Nonempty (Sym2 V) := ⟨s(hports.choose, hports.choose)⟩
    choose! gsel hgsel using hsel
    set BlS : Finset (Sym2 V) := (forb c).image gsel
    let Bl : SimpleGraph V := SimpleGraph.fromEdgeSet (BlS : Set (Sym2 V))
    have hBl : IsMatchingGraph Bl := by
      intro x y z hxy hxz
      rw [fromEdgeSet_adj] at hxy hxz
      obtain ⟨H₁, hH₁, h₁⟩ := mem_image.mp (mem_coe.mp hxy.1)
      obtain ⟨H₂, hH₂, h₂⟩ := mem_image.mp (mem_coe.mp hxz.1)
      have hx₁ : x ∈ gsel H₁ := h₁ ▸ Sym2.mem_mk_left x y
      have hx₂ : x ∈ gsel H₂ := h₂ ▸ Sym2.mem_mk_left x z
      by_contra hyz
      have hne : H₁ ≠ H₂ ∨ gsel H₁ ≠ gsel H₂ := by
        right; rw [h₁, h₂]; intro h; exact hyz (Sym2.congr_right.mp h)
      exact hΓ.disj c H₁ hH₁ H₂ hH₂ _ (hgsel H₁ hH₁).1 _ (hgsel H₂ hH₂).1 hne x hx₁ hx₂
    let PlS : Set (Sym2 V) := {e | ∃ g ∈ allGuards forb Γ (I.erase c), g ∉ P.edgeSet ∧
      e = Sym2.map m g ∧ (∀ x ∈ e, x ∈ C) ∧ e ∉ Bl.edgeSet}
    let Pl : SimpleGraph V := SimpleGraph.fromEdgeSet PlS
    have hPl : IsMatchingGraph Pl := by
      intro x y z hxy hxz
      rw [fromEdgeSet_adj] at hxy hxz
      obtain ⟨⟨g₁, hg₁, -, he₁, -, -⟩, -⟩ := hxy
      obtain ⟨⟨g₂, hg₂, -, he₂, -, -⟩, -⟩ := hxz
      have hx₁ : x ∈ Sym2.map m g₁ := he₁ ▸ Sym2.mem_mk_left x y
      have hx₂ : x ∈ Sym2.map m g₂ := he₂ ▸ Sym2.mem_mk_left x z
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hx₁
      obtain ⟨b, hb, hab⟩ := Sym2.mem_map.mp hx₂
      have haW := hguardW g₁ (hsubG hg₁) a ha
      have hbW := hguardW g₂ (hsubG hg₂) b hb
      have hba := minj b hbW a haW hab
      subst hba
      obtain ⟨i₁, hi₁, H₁, hH₁, hgH₁⟩ := mem_allGuards.mp hg₁
      obtain ⟨i₂, hi₂, H₂, hH₂, hgH₂⟩ := mem_allGuards.mp hg₂
      have hai₁ := hΓ.mem i₁ H₁ hH₁ g₁ hgH₁ b ha
      have hai₂ := hΓ.mem i₂ H₂ hH₂ g₂ hgH₂ b hb
      have hi : i₁ = i₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (hS.disj _ _ hne) hai₁ hai₂
      subst hi
      have hg : g₁ = g₂ := by
        by_contra hne
        exact hΓ.disj i₁ H₁ hH₁ H₂ hH₂ g₁ hgH₁ g₂ hgH₂ (Or.inr hne) b ha hb
      subst hg
      rw [← he₁] at he₂
      exact Sym2.congr_right.mp he₂.symm
    have hPlB : ∀ x y, Pl.Adj x y → x ∈ B := by
      intro x y hxy
      rw [fromEdgeSet_adj] at hxy
      obtain ⟨⟨g, hg, -, he, hC, -⟩, -⟩ := hxy
      have hxC := hC x (Sym2.mem_mk_left x y)
      have hx : x ∈ Sym2.map m g := he ▸ Sym2.mem_mk_left x y
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hx
      obtain ⟨i, hi, H, hH, hgH⟩ := mem_allGuards.mp hg
      have haW := hguardW g (hsubG hg) a ha
      have haC : a ∉ C := fun h => Finset.disjoint_left.mp (hS.disj i c (mem_erase.mp hi).1)
        (hΓ.mem i H hH g hgH a ha) h
      exact mem_ports.mpr ⟨hxC, a, (hm a haW).symm, haC⟩
    have hPlBl : ∀ x y, Pl.Adj x y → ¬ Bl.Adj x y := by
      intro x y hxy hbl
      rw [fromEdgeSet_adj] at hxy
      obtain ⟨⟨-, -, -, -, -, hnot⟩, -⟩ := hxy
      exact hnot ((mem_edgeSet _).mpr hbl)
    obtain ⟨J, hJ, hJBl, e₀, he₀⟩ := exists_J B hBe hB4 Bl Pl hBl hPl hPlB hPlBl
    have hgd : ∀ H ∈ forb c, ∃ e ∈ H, e ∉ (restrictPairs P C ⊔ J).edgeSet := by
      intro H hH
      obtain ⟨hgΓ, hgP⟩ := hgsel H hH
      refine ⟨gsel H, hΓ.sub c H hH hgΓ, ?_⟩
      have hmem : gsel H ∈ BlS := mem_image_of_mem gsel hH
      revert hgP hmem
      generalize gsel H = g
      intro hgP hmem
      induction g using Sym2.ind with
      | h x y =>
      rw [mem_edgeSet]
      rintro (h | h)
      · exact hgP ((mem_edgeSet _).mpr h.1)
      · exact hJBl x y h (by rw [fromEdgeSet_adj]; exact ⟨mem_coe.mpr hmem, h.ne⟩)
    obtain ⟨FC, htd, hFCle⟩ := mk J hJ hgd
    refine ⟨J, FC, htd, hFCle, ?_⟩
    set P' := inducedPairing P C (pathPairing B (restrictPairs P C ⊔ FC))
      (fun _ _ _ => htd.pairing.eq)
    have hsub : (lostGuards forb Γ (I.erase c) P P').image (Sym2.map m) ⊆ insert e₀ BlS := by
      intro e he
      obtain ⟨g, hg, rfl⟩ := mem_image.mp he
      obtain ⟨p, p', hpp, hπ⟩ := lost_pre J FC htd g hg
      by_cases hbl : Sym2.map m g ∈ Bl.edgeSet
      · apply mem_insert_of_mem
        rw [edgeSet_fromEdgeSet] at hbl
        exact mem_coe.mp hbl.1
      · apply mem_insert.mpr; left
        have hgL := (mem_filter.mp hg)
        have hPladj : Pl.Adj p p' := by
          rw [fromEdgeSet_adj]
          refine ⟨⟨g, hgL.1, hgL.2.1, hpp.symm, ?_, hpp ▸ hbl⟩, hπ.2.2.1⟩
          intro x hx
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact ports_sub hπ.1
          · exact ports_sub hπ.2.1
        have hnJ : ¬ J.Adj p p' := fun hJpp =>
          htd.loc.not_reach_of_J hB4 hJpp hπ.2.2.2
        rw [hpp]; exact he₀ p p' hPladj hnJ
    have h1 := card_le_card hsub
    rw [card_image_of_injOn (lost_inj _ (lost_sub _))] at h1
    have h2 := card_insert_le e₀ BlS
    have h3 : BlS.card ≤ s := card_image_le.trans (hS.forb_card c)
    omega

/-- **Guard-preserving elimination** (l. 169–212), as an induction on the
number of active cells. -/
theorem glue_aux (hS : GluingSetup G cell forb s) (hΓ : GuardFamily cell forb Γ) :
    ∀ (n : ℕ) (I : Finset ι) (P : SimpleGraph V), I.card = n + 1 →
      IsPairingOn (I.biUnion cell) P → (crossGraph P cell I).Connected →
      GuardInv forb Γ I P (2 + n * (s + 1)) →
      ∃ F, IsCompanionOn G (I.biUnion cell) P F ∧ F ≤ cellHost G cell := by
  classical
  intro n
  induction n with
  | zero =>
    intro I P hI hP _ hinv
    obtain ⟨c, rfl⟩ := card_eq_one.mp hI
    rw [singleton_biUnion] at hP ⊢
    have hgd : ∀ H ∈ forb c, ∃ e ∈ H, e ∉ P.edgeSet := by
      intro H hH
      have h2 := hinv c (mem_singleton_self c) H hH
      obtain ⟨g, hg⟩ := card_pos.mp (by omega :
        0 < ((Γ c H).filter fun g => g ∉ P.edgeSet).card)
      exact ⟨g, hΓ.sub c H hH (mem_filter.mp hg).1, (mem_filter.mp hg).2⟩
    obtain ⟨F, hF⟩ := hS.good c P hP hgd
    exact ⟨F, hF, le_cellHost_of_companion hF⟩
  | succ n ih =>
    intro I P hI hP hconn hinv
    obtain ⟨c, hcI, hconn'⟩ := exists_leaf P cell I (by omega) hconn
    obtain ⟨d, hdI, hdc, u, hu, v, hv, huv⟩ := exists_cross P cell I (by omega) hconn hcI
    have hports : (ports P (cell c)).Nonempty :=
      ⟨u, mem_ports.mpr ⟨hu, v, huv, fun h => Finset.disjoint_left.mp (hS.disj d c hdc) hv h⟩⟩
    have hinvc : ∀ H ∈ forb c, 2 ≤ ((Γ c H).filter fun g => g ∉ P.edgeSet).card := by
      intro H hH; have := hinv c hcI H hH; omega
    obtain ⟨J, FC, htd, hFCle, hlost⟩ := elim_step hS hΓ hcI hP hports hinvc
    set P' := inducedPairing P (cell c) (pathPairing (ports P (cell c))
      (restrictPairs P (cell c) ⊔ FC)) (fun _ _ _ => htd.pairing.eq)
    have hWeq := biUnion_erase_eq cell hS.disj I c
    have hP' : IsPairingOn ((I.erase c).biUnion cell) P' := by
      rw [hWeq]; exact htd.induced_isPairing
    have hconn'' : (crossGraph P' cell (I.erase c)).Connected := by
      refine hconn'.mono ?_
      rintro a b ⟨hab, x, hx, y, hy, hxy⟩
      have hac : a.1 ≠ c := (mem_erase.mp a.2).1
      have hbc : b.1 ≠ c := (mem_erase.mp b.2).1
      exact ⟨hab, x, hx, y, hy, Or.inl ⟨hxy,
        fun h => Finset.disjoint_left.mp (hS.disj _ _ hac) hx h,
        fun h => Finset.disjoint_left.mp (hS.disj _ _ hbc) hy h⟩⟩
    have hinv' : GuardInv forb Γ (I.erase c) P' (2 + n * (s + 1)) := by
      intro i hi H hH
      have h1 := hinv i (mem_erase.mp hi).2 H hH
      have hsub : ((Γ i H).filter fun g => g ∉ P.edgeSet) ⊆
          ((Γ i H).filter fun g => g ∉ P'.edgeSet) ∪ lostGuards forb Γ (I.erase c) P P' := by
        intro g hg
        obtain ⟨hgΓ, hgP⟩ := mem_filter.mp hg
        by_cases hg' : g ∈ P'.edgeSet
        · apply mem_union_right
          simp only [lostGuards, mem_filter]
          exact ⟨mem_allGuards.mpr ⟨i, hi, H, hH, hgΓ⟩, hgP, hg'⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨hgΓ, hg'⟩)
      have h2 := (card_le_card hsub).trans (card_union_le _ _)
      have hlost' : (lostGuards forb Γ (I.erase c) P P').card ≤ s + 1 := hlost
      have : (n + 1) * (s + 1) = n * (s + 1) + (s + 1) := by ring
      omega
    obtain ⟨F', hF', hF'le⟩ := ih (I.erase c) P' (by rw [card_erase_of_mem hcI]; omega)
      hP' hconn'' hinv'
    rw [hWeq] at hF'
    refine ⟨FC ⊔ F', htd.expand (hFCle.trans fun _ _ h => h.1) hF', sup_le hFCle hF'le⟩

/-- Edges of `H` have pairwise disjoint endpoints (a half-layer is a matching). -/
def IsMatchingSet (H : Finset (Sym2 V)) : Prop :=
  ∀ e₁ ∈ H, ∀ e₂ ∈ H, e₁ ≠ e₂ → ∀ x ∈ e₁, x ∉ e₂

omit [Fintype ι] [DecidableEq ι] in
/-- An edge meets at most two edges of a matching. -/
lemma card_meet_le_two {H : Finset (Sym2 V)} (hH : IsMatchingSet H) (g : Sym2 V) :
    (H.filter fun e => ∃ x ∈ e, x ∈ g).card ≤ 2 := by
  classical
  induction g using Sym2.ind with
  | h a b =>
  have hsub : (H.filter fun e => ∃ x ∈ e, x ∈ s(a, b)) ⊆
      (H.filter fun e => a ∈ e) ∪ (H.filter fun e => b ∈ e) := by
    intro e he
    obtain ⟨heH, x, hxe, hxg⟩ := mem_filter.mp he
    rcases Sym2.mem_iff.mp hxg with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨heH, hxe⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨heH, hxe⟩)
  have hone : ∀ y : V, (H.filter fun e => y ∈ e).card ≤ 1 := by
    intro y
    rw [card_le_one]
    intro e₁ h₁ e₂ h₂
    by_contra hne
    exact hH e₁ (mem_filter.mp h₁).1 e₂ (mem_filter.mp h₂).1 hne y (mem_filter.mp h₁).2
      (mem_filter.mp h₂).2
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := hone a; have := hone b
  omega

omit [Fintype ι] [DecidableEq ι] in
open Classical in
/-- **Designating guards** (l. 224–226): `q` missing edges in each forbidden set
of a cell, with pairwise disjoint endpoints. -/
lemma designate_guards (P : SimpleGraph V) (s q : ℕ) :
    ∀ 𝓗 : Finset (Finset (Sym2 V)), 𝓗.card ≤ s → (∀ H ∈ 𝓗, IsMatchingSet H) →
      (∀ H ∈ 𝓗, (2 * s - 1) * q ≤ (H.filter fun e => e ∉ P.edgeSet).card) →
      ∃ Γ : Finset (Sym2 V) → Finset (Sym2 V),
        (∀ H ∈ 𝓗, Γ H ⊆ H.filter fun e => e ∉ P.edgeSet) ∧ (∀ H ∈ 𝓗, (Γ H).card = q) ∧
        (∀ H₁ ∈ 𝓗, ∀ H₂ ∈ 𝓗, ∀ g₁ ∈ Γ H₁, ∀ g₂ ∈ Γ H₂, (H₁ ≠ H₂ ∨ g₁ ≠ g₂) →
          ∀ x ∈ g₁, x ∉ g₂) := by
  classical
  intro 𝓗
  induction 𝓗 using Finset.induction_on with
  | empty => intro _ _ _; exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | @insert H₀ 𝓗 hH₀ ih =>
    intro hcard hmatch hR
    rw [card_insert_of_notMem hH₀] at hcard
    obtain ⟨Γ, hΓsub, hΓcard, hΓdisj⟩ := ih (by omega)
      (fun H hH => hmatch H (mem_insert_of_mem hH)) (fun H hH => hR H (mem_insert_of_mem hH))
    set Old := 𝓗.biUnion Γ
    have hOld : Old.card ≤ 𝓗.card * q := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl hΓcard, sum_const, smul_eq_mul]
    set Cand := (H₀.filter fun e => e ∉ P.edgeSet).filter
      fun e => ∀ g ∈ Old, ∀ x ∈ e, x ∉ g
    have hCand : q ≤ Cand.card := by
      have hsplit := card_filter_add_card_filter_not (s := H₀.filter fun e => e ∉ P.edgeSet)
        (fun e => ∀ g ∈ Old, ∀ x ∈ e, x ∉ g)
      have hbad : ((H₀.filter fun e => e ∉ P.edgeSet).filter
          fun e => ¬ ∀ g ∈ Old, ∀ x ∈ e, x ∉ g).card ≤ 2 * Old.card := by
        have hsub : ((H₀.filter fun e => e ∉ P.edgeSet).filter
            fun e => ¬ ∀ g ∈ Old, ∀ x ∈ e, x ∉ g) ⊆
            Old.biUnion fun g => H₀.filter fun e => ∃ x ∈ e, x ∈ g := by
          intro e he
          simp only [mem_filter] at he
          push Not at he
          obtain ⟨⟨heH, -⟩, g, hg, x, hxe, hxg⟩ := he
          exact mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨heH, x, hxe, hxg⟩⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        calc ∑ g ∈ Old, (H₀.filter fun e => ∃ x ∈ e, x ∈ g).card
            ≤ ∑ _g ∈ Old, 2 := sum_le_sum fun g _ =>
              card_meet_le_two (hmatch H₀ (mem_insert_self _ _)) g
          _ = 2 * Old.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have := hR H₀ (mem_insert_self _ _)
      have hmul : (2 * s - 1) * q ≥ q + 2 * (𝓗.card * q) := by
        have : 2 * 𝓗.card + 1 ≤ 2 * s - 1 := by omega
        calc q + 2 * (𝓗.card * q) = (2 * 𝓗.card + 1) * q := by ring
          _ ≤ (2 * s - 1) * q := Nat.mul_le_mul_right _ this
      simp only [Cand] at *
      omega
    obtain ⟨Γ₀, hΓ₀sub, hΓ₀card⟩ := exists_subset_card_eq hCand
    refine ⟨fun H => if H = H₀ then Γ₀ else Γ H, ?_, ?_, ?_⟩
    · intro H hH
      by_cases h : H = H₀
      · subst h; simp only [ite_true]; exact hΓ₀sub.trans (filter_subset _ _)
      · simp only [h, ite_false]; exact hΓsub H ((mem_insert.mp hH).resolve_left h)
    · intro H hH
      by_cases h : H = H₀
      · subst h; simp [hΓ₀card]
      · simp only [h, ite_false]; exact hΓcard H ((mem_insert.mp hH).resolve_left h)
    · intro H₁ hH₁ H₂ hH₂ g₁ hg₁ g₂ hg₂ hne x hx₁ hx₂
      have hnewold : ∀ g ∈ Γ₀, ∀ H ∈ 𝓗, ∀ g' ∈ Γ H, ∀ y ∈ g, y ∉ g' := by
        intro g hg H hH g' hg' y hy hy'
        exact (mem_filter.mp (hΓ₀sub hg)).2 g' (mem_biUnion.mpr ⟨H, hH, hg'⟩) y hy hy'
      by_cases h1 : H₁ = H₀ <;> by_cases h2 : H₂ = H₀ <;> simp only [h1, h2, ite_true, ite_false] at hg₁ hg₂
      · -- both new: guards of `H₀` form a matching
        subst h1; subst h2
        have hne' : g₁ ≠ g₂ := by tauto
        exact hmatch _ (mem_insert_self _ _) g₁ ((mem_filter.mp (hΓ₀sub hg₁)).1 |> fun h =>
          (mem_filter.mp h).1) g₂ ((mem_filter.mp (hΓ₀sub hg₂)).1 |> fun h => (mem_filter.mp h).1)
          hne' x hx₁ hx₂
      · exact hnewold g₁ hg₁ H₂ ((mem_insert.mp hH₂).resolve_left h2) g₂ hg₂ x hx₁ hx₂
      · exact hnewold g₂ hg₂ H₁ ((mem_insert.mp hH₁).resolve_left h1) g₁ hg₁ x hx₂ hx₁
      · exact hΓdisj H₁ ((mem_insert.mp hH₁).resolve_left h1) H₂
          ((mem_insert.mp hH₂).resolve_left h2) g₁ hg₁ g₂ hg₂ hne x hx₁ hx₂

open Classical in
/-- **Lemma 4 (guarded gluing)**, `signed-cell-preliminaries.md` l. 217–224,
for abstract cells: each cell is described by its forbidden sets (`forb`),
and `good` says that a cell pairing containing no forbidden set entirely has
a companion. With `k` active cells, `q = (k-1)(s+1) + 2` and
`R = (2s-1)q`, if each forbidden set is a matching inside its cell with at
least `R` edges absent from `P`, and the crossing graph is connected, then
`P` has a companion using only edges internal to individual cells. -/
theorem guarded_gluing (hS : GluingSetup G cell forb s) (I : Finset ι)
    (hI : I.Nonempty) (P : SimpleGraph V) (hP : IsPairingOn (I.biUnion cell) P)
    (hconn : (crossGraph P cell I).Connected)
    (hmatch : ∀ i ∈ I, ∀ H ∈ forb i, IsMatchingSet H)
    (hinside : ∀ i ∈ I, ∀ H ∈ forb i, ∀ e ∈ H, ∀ x ∈ e, x ∈ cell i)
    (hR : ∀ i ∈ I, ∀ H ∈ forb i,
      (2 * s - 1) * ((I.card - 1) * (s + 1) + 2) ≤ (H.filter fun e => e ∉ P.edgeSet).card) :
    ∃ F, IsCompanionOn G (I.biUnion cell) P F ∧ F ≤ cellHost G cell := by
  classical
  set q := (I.card - 1) * (s + 1) + 2
  have hdes : ∀ i ∈ I, ∃ Γi : Finset (Sym2 V) → Finset (Sym2 V),
      (∀ H ∈ forb i, Γi H ⊆ H.filter fun e => e ∉ P.edgeSet) ∧ (∀ H ∈ forb i, (Γi H).card = q) ∧
      (∀ H₁ ∈ forb i, ∀ H₂ ∈ forb i, ∀ g₁ ∈ Γi H₁, ∀ g₂ ∈ Γi H₂, (H₁ ≠ H₂ ∨ g₁ ≠ g₂) →
        ∀ x ∈ g₁, x ∉ g₂) :=
    fun i hi => designate_guards P s q (forb i) (hS.forb_card i) (hmatch i hi) (hR i hi)
  choose! Γ hΓsub hΓcard hΓdisj using hdes
  let Γ' : ι → Finset (Sym2 V) → Finset (Sym2 V) := fun i H => if i ∈ I then Γ i H else ∅
  have hfam : GuardFamily cell forb Γ' := by
    constructor
    · intro i H hH g hg
      simp only [Γ'] at hg
      split_ifs at hg with hi
      · exact (mem_filter.mp (hΓsub i hi H hH hg)).1
      · simp at hg
    · intro i H hH g hg x hx
      simp only [Γ'] at hg
      split_ifs at hg with hi
      · exact hinside i hi H hH g (mem_filter.mp (hΓsub i hi H hH hg)).1 x hx
      · simp at hg
    · intro i H₁ hH₁ H₂ hH₂ g₁ hg₁ g₂ hg₂ hne
      simp only [Γ'] at hg₁ hg₂
      split_ifs at hg₁ hg₂ with hi
      · exact hΓdisj i hi H₁ hH₁ H₂ hH₂ g₁ hg₁ g₂ hg₂ hne
      · simp at hg₁
  have hinv : GuardInv forb Γ' I P (2 + (I.card - 1) * (s + 1)) := by
    intro i hi H hH
    have : ((Γ' i H).filter fun g => g ∉ P.edgeSet) = Γ i H := by
      simp only [Γ', hi, ite_true]
      exact filter_true_of_mem fun g hg => (mem_filter.mp (hΓsub i hi H hH hg)).2
    rw [this, hΓcard i hi H hH]; omega
  exact glue_aux hS hfam (I.card - 1) I P (by have := hI.card_pos; omega) hP hconn hinv

end Main

end X1362
