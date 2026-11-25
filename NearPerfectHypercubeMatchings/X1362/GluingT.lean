import X1362.ExceptionalRow

/-!
# Guard-preserving elimination with a blocker threshold

`signed-cell-preliminaries.md` l. 169–212, in the general form used by
Theorem 11 (`guarded-pure-deletions.md` l. 184–202). A leaf cell needs only to
complete local pairings that miss at least `t` of the guards of each of its
guard sets. Each elimination uses `t` blockers per set and loses at most
`t·s + 1` outside guards. `t = 1` is Lemma 4. Theorem 11 uses `t = 2R` at
exceptional rows.
-/

namespace X1362

open SimpleGraph Finset

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

open Classical in
/-- Gluing data with blocker threshold `t`. -/
structure GluingSetupT (G : SimpleGraph V) (cell : ι → Finset V)
    (forb : ι → Finset (Finset (Sym2 V))) (s t : ℕ) : Prop where
  disj : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  even : ∀ i, Even (cell i).card
  forb_card : ∀ i, (forb i).card ≤ s
  good : ∀ i (L : SimpleGraph V), IsPairingOn (cell i) L →
    (∀ H ∈ forb i, t ≤ (H.filter fun e => e ∉ L.edgeSet).card) → ∃ F, IsCompanionOn G (cell i) L F

section MainT

variable {G : SimpleGraph V} {cell : ι → Finset V} {forb : ι → Finset (Finset (Sym2 V))} {s t : ℕ}
  {Γ : ι → Finset (Sym2 V) → Finset (Sym2 V)}

open Classical in
/-- **One elimination step** (l. 173–212): a leaf `c` with ports and at least
two missing guards per forbidden set has a temporary pairing and a local
completion whose transfer loses at most `s + 1` outside guards. -/
theorem elim_stepT (hS : GluingSetupT G cell forb s t) (hΓ : GuardFamily cell forb Γ)
    {I : Finset ι} {c : ι} (hcI : c ∈ I) {P : SimpleGraph V}
    (hP : IsPairingOn (I.biUnion cell) P) (hports : (ports P (cell c)).Nonempty)
    (hinv : ∀ H ∈ forb c, t + 1 ≤ ((Γ c H).filter fun g => g ∉ P.edgeSet).card) :
    ∃ J FC, ∃ h : TransferData (I.biUnion cell) (cell c) P J FC, FC ≤ cellHost G cell ∧
      (lostGuards forb Γ (I.erase c) P
        (inducedPairing P (cell c) (pathPairing (ports P (cell c)) (restrictPairs P (cell c) ⊔ FC))
          (fun _ _ _ => h.pairing.eq))).card ≤ t * s + 1 := by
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
  have mk : ∀ J, IsPairingOn B J → (∀ H ∈ forb c,
      t ≤ (H.filter fun e => e ∉ (restrictPairs P C ⊔ J).edgeSet).card) →
      ∃ FC, TransferData W C P J FC ∧ FC ≤ cellHost G cell := by
    intro J hJ hgd
    have hL : IsPairingOn C (restrictPairs P C ⊔ J) := by
      have := hrestr.sup hJ sdiff_disjoint
      rwa [sdiff_union_of_subset ports_sub] at this
    obtain ⟨FC, hFC⟩ := hS.good c _ hL (by convert hgd)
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
  have hsel : ∀ H ∈ forb c, ∃ S ⊆ (Γ c H).filter (fun g => g ∉ P.edgeSet), S.card = t :=
    fun H hH => exists_subset_card_eq (by have := hinv H hH; omega)
  have hBpos : 0 < B.card := card_pos.mpr hports
  by_cases hb2 : B.card = 2
  · -- two ports: the unique temporary pair
    obtain ⟨p₁, p₂, h12, hB12⟩ := card_eq_two.mp hb2
    have hJ : IsPairingOn B (pairGraph p₁ p₂) := by rw [hB12]; exact isPairingOn_pair h12
    have hgd : ∀ H ∈ forb c,
        t ≤ (H.filter fun e => e ∉ (restrictPairs P C ⊔ pairGraph p₁ p₂).edgeSet).card := by
      intro H hH
      have hsub : ((Γ c H).filter fun g => g ∉ P.edgeSet).erase s(p₁, p₂) ⊆
          H.filter fun e => e ∉ (restrictPairs P C ⊔ pairGraph p₁ p₂).edgeSet := by
        intro g hg
        obtain ⟨hgne, hg⟩ := mem_erase.mp hg
        obtain ⟨hgΓ, hgP⟩ := mem_filter.mp hg
        refine mem_filter.mpr ⟨hΓ.sub c H hH hgΓ, ?_⟩
        induction g using Sym2.ind with
        | h x y =>
        rw [mem_edgeSet]
        rintro (h | h)
        · exact hgP ((mem_edgeSet _).mpr h.1)
        · exact hgne (pairGraph_adj.mp h).1
      have h1 := card_le_card hsub
      have h2 := pred_card_le_card_erase (s := (Γ c H).filter fun g => g ∉ P.edgeSet)
        (a := s(p₁, p₂))
      have := hinv H hH
      omega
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
    choose! gsel hgsel hgcard using hsel
    set BlS : Finset (Sym2 V) := (forb c).biUnion gsel
    let Bl : SimpleGraph V := SimpleGraph.fromEdgeSet (BlS : Set (Sym2 V))
    have hBl : IsMatchingGraph Bl := by
      intro x y z hxy hxz
      rw [fromEdgeSet_adj] at hxy hxz
      obtain ⟨H₁, hH₁, h₁⟩ := mem_biUnion.mp (mem_coe.mp hxy.1)
      obtain ⟨H₂, hH₂, h₂⟩ := mem_biUnion.mp (mem_coe.mp hxz.1)
      by_contra hyz
      have hne : H₁ ≠ H₂ ∨ s(x, y) ≠ s(x, z) := by
        right; intro h; exact hyz (Sym2.congr_right.mp h)
      exact hΓ.disj c H₁ hH₁ H₂ hH₂ _ (mem_filter.mp (hgsel H₁ hH₁ h₁)).1 _
        (mem_filter.mp (hgsel H₂ hH₂ h₂)).1 hne x (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x z)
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
    have hgd : ∀ H ∈ forb c, t ≤ (H.filter fun e => e ∉ (restrictPairs P C ⊔ J).edgeSet).card := by
      intro H hH
      rw [← hgcard H hH]
      apply card_le_card
      intro g hg
      obtain ⟨hgΓ, hgP⟩ := mem_filter.mp (hgsel H hH hg)
      have hmem : g ∈ BlS := mem_biUnion.mpr ⟨H, hH, hg⟩
      refine mem_filter.mpr ⟨hΓ.sub c H hH hgΓ, ?_⟩
      revert hgP hmem
      induction g using Sym2.ind with
      | h x y =>
      intro hgP hmem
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
    have h3 : BlS.card ≤ t * s := by
      refine card_biUnion_le.trans ?_
      calc ∑ H ∈ forb c, (gsel H).card = ∑ _H ∈ forb c, t := sum_congr rfl hgcard
        _ = t * (forb c).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ t * s := Nat.mul_le_mul_left _ (hS.forb_card c)
    omega

/-- **Guard-preserving elimination** (l. 169–212), as an induction on the
number of active cells. -/
theorem glue_auxT (hS : GluingSetupT G cell forb s t) (hΓ : GuardFamily cell forb Γ) :
    ∀ (n : ℕ) (I : Finset ι) (P : SimpleGraph V), I.card = n + 1 →
      IsPairingOn (I.biUnion cell) P → (crossGraph P cell I).Connected →
      GuardInv forb Γ I P (t + 1 + n * (t * s + 1)) →
      ∃ F, IsCompanionOn G (I.biUnion cell) P F ∧ F ≤ cellHost G cell := by
  classical
  intro n
  induction n with
  | zero =>
    intro I P hI hP _ hinv
    obtain ⟨c, rfl⟩ := card_eq_one.mp hI
    rw [singleton_biUnion] at hP ⊢
    have hgd : ∀ H ∈ forb c, t ≤ (H.filter fun e => e ∉ P.edgeSet).card := by
      intro H hH
      have h2 := hinv c (mem_singleton_self c) H hH
      have : ((Γ c H).filter fun g => g ∉ P.edgeSet) ⊆ H.filter fun e => e ∉ P.edgeSet :=
        filter_subset_filter _ (hΓ.sub c H hH)
      have := card_le_card this
      omega
    obtain ⟨F, hF⟩ := hS.good c P hP (by convert hgd)
    exact ⟨F, hF, le_cellHost_of_companion hF⟩
  | succ n ih =>
    intro I P hI hP hconn hinv
    obtain ⟨c, hcI, hconn'⟩ := exists_leaf P cell I (by omega) hconn
    obtain ⟨d, hdI, hdc, u, hu, v, hv, huv⟩ := exists_cross P cell I (by omega) hconn hcI
    have hports : (ports P (cell c)).Nonempty :=
      ⟨u, mem_ports.mpr ⟨hu, v, huv, fun h => Finset.disjoint_left.mp (hS.disj d c hdc) hv h⟩⟩
    have hinvc : ∀ H ∈ forb c, t + 1 ≤ ((Γ c H).filter fun g => g ∉ P.edgeSet).card := by
      intro H hH; have := hinv c hcI H hH; omega
    obtain ⟨J, FC, htd, hFCle, hlost⟩ := elim_stepT hS hΓ hcI hP hports hinvc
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
    have hinv' : GuardInv forb Γ (I.erase c) P' (t + 1 + n * (t * s + 1)) := by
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
      have hlost' : (lostGuards forb Γ (I.erase c) P P').card ≤ t * s + 1 := hlost
      have : (n + 1) * (t * s + 1) = n * (t * s + 1) + (t * s + 1) := by ring
      omega
    obtain ⟨F', hF', hF'le⟩ := ih (I.erase c) P' (by rw [card_erase_of_mem hcI]; omega)
      hP' hconn'' hinv'
    rw [hWeq] at hF'
    refine ⟨FC ⊔ F', htd.expand (hFCle.trans fun _ _ h => h.1) hF', sup_le hFCle hF'le⟩

open Classical in
/-- **Lemma 4 (guarded gluing)**, `signed-cell-preliminaries.md` l. 217–224,
for abstract cells: each cell is described by its forbidden sets (`forb`),
and `good` says that a cell pairing containing no forbidden set entirely has
a companion. With `k` active cells, `q = (k-1)(s+1) + 2` and
`R = (2s-1)q`, if each forbidden set is a matching inside its cell with at
least `R` edges absent from `P`, and the crossing graph is connected, then
`P` has a companion using only edges internal to individual cells. -/
theorem guarded_gluingT (hS : GluingSetupT G cell forb s t) (I : Finset ι)
    (hI : I.Nonempty) (P : SimpleGraph V) (hP : IsPairingOn (I.biUnion cell) P)
    (hconn : (crossGraph P cell I).Connected)
    (hmatch : ∀ i ∈ I, ∀ H ∈ forb i, IsMatchingSet H)
    (hinside : ∀ i ∈ I, ∀ H ∈ forb i, ∀ e ∈ H, ∀ x ∈ e, x ∈ cell i)
    (hR : ∀ i ∈ I, ∀ H ∈ forb i,
      (2 * s - 1) * (t + 1 + (I.card - 1) * (t * s + 1)) ≤
        (H.filter fun e => e ∉ P.edgeSet).card) :
    ∃ F, IsCompanionOn G (I.biUnion cell) P F ∧ F ≤ cellHost G cell := by
  classical
  set q := t + 1 + (I.card - 1) * (t * s + 1) with hq
  have hdes : ∀ i ∈ I, ∃ Γi : Finset (Sym2 V) → Finset (Sym2 V),
      (∀ H ∈ forb i, Γi H ⊆ H.filter fun e => e ∉ P.edgeSet) ∧ (∀ H ∈ forb i, (Γi H).card = q) ∧
      (∀ H₁ ∈ forb i, ∀ H₂ ∈ forb i, ∀ g₁ ∈ Γi H₁, ∀ g₂ ∈ Γi H₂, (H₁ ≠ H₂ ∨ g₁ ≠ g₂) →
        ∀ x ∈ g₁, x ∉ g₂) :=
    fun i hi => designate_guards P s q (forb i) (hS.forb_card i) (hmatch i hi) (by rw [hq]; exact hR i hi)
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
  have hinv : GuardInv forb Γ' I P (t + 1 + (I.card - 1) * (t * s + 1)) := by
    intro i hi H hH
    have : ((Γ' i H).filter fun g => g ∉ P.edgeSet) = Γ i H := by
      simp only [Γ', hi, ite_true]
      exact filter_true_of_mem fun g hg => (mem_filter.mp (hΓsub i hi H hH hg)).2
    rw [this, hΓcard i hi H hH, hq]
  exact glue_auxT hS hfam (I.card - 1) I P (by have := hI.card_pos; omega) hP hconn hinv

end MainT

end X1362
