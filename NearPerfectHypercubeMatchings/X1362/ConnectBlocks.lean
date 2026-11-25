import X1362.ConnectPack

/-!
# Connecting the blocks and completing

`guarded-pure-deletions.md` l. 133–206. Start from a pairing `P₀` of the
live labels with faults `D₀`, and blocks of rows. While the block quotient is
disconnected, choose a Gray interface between two components and suppress a
connection pack there (`connect_pack`). Each Gray interface is used at most
once, so each row gains at most two balanced groups. When the quotient is
connected, `block_completion` finishes. Expanding the suppressions gives a
companion of `P₀`.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

open Classical in
lemma card_filter_mem_le_two {E : Finset (Sym2 (Cube d))} (hE : E ⊆ (grayG d).edgeFinset)
    (x : Cube d) : (E.filter fun e => x ∈ e).card ≤ 2 := by
  classical
  have hsub : E.filter (fun e => x ∈ e) ⊆
      (univ.filter fun y => (grayG d).Adj x y).image fun y => s(x, y) := by
    intro e he
    obtain ⟨heE, hxe⟩ := mem_filter.mp he
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe |>.imp fun y h => h
    refine mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    exact (mem_edgeFinset.mp (hE heE))
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  convert grayG_degree d x

lemma phaseBal_group {grp : Finset (Cube m)} (h4 : grp.card = 4)
    (hev : (grp.filter fun w => IsEven w).card = 2)
    (hph : ∀ i e, (grp.filter fun w => inPhase i e w).card = 2) : PhaseBal grp := by
  refine ⟨?_, fun j e => by rw [hph, hph]⟩
  have := card_filter_add_card_filter_not (s := grp) (fun w => IsEven w)
  omega

lemma card_filter_union_disj {F G : Finset (Cube m)} (hd : Disjoint F G) (p : Cube m → Prop)
    [DecidablePred p] : ((F ∪ G).filter p).card = (F.filter p).card + (G.filter p).card := by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]

open Classical in
/-- **Connecting the blocks and completing** (l. 133–206). -/
theorem connect_blocks (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {R : ℕ}
    (hm : 64 * R + 256 ≤ m) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (blk : ι → Finset (Cube d)) (hdisj : ∀ i j, i ≠ j → Disjoint (blk i) (blk j))
    (hblkne : ∀ i, (blk i).Nonempty) (blkOf : Cube d → ι) (hblkOf : ∀ x, x ∈ blk (blkOf x))
    (exc : ι → Prop) [DecidablePred exc] (xr : ι → Cube d) (D₀ : Cube d → Finset (Cube m))
    (hexc : ∀ i, exc i → blk i = {xr i} ∧
      (D₀ (xr i) |>.filter fun x => IsEven x).card = (D₀ (xr i) |>.filter fun x => ¬ IsEven x).card ∧
      (D₀ (xr i)).card + 8 ≤ 2 * R)
    (hord : ∀ i, ¬ exc i → (grayOn (blk i)).Connected ∧
      ∀ x ∈ blk i, PhaseBal (D₀ x) ∧ (D₀ x).card + 16 ≤ 2 * R)
    (H : ι → Fin m → Bool → Finset (Sym2 (Cube d × Cube m)))
    (hH : ∀ i, exc i → ∀ j e, ¬ ReserveOK (D₀ (xr i)) j e →
      RowGuards (xr i) (D₀ (xr i)) j e (H i j e))
    (hHdisj : ∀ i, exc i → ∀ j e j' e', ¬ ReserveOK (D₀ (xr i)) j e → ¬ ReserveOK (D₀ (xr i)) j' e' →
      ∀ g₁ ∈ H i j e, ∀ g₂ ∈ H i j' e', ((j, e) ≠ (j', e') ∨ g₁ ≠ g₂) → ∀ v ∈ g₁, v ∉ g₂)
    (Gend : Finset (Cube d × Cube m))
    (hGend : ∀ i, exc i → ∀ j e, ¬ ReserveOK (D₀ (xr i)) j e → ∀ g ∈ H i j e, ∀ v ∈ g, v ∈ Gend)
    (hroom : 2 * (4 * R + 2 * Gend.card + 4 * Fintype.card ι) + 8 < 2 ^ (m - 3))
    (P₀ : SimpleGraph (Cube d × Cube m)) (hP₀ : IsPairingOn (liveSet D₀ univ) P₀)
    (hinv₀ : ∀ i, exc i → ∀ j e, ¬ ReserveOK (D₀ (xr i)) j e →
      2 * R + 1 + (Fintype.card ι - 1) * (2 * R * (2 * m) + 1) ≤
        ((H i j e).filter fun g => g ∉ P₀.edgeSet).card) :
    ∃ F, IsCompanionOn (boxHost d m) (liveSet D₀ univ) P₀ F := by
  classical
  set q := 2 * R + 1 + (Fintype.card ι - 1) * (2 * R * (2 * m) + 1)
  have hm16 : 16 ≤ m := by omega
  have hblk_eq : ∀ x i, x ∈ blk i → blkOf x = i := by
    intro x i hx
    by_contra h
    exact Finset.disjoint_left.mp (hdisj _ _ h) (hblkOf x) hx
  have hD₀ : ∀ x, (D₀ x).card + 8 ≤ 2 * R := by
    intro x
    by_cases hi : exc (blkOf x)
    · obtain ⟨hb, -, hc⟩ := hexc _ hi
      have := hblkOf x; rw [hb, mem_singleton] at this; rw [this]; exact hc
    · have := ((hord _ hi).2 x (hblkOf x)).2; omega
  have hcov : ∀ x, ∃ i, x ∈ blk i := fun x => ⟨_, hblkOf x⟩
  -- the iteration
  suffices key : ∀ n, ∀ (D : Cube d → Finset (Cube m)) (P : SimpleGraph (Cube d × Cube m))
      (E : Finset (Sym2 (Cube d))), (grayG d).edgeFinset.card - E.card = n →
      IsPairingOn (liveSet D univ) P →
      E ⊆ (grayG d).edgeFinset →
      (∀ u v, s(u, v) ∈ E → (crossGraph P (fun i => liveSet D (blk i)) univ).Reachable
        ⟨blkOf u, mem_univ _⟩ ⟨blkOf v, mem_univ _⟩) →
      (∀ x, (D x).card ≤ (D₀ x).card + 4 * (E.filter fun e => x ∈ e).card) →
      (∀ i, ¬ exc i → ∀ x ∈ blk i, PhaseBal (D x)) →
      (∀ i, exc i → (D (xr i) |>.filter fun x => IsEven x).card =
          (D (xr i) |>.filter fun x => ¬ IsEven x).card ∧
        ∀ j e, (ReserveOK (D (xr i)) j e ↔ ReserveOK (D₀ (xr i)) j e)) →
      (∀ i, exc i → ∀ j e, ¬ ReserveOK (D₀ (xr i)) j e →
        RowGuards (xr i) (D (xr i)) j e (H i j e)) →
      (∀ i, exc i → ∀ j e, ¬ ReserveOK (D₀ (xr i)) j e →
        q ≤ ((H i j e).filter fun g => g ∉ P.edgeSet).card) →
      ∃ F, IsCompanionOn (boxHost d m) (liveSet D univ) P F by
    exact key _ D₀ P₀ ∅ rfl hP₀ (empty_subset _) (by simp) (by simp)
      (fun i hi x hx => ((hord i hi).2 x hx).1)
      (fun i hi => ⟨(hexc i hi).2.1, fun _ _ => Iff.rfl⟩) hH hinv₀
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro D P E hn hP hE hEr hDc hbal hpar hgd hcnt
  have hDle : ∀ x, (D x).card + 8 ≤ 2 * R + 8 := by
    intro x
    have := hDc x; have := card_filter_mem_le_two hE x; have := hD₀ x; omega
  set K := crossGraph P (fun i => liveSet D (blk i)) univ
  by_cases hK : K.Connected
  · -- complete the connected block pairing
    have hW := biUnion_liveSet blk hcov D
    have hP' : IsPairingOn ((univ : Finset ι).biUnion fun i => liveSet D (blk i)) P := by
      rw [hW]; exact hP
    obtain ⟨F, hF⟩ := block_completion hFink hFM hm blk hdisj D exc xr
      (fun i hi => ⟨(hexc i hi).1, (hpar i hi).1, by
        have := hDc (xr i); have := card_filter_mem_le_two hE (xr i); have := (hexc i hi).2.2; omega⟩)
      (fun i hi => ⟨(hord i hi).1, fun x hx => ⟨hbal i hi x hx, by
        have := hDc x; have := card_filter_mem_le_two hE x; have := ((hord i hi).2 x hx).2; omega⟩⟩)
      H (fun i hi j e hok => hgd i hi j e (by rwa [← (hpar i hi).2 j e]))
      (fun i hi j e j' e' h1 h2 => hHdisj i hi j e j' e'
        (by rwa [← (hpar i hi).2 j e]) (by rwa [← (hpar i hi).2 j' e']))
      P hP' hK (fun i hi j e hok => hcnt i hi j e (by rwa [← (hpar i hi).2 j e]))
    rw [hW] at hF
    exact ⟨F, hF⟩
  -- a boundary interface
  have hsurj : ∀ c : (univ : Finset ι), ∃ x, (⟨blkOf x, mem_univ _⟩ : (univ : Finset ι)) = c := by
    intro c
    obtain ⟨x, hx⟩ := hblkne c.1
    exact ⟨x, Subtype.ext (hblk_eq x c.1 hx)⟩
  obtain ⟨x, y, hxy, hxyK⟩ := exists_boundary (grayG d) (grayG_connected d) K
    (fun x => ⟨blkOf x, mem_univ _⟩) hsurj hK univ_nonempty
  have hxyE : s(x, y) ∉ E := fun h => hxyK (hEr x y h)
  have hroom' : 2 * ((D x).card + (D y).card + 2 * Gend.card + 4 * Fintype.card ι) + 8 < 2 ^ (m - 3) := by
    have := hDle x; have := hDle y
    have hx2 := hDc x; have hy2 := hDc y
    have := card_filter_mem_le_two hE x; have := card_filter_mem_le_two hE y
    have := hD₀ x; have := hD₀ y
    omega
  obtain ⟨grp, J, hg4, hgev, hgph, hgDx, hgDy, hgG, hS, hunm, hkeep, hjoin, hguard⟩ :=
    connect_pack hm16 blk hdisj blkOf hblkOf D P hP hxy hxyK Gend hroom'
  have hgbal : PhaseBal grp := phaseBal_group hg4 hgev hgph
  set D' := addGroup D x y grp
  set P' := suppressed (liveSet D univ) P J
  set E' := insert s(x, y) E
  have hD'1 : ∀ z, z = x ∨ z = y → D' z = D z ∪ grp := fun z h => addGroup_of h
  have hD'2 : ∀ z, ¬ (z = x ∨ z = y) → D' z = D z := fun z h => addGroup_of_not h
  have hgD : ∀ z, z = x ∨ z = y → Disjoint (D z) grp := by
    rintro z (rfl | rfl)
    · exact hgDx.symm
    · exact hgDy.symm
  -- the invariants for the new state
  have hP'' : IsPairingOn (liveSet D' univ) P' := by
    rw [← hunm]; exact hS.suppressed_isPairing
  have hE' : E' ⊆ (grayG d).edgeFinset := insert_subset (mem_edgeFinset.mpr hxy) hE
  have hEr' : ∀ u v, s(u, v) ∈ E' → (crossGraph P' (fun i => liveSet D' (blk i)) univ).Reachable
      ⟨blkOf u, mem_univ _⟩ ⟨blkOf v, mem_univ _⟩ := by
    intro u v huv
    rcases mem_insert.mp huv with h | h
    · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hjoin
      · exact hjoin.symm
    · exact hkeep _ _ (hEr u v h)
  have hDc' : ∀ z, (D' z).card ≤ (D₀ z).card + 4 * (E'.filter fun e => z ∈ e).card := by
    intro z
    by_cases hz : z = x ∨ z = y
    · have hzin : z ∈ s(x, y) := by rcases hz with rfl | rfl <;> simp
      rw [hD'1 _ hz, filter_insert, if_pos hzin,
        card_insert_of_notMem (fun h => hxyE (mem_filter.mp h).1)]
      have := card_union_le (D z) grp
      have := hDc z
      omega
    · rw [hD'2 _ hz]
      refine (hDc z).trans ?_
      have : E.filter (fun e => z ∈ e) ⊆ E'.filter fun e => z ∈ e :=
        filter_subset_filter _ (subset_insert _ _)
      have := card_le_card this
      omega
  have hbal' : ∀ i, ¬ exc i → ∀ z ∈ blk i, PhaseBal (D' z) := by
    intro i hi z hz
    by_cases hzz : z = x ∨ z = y
    · rw [hD'1 _ hzz]; exact phaseBal_union (hbal i hi z hz) hgbal (hgD z hzz)
    · rw [hD'2 _ hzz]; exact hbal i hi z hz
  have hpar' : ∀ i, exc i → (D' (xr i) |>.filter fun x => IsEven x).card =
        (D' (xr i) |>.filter fun x => ¬ IsEven x).card ∧
      ∀ j e, (ReserveOK (D' (xr i)) j e ↔ ReserveOK (D₀ (xr i)) j e) := by
    intro i hi
    obtain ⟨hp, hr⟩ := hpar i hi
    by_cases hzz : xr i = x ∨ xr i = y
    · rw [hD'1 _ hzz]
      have hd := hgD _ hzz
      refine ⟨?_, fun j e => ?_⟩
      · rw [card_filter_union_disj hd, card_filter_union_disj hd, hp]
        have := card_filter_add_card_filter_not (s := grp) (fun w => IsEven w)
        omega
      · rw [← hr j e]
        unfold ReserveOK
        rw [card_filter_union_disj hd, card_filter_union_disj hd, hgev, hgph]
        omega
    · rw [hD'2 _ hzz]; exact ⟨hp, hr⟩
  have hgd' : ∀ i, exc i → ∀ j e, ¬ ReserveOK (D₀ (xr i)) j e →
      RowGuards (xr i) (D' (xr i)) j e (H i j e) := by
    intro i hi j e hok
    obtain ⟨hmat, hrung⟩ := hgd i hi j e hok
    refine ⟨hmat, fun g hg => ?_⟩
    obtain ⟨w, hw, hw1, hw2, rfl⟩ := hrung g hg
    refine ⟨w, hw, ?_, ?_, rfl⟩
    · by_cases hzz : xr i = x ∨ xr i = y
      · rw [hD'1 _ hzz, mem_union, not_or]
        refine ⟨hw1, fun hwg => ?_⟩
        have hend := hGend i hi j e hok _ hg (xr i, w) (Sym2.mem_mk_left _ _)
        rcases hzz with h | h
        · exact (hgG w hwg).1 (h ▸ hend)
        · exact (hgG w hwg).2 (h ▸ hend)
      · rw [hD'2 _ hzz]; exact hw1
    · by_cases hzz : xr i = x ∨ xr i = y
      · rw [hD'1 _ hzz, mem_union, not_or]
        refine ⟨hw2, fun hwg => ?_⟩
        have hend := hGend i hi j e hok _ hg (xr i, flip j w) (Sym2.mem_mk_right _ _)
        rcases hzz with h | h
        · exact (hgG _ hwg).1 (h ▸ hend)
        · exact (hgG _ hwg).2 (h ▸ hend)
      · rw [hD'2 _ hzz]; exact hw2
  have hcnt' : ∀ i, exc i → ∀ j e, ¬ ReserveOK (D₀ (xr i)) j e →
      q ≤ ((H i j e).filter fun g => g ∉ P'.edgeSet).card := by
    intro i hi j e hok
    refine (hcnt i hi j e hok).trans (card_le_card ?_)
    intro g hg
    obtain ⟨hgH, hgP⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨hgH, ?_⟩
    obtain ⟨w, -, hw1, -, rfl⟩ := (hgd i hi j e hok).2 g hgH
    have hend := hGend i hi j e hok _ hgH (xr i, w) (Sym2.mem_mk_left _ _)
    have hlive : (xr i, w) ∈ liveSet D univ := mem_liveSet.mpr ⟨mem_univ _, hw1⟩
    intro hP'g
    exact hgP ((hguard _ hend hlive _).mp hP'g)
  have hlt : (grayG d).edgeFinset.card - E'.card < n := by
    have h1 : E'.card = E.card + 1 := card_insert_of_notMem hxyE
    have h2 := card_le_card hE'
    omega
  obtain ⟨F', hF'⟩ := ih _ hlt D' P' E' rfl hP'' hE' hEr' hDc' hbal' hpar' hgd' hcnt'
  rw [← hunm] at hF'
  exact ⟨_, hS.expand hF'⟩

end X1362
