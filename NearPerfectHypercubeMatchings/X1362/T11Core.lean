import X1362.MomentParts

/-!
# The core of Theorem 11

`guarded-pure-deletions.md` l. 30–206, after coarsening and the choice of a
common tag. The rows are routed along an unblocked base graph `G ≤ Q_d`,
given as a flow oracle. All interfaces of `G` are unblocked at the tag `z`.
Under explicit numerical conditions on `m`, every pairing of the live
labels has a companion in `Q_d □ Q_m`.

The parameters are those of the manuscript:
* `L = 2K(2r) + 8K(8r)` requests per row;
* `R = r + 9L + 8`;
* `G = 2R + 1 + 4a(4mR + 1)` guards per unmarked phase;
* `Gt = 8amG` guard ends;
* `F = 2(2r + 2Gt)` forbidden labels per packet.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

lemma sum_card_rowSet (A : Finset (Cube d × Cube m)) : ∑ x, (rowSet A x).card = A.card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_congr rfl; intro x _
  rw [card_rowSet]

lemma card_mem_sym2_le {V : Type*} [Fintype V] [DecidableEq V] (g : Sym2 V) :
    (univ.filter fun v => v ∈ g).card ≤ 2 := by
  induction g using Sym2.ind with
  | h a b =>
    refine (card_le_card (s := univ.filter fun v => v ∈ s(a, b)) (t := {a, b}) ?_).trans card_le_two
    intro v hv
    rcases Sym2.mem_iff.mp (mem_filter.mp hv).2 with rfl | rfl <;> simp

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The core of Theorem 11.** -/
theorem t11_core (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) (hHax : HaxellIT)
    (hd : 1 ≤ d) {G : SimpleGraph (Cube d)} (hG : G ≤ cubeGraph d) {K : ℕ → ℕ}
    (hO : FlowOracle G K) {r : ℕ} (A : Finset (Cube d × Cube m)) (hbal : PhaseBalBox A)
    (hrow : ∀ x, (A.filter fun p => p.1 = x).card ≤ 2 * r)
    (P : SimpleGraph (Cube d × Cube m)) (hP : IsPairingOn (univ \ A) P) (z : Cube m)
    (hunb : ∀ x y, G.Adj x y →
      noiseSum (ind (univ.filter fun w => P.Adj (x, w) (y, w))) z < 1 / 4608)
    (c1 : 64 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) + 256 ≤ m)
    (c2 : 4 * m * (2 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) + 1 + 4 * A.card *
        (2 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) * (2 * m) + 1)) +
      (2 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) + 1 + 4 * A.card *
        (2 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) * (2 * m) + 1)) + 2 * (2 * r) ≤ 2 ^ (m - 3))
    (c3 : 2 * (4 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) +
        2 * (4 * m * (2 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) + 1 + 4 * A.card *
          (2 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) * (2 * m) + 1)) * (2 * A.card)) +
        4 * (2 * (2 * A.card) + 1)) + 8 < 2 ^ (m - 3))
    (c4 : 128 * (9 * (2 * (2 * r + 2 * (4 * m * (2 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) + 1 +
        4 * A.card * (2 * (r + 9 * (2 * K (2 * r) + 8 * K (8 * r)) + 8) * (2 * m) + 1)) * (2 * A.card))))
        + 144) * 4 ^ m ≤ 5 ^ m)
    (c5 : 41472 * (2 * K (2 * r) + 8 * K (8 * r)) * 4 ^ m ≤ 5 ^ m) :
    ∃ F, IsCompanionOn (boxHost d m) (univ \ A) P F := by
  classical
  set L := 2 * K (2 * r) + 8 * K (8 * r) with hL
  set R := r + 9 * L + 8 with hR
  set a := A.card with ha
  set Gq := 2 * R + 1 + 4 * a * (2 * R * (2 * m) + 1) with hGq
  set Gt := 4 * m * Gq * (2 * a) with hGt
  set As := rowSet A
  have hlive : liveSet As univ = univ \ A := liveSet_rowSet A
  have hP' : IsPairingOn (liveSet As univ) P := by rw [hlive]; exact hP
  have hPm := hP.isMatchingGraph
  have hAs : ∀ x, (As x).card ≤ 2 * r := fun x => by rw [card_rowSet]; exact hrow x
  have hm128 : 128 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  -- the plan
  set mk : Cube d → Option (Fin m) := fun x => markAxis (P.comap (rowEmb x))
  obtain ⟨c, X, hcG, hpar, hmark, hout, hXc, hload⟩ := request_plan hO hd
    (fun x k => rowMoment x (As x) k) (fun x => (As x).card) hAs
    (fun x k => abs_rowMoment_le x (As x) k) (fun x k => even_rowMoment_add x (As x) k)
    (sum_rowMoment_eq_zero hbal) mk z
  have hXa : X.card ≤ 2 * a := by rw [sum_card_rowSet] at hXc; exact hXc
  -- guards in every row
  have hguards := fun x => row_guards hm3 x (As x) P hPm Gq (by have := hAs x; omega)
  choose H hH1 hH2 hH3 hH4 using hguards
  set Gend : Finset (Cube d × Cube m) := X.biUnion fun x => (univ : Finset (Fin m × Bool)).biUnion
    fun k => (H x k.1 k.2).biUnion fun g => univ.filter fun v => v ∈ g with hGend
  have hGendc : Gend.card ≤ Gt := by
    refine card_biUnion_le.trans ?_
    calc ∑ x ∈ X, ((univ : Finset (Fin m × Bool)).biUnion fun k => (H x k.1 k.2).biUnion
          fun g => univ.filter fun v => v ∈ g).card ≤ ∑ _x ∈ X, 2 * m * (Gq * 2) := by
          apply sum_le_sum; intro x _
          refine card_biUnion_le.trans ?_
          calc ∑ k : Fin m × Bool, ((H x k.1 k.2).biUnion fun g => univ.filter fun v => v ∈ g).card
              ≤ ∑ _k : Fin m × Bool, Gq * 2 := by
                apply sum_le_sum; intro k _
                refine card_biUnion_le.trans ?_
                calc ∑ g ∈ H x k.1 k.2, (univ.filter fun v => v ∈ g).card ≤ ∑ _g ∈ H x k.1 k.2, 2 :=
                      sum_le_sum fun g _ => card_mem_sym2_le g
                  _ ≤ Gq * 2 := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (hH3 x _ _)
            _ = 2 * m * (Gq * 2) := by
                rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
                  smul_eq_mul]; ring
      _ = X.card * (2 * m * (Gq * 2)) := by rw [sum_const, smul_eq_mul]
      _ ≤ 2 * a * (2 * m * (Gq * 2)) := Nat.mul_le_mul_right _ hXa
      _ = Gt := by rw [hGt]; ring
  have hmemGend : ∀ x ∈ X, ∀ j e, ∀ g ∈ H x j e, ∀ v ∈ g, v ∈ Gend := by
    intro x hx j e g hg v hv
    exact mem_biUnion.mpr ⟨x, hx, mem_biUnion.mpr ⟨(j, e), mem_univ _,
      mem_biUnion.mpr ⟨g, hg, mem_filter.mpr ⟨mem_univ _, hv⟩⟩⟩⟩
  set Mt := univ.filter fun p => ∃ g ∈ Gend, P.Adj g p
  have hMt : Mt.card ≤ Gend.card := by convert card_mates_le hPm Gend
  set Fb : Cube d → Finset (Cube m) := fun y => As y ∪ ((Gend ∪ Mt).filter fun p => p.1 = y).image Prod.snd
  have hFbc : ∀ y, 2 * (Fb y).card ≤ 2 * (2 * r + 2 * Gt) := by
    intro y
    show 2 * (As y ∪ ((Gend ∪ Mt).filter fun p => p.1 = y).image Prod.snd).card ≤ _
    have h1 := card_union_le (As y) (((Gend ∪ Mt).filter fun p => p.1 = y).image Prod.snd)
    have h2 := card_image_le (s := (Gend ∪ Mt).filter fun p => p.1 = y) (f := Prod.snd)
    have h3 := card_filter_le (Gend ∪ Mt) (fun p => p.1 = y)
    have h4 := card_union_le Gend Mt
    have := hAs y
    omega
  have hinFb : ∀ p, p ∈ Gend ∪ Mt → p.2 ∈ Fb p.1 := by
    intro p hp
    exact mem_union_right _ (mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, rfl⟩, rfl⟩)
  have hAFb : ∀ x, As x ⊆ Fb x := fun x => subset_union_left
  have hmemMt : ∀ g ∈ Gend, ∀ p, P.Adj g p → p ∈ Mt := fun g hg p h => mem_filter.mpr ⟨mem_univ _, g, hg, h⟩
  clear_value Fb Mt
  -- the packets
  obtain ⟨D₀, J, hS, hunm, hsub, hdisjF, hcard, hmom, hJ⟩ := packet_realize hHax hm128 c4 c5 As P hP' c z
    (fun x y t h => hG (hcG x y t h).1) (fun x y t h => (hcG x y t h).2)
    (fun x y t h => hunb x y (hcG x y t h).1) hload Fb hAFb hFbc
  -- labels of `Fb` stay live
  have hFbD : ∀ x w, w ∈ Fb x → w ∉ As x → w ∉ D₀ x := by
    intro x w hF hA hD
    exact Finset.disjoint_left.mp (hdisjF x) (mem_sdiff.mpr ⟨hD, hA⟩) hF
  have hJfree : ∀ p, p.2 ∈ Fb p.1 → ¬ ∃ q, J.Adj p q := by
    rintro p hF ⟨q, hq⟩
    exact Finset.disjoint_left.mp (hdisjF p.1) (hJ p q hq) hF
  -- the moments of the new rows
  have hfm : ∀ x k, rowMoment x (D₀ x) k = rowMoment x (As x) k + netMom c x k := hmom
  have hD₀c : ∀ x, (D₀ x).card ≤ 2 * r + 9 * L := by
    intro x; have := hcard x; have := hAs x; have := hload x; omega
  -- reserves of marked phases are nonnegative
  have hunmk : ∀ x ∈ X, ∀ j e, ¬ ReserveOK (D₀ x) j e → mk x ≠ some j := by
    intro x _ j e hok hmk
    apply hok
    exact reserveOK_of_moments (by rw [hfm]; exact hpar x) (by rw [hfm]; exact hmark x j hmk) e
  set P₀ := suppressed (liveSet As univ) P J
  have hP₀ : IsPairingOn (liveSet D₀ univ) P₀ := by rw [← hunm]; exact hS.suppressed_isPairing
  -- guards stay missing
  have hkeep : ∀ x ∈ X, ∀ j e, mk x ≠ some j → ∀ g ∈ H x j e, g ∉ P.edgeSet → g ∉ P₀.edgeSet := by
    intro x hx j e hmk g hg hgP hgP₀
    obtain ⟨-, hrung⟩ := (hH1 x j e hmk).1
    obtain ⟨w, -, hw1, -, rfl⟩ := hrung g hg
    have hu : (x, w) ∈ Gend := hmemGend x hx j e _ hg _ (Sym2.mem_mk_left _ _)
    have hlv : (x, w) ∈ unmatchedBy J (liveSet As univ) :=
      mem_unmatchedBy.mpr ⟨mem_liveSet.mpr ⟨mem_univ _, hw1⟩, hJfree _ (hinFb _ (mem_union_left _ hu))⟩
    have hmt : ∀ u', P.Adj (x, w) u' → ¬ ∃ z, J.Adj u' z := fun u' h =>
      hJfree _ (hinFb _ (mem_union_right _ (hmemMt _ hu u' h)))
    exact hgP ((suppressed_adj_iff hS hlv hmt).mp hgP₀)
  -- the end of the proof
  have aX : ∀ x ∈ X, (D₀ x |>.filter fun w => IsEven w).card = (D₀ x |>.filter fun w => ¬ IsEven w).card ∧
      (D₀ x).card + 8 ≤ 2 * R := fun x hx =>
    ⟨(rowMoment_none_iff x (D₀ x)).mp (by rw [hfm]; exact hpar x), by have := hD₀c x; omega⟩
  have aO : ∀ x, x ∉ X → PhaseBal (D₀ x) ∧ (D₀ x).card + 16 ≤ 2 * R := fun x hx =>
    ⟨(phaseBal_iff_moment x (D₀ x)).mpr fun k => by rw [hfm]; exact hout x hx k,
      by have := hD₀c x; omega⟩
  have aH : ∀ x ∈ X, ∀ j e, ¬ ReserveOK (D₀ x) j e → RowGuards x (D₀ x) j e (H x j e) := by
    intro x hx j e hok
    have hmk := hunmk x hx j e hok
    obtain ⟨hmat, hrung⟩ := (hH1 x j e hmk).1
    refine ⟨hmat, fun g hg => ?_⟩
    obtain ⟨w, hw, hw1, hw2, rfl⟩ := hrung g hg
    have hu := hmemGend x hx j e _ hg _ (Sym2.mem_mk_left _ _)
    have hu' := hmemGend x hx j e _ hg _ (Sym2.mem_mk_right _ _)
    have hF1 : w ∈ Fb x := hinFb (x, w) (mem_union_left _ hu)
    have hF2 : flip j w ∈ Fb x := hinFb (x, flip j w) (mem_union_left _ hu')
    exact ⟨w, hw, hFbD x w hF1 hw1, hFbD x _ hF2 hw2, rfl⟩
  have aHd : ∀ x ∈ X, ∀ j e j' e', ¬ ReserveOK (D₀ x) j e → ¬ ReserveOK (D₀ x) j' e' →
      ∀ g₁ ∈ H x j e, ∀ g₂ ∈ H x j' e', ((j, e) ≠ (j', e') ∨ g₁ ≠ g₂) → ∀ v ∈ g₁, v ∉ g₂ :=
    fun x hx j e j' e' h1 h2 => hH2 x j e j' e' (hunmk x hx j e h1) (hunmk x hx j' e' h2)
  have aG : ∀ x ∈ X, ∀ j e, ¬ ReserveOK (D₀ x) j e → ∀ g ∈ H x j e, ∀ v ∈ g, v ∈ Gend :=
    fun x hx j e _ g hg v hv => hmemGend x hx j e g hg v hv
  have aroom : 2 * (4 * R + 2 * Gend.card + 4 * (2 * X.card + 1)) + 8 < 2 ^ (m - 3) := by
    have h1 : 2 * (4 * R + 2 * Gend.card + 4 * (2 * X.card + 1)) + 8 ≤
        2 * (4 * R + 2 * Gt + 4 * (2 * (2 * a) + 1)) + 8 := by omega
    exact lt_of_le_of_lt h1 c3
  have ainv : ∀ x ∈ X, ∀ j e, ¬ ReserveOK (D₀ x) j e →
      2 * R + 1 + 2 * X.card * (2 * R * (2 * m) + 1) ≤ ((H x j e).filter fun g => g ∉ P₀.edgeSet).card := by
    intro x hx j e hok
    have hmk := hunmk x hx j e hok
    have h1 := (hH1 x j e hmk).2
    have h2 : ((H x j e).filter fun g => g ∉ P.edgeSet).card ≤
        ((H x j e).filter fun g => g ∉ P₀.edgeSet).card := by
      apply card_le_card
      intro g hg
      obtain ⟨hgH, hgP⟩ := mem_filter.mp hg
      exact mem_filter.mpr ⟨hgH, hkeep x hx j e hmk g hgH hgP⟩
    have h3 : 2 * X.card * (2 * R * (2 * m) + 1) ≤ 4 * a * (2 * R * (2 * m) + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 2 * R + 1 + 2 * X.card * (2 * R * (2 * m) + 1) ≤ Gq := by rw [hGq]; omega
    exact h4.trans (h1.trans h2)
  obtain ⟨F₀, hF₀⟩ := t11_finish hFink hFM c1 X D₀ aX aO H aH aHd Gend aG aroom P₀ hP₀ ainv
  rw [← hunm] at hF₀
  have := hS.expand hF₀
  rw [hlive] at this
  exact ⟨_, this⟩

end X1362
