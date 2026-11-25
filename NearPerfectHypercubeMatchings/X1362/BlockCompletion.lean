import X1362.OrdinaryCell

/-!
# Completing the connected block pairing

`guarded-pure-deletions.md` l. 186–206. The rows of `Q_d □ Q_m` are grouped
into blocks. An exceptional block is a single row, and its guards lie in its
unmarked phases. An ordinary block is a Gray interval of purely deleted,
phase-balanced rows. If the crossing graph of a pairing on the blocks is
connected and every unmarked phase still has
`q = 2R + 1 + (k-1)(4mR + 1)` missing guards, guard-preserving elimination
(`glue_auxT`, blocker threshold `t = 2R`, at most `s = 2m` forbidden sets per
cell) gives a companion in the box host.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

lemma even_card_sdiff_of_parity (hm : 1 ≤ m) {D : Finset (Cube m)}
    (hpar : (D.filter fun x => IsEven x).card = (D.filter fun x => ¬ IsEven x).card) :
    Even (univ \ D).card := by
  rw [card_sdiff_of_subset (subset_univ _), card_cube]
  have hs := card_filter_add_card_filter_not (s := D) (fun x => IsEven x)
  have h2 : Even (2 ^ m) := (Nat.even_pow' (by omega)).mpr even_two
  have hD : Even D.card := ⟨(D.filter fun x => IsEven x).card, by omega⟩
  have hle : D.card ≤ 2 ^ m := by rw [← card_cube]; exact card_le_univ _
  exact (Nat.even_sub hle).mpr (by simp [h2, hD])

lemma even_card_liveSet (hm : 1 ≤ m) (D : Cube d → Finset (Cube m)) (S : Finset (Cube d))
    (hpar : ∀ x ∈ S, (D x |>.filter fun x => IsEven x).card = (D x |>.filter fun x => ¬ IsEven x).card) :
    Even (liveSet D S).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have : liveSet D (∅ : Finset (Cube d)) = ∅ := by ext p; simp [mem_liveSet]
    rw [this]; simp
  | insert b A hb ih =>
    rw [liveSet_insert, card_union_of_disjoint (liveSet_disjoint D hb), liveSet_single, card_map]
    exact (ih fun x hx => hpar x (mem_insert_of_mem hx)).add
      (even_card_sdiff_of_parity hm (hpar b (mem_insert_self b A)))

/-- The forbidden sets of a block: the guard sets of its unmarked phases. -/
noncomputable def blockForb {ι : Type*} (exc : ι → Prop) [DecidablePred exc] (xr : ι → Cube d)
    (D : Cube d → Finset (Cube m)) (H : ι → Fin m → Bool → Finset (Sym2 (Cube d × Cube m)))
    (i : ι) : Finset (Finset (Sym2 (Cube d × Cube m))) :=
  if exc i then ((univ : Finset (Fin m × Bool)).filter fun p => ¬ ReserveOK (D (xr i)) p.1 p.2).image
    (fun p => H i p.1 p.2) else ∅

lemma mem_blockForb {ι : Type*} {exc : ι → Prop} [DecidablePred exc] {xr : ι → Cube d}
    {D : Cube d → Finset (Cube m)} {H : ι → Fin m → Bool → Finset (Sym2 (Cube d × Cube m))} {i : ι}
    {K : Finset (Sym2 (Cube d × Cube m))} :
    K ∈ blockForb exc xr D H i ↔ exc i ∧ ∃ j e, ¬ ReserveOK (D (xr i)) j e ∧ K = H i j e := by
  classical
  unfold blockForb
  split_ifs with h
  · simp only [mem_image, mem_filter, mem_univ, true_and, Prod.exists, h]
    constructor
    · rintro ⟨j, e, hok, rfl⟩; exact ⟨j, e, hok, rfl⟩
    · rintro ⟨j, e, hok, rfl⟩; exact ⟨j, e, hok, rfl⟩
  · simp [h]

open Classical in
/-- **Completing the connected block pairing** (l. 186–206). -/
theorem block_completion (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {R : ℕ}
    (hm : 64 * R + 256 ≤ m) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (blk : ι → Finset (Cube d)) (hdisj : ∀ i j, i ≠ j → Disjoint (blk i) (blk j))
    (D : Cube d → Finset (Cube m)) (exc : ι → Prop) [DecidablePred exc] (xr : ι → Cube d)
    (hexc : ∀ i, exc i → blk i = {xr i} ∧
      (D (xr i) |>.filter fun x => IsEven x).card = (D (xr i) |>.filter fun x => ¬ IsEven x).card ∧
      (D (xr i)).card ≤ 2 * R)
    (hord : ∀ i, ¬ exc i → (grayOn (blk i)).Connected ∧
      ∀ x ∈ blk i, PhaseBal (D x) ∧ (D x).card + 8 ≤ 2 * R)
    (H : ι → Fin m → Bool → Finset (Sym2 (Cube d × Cube m)))
    (hH : ∀ i, exc i → ∀ j e, ¬ ReserveOK (D (xr i)) j e → RowGuards (xr i) (D (xr i)) j e (H i j e))
    (hHdisj : ∀ i, exc i → ∀ j e j' e', ¬ ReserveOK (D (xr i)) j e → ¬ ReserveOK (D (xr i)) j' e' →
      ∀ g₁ ∈ H i j e, ∀ g₂ ∈ H i j' e', ((j, e) ≠ (j', e') ∨ g₁ ≠ g₂) → ∀ v ∈ g₁, v ∉ g₂)
    (P : SimpleGraph (Cube d × Cube m))
    (hP : IsPairingOn ((univ : Finset ι).biUnion fun i => liveSet D (blk i)) P)
    (hconn : (crossGraph P (fun i => liveSet D (blk i)) univ).Connected)
    (hinv : ∀ i, exc i → ∀ j e, ¬ ReserveOK (D (xr i)) j e →
      2 * R + 1 + (Fintype.card ι - 1) * (2 * R * (2 * m) + 1) ≤
        ((H i j e).filter fun g => g ∉ P.edgeSet).card) :
    ∃ F, IsCompanionOn (boxHost d m) ((univ : Finset ι).biUnion fun i => liveSet D (blk i)) P F := by
  classical
  set cell : ι → Finset (Cube d × Cube m) := fun i => liveSet D (blk i)
  set forb := blockForb exc xr D H
  have hm1 : 1 ≤ m := by omega
  have hS : GluingSetupT (boxHost d m) cell forb (2 * m) (2 * R) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro p hpi hpj
      rw [mem_liveSet] at hpi hpj
      exact Finset.disjoint_left.mp (hdisj i j hij) hpi.1 hpj.1
    · intro i
      apply even_card_liveSet hm1
      intro x hx
      by_cases hi : exc i
      · obtain ⟨hb, hpar, -⟩ := hexc i hi
        rw [hb, mem_singleton] at hx; subst hx; exact hpar
      · exact ((hord i hi).2 x hx).1.1
    · intro i
      unfold forb blockForb
      split_ifs
      · refine card_image_le.trans ((card_filter_le _ _).trans ?_)
        rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
      · simp
    · intro i L hL hgd
      by_cases hi : exc i
      · obtain ⟨hb, hpar, hcard⟩ := hexc i hi
        have hcell : cell i = (univ \ D (xr i)).map (rowEmb (xr i)) := by
          simp only [cell, hb]; exact liveSet_single D (xr i)
        rw [hcell] at hL ⊢
        exact exceptional_cell hFink hFM (xr i) (D (xr i)) hpar hcard hm (H i) (hH i hi) L hL
          (fun j e hok => hgd _ (mem_blockForb.mpr ⟨hi, j, e, hok, rfl⟩))
      · obtain ⟨hcon, hrow⟩ := hord i hi
        exact ordinary_cell hFink hFM hm (blk i) hcon D (fun x hx => (hrow x hx).1)
          (fun x hx => (hrow x hx).2) L hL
  have hfam : GuardFamily cell forb fun _ K => K := by
    refine ⟨fun _ _ _ => subset_refl _, ?_, ?_⟩
    · intro i K hK g hg v hv
      obtain ⟨hi, j, e, hok, rfl⟩ := mem_blockForb.mp hK
      obtain ⟨hb, -, -⟩ := hexc i hi
      obtain ⟨-, hrung⟩ := hH i hi j e hok
      obtain ⟨w, -, hw1, hw2, rfl⟩ := hrung g hg
      simp only [cell, hb, mem_liveSet, mem_singleton]
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨rfl, hw1⟩
      · exact ⟨rfl, hw2⟩
    · intro i K₁ hK₁ K₂ hK₂ g₁ hg₁ g₂ hg₂ hne
      obtain ⟨hi, j, e, hok, rfl⟩ := mem_blockForb.mp hK₁
      obtain ⟨-, j', e', hok', rfl⟩ := mem_blockForb.mp hK₂
      refine hHdisj i hi j e j' e' hok hok' g₁ hg₁ g₂ hg₂ ?_
      rcases hne with h | h
      · left; rintro ⟨⟩; exact h rfl
      · exact Or.inr h
  have hcardι : (univ : Finset ι).card = (Fintype.card ι - 1) + 1 := by
    rw [card_univ]; have := Fintype.card_pos (α := ι); omega
  have hginv : GuardInv forb (fun _ K => K) univ P
      (2 * R + 1 + (Fintype.card ι - 1) * (2 * R * (2 * m) + 1)) := by
    intro i _ K hK
    obtain ⟨hi, j, e, hok, rfl⟩ := mem_blockForb.mp hK
    exact hinv i hi j e hok
  obtain ⟨F, hF, -⟩ := glue_auxT hS hfam _ univ P hcardι hP hconn hginv
  exact ⟨F, hF⟩

end X1362
