import X1362.ConnectBlocks

/-!
# Blocks along the Gray path

`guarded-pure-deletions.md` l. 133–136. Along the outer Gray path, each
exceptional row (a row of `X`) is its own block, and each maximal interval of
other rows is one block. A block is named by its representative: the
exceptional row itself, or the first row of the interval. There are at most
`2|X| + 1` blocks.
-/

namespace X1362

open SimpleGraph Finset

variable {d : ℕ}

/-- The `k`-th row of the Gray path. -/
def rowAt (d k : ℕ) : Cube d := (grayList d).getD k (fun _ => false)

lemma rowAt_eq {k : ℕ} (hk : k < (grayList d).length) : rowAt d k = (grayList d)[k] :=
  List.getD_eq_getElem _ _ hk

lemma grayIdx_rowAt {k : ℕ} (hk : k < (grayList d).length) : grayIdx (rowAt d k) = k := by
  rw [rowAt_eq hk]; exact grayIdx_get k hk

lemma rowAt_grayIdx (x : Cube d) : rowAt d (grayIdx x) = x := by
  rw [rowAt_eq (grayIdx_lt x)]; exact gray_get_idx x

/-- **Gray sets closed under predecessors are connected.** -/
theorem grayOn_connected_of_pred (S : Finset (Cube d)) {r : Cube d} (hr : r ∈ S)
    (hpred : ∀ x ∈ S, x ≠ r → ∃ y ∈ S, grayIdx y + 1 = grayIdx x) : (grayOn S).Connected := by
  have key : ∀ n, ∀ x (hx : x ∈ S), grayIdx x = n → (grayOn S).Reachable ⟨x, hx⟩ ⟨r, hr⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x hx hn
    by_cases hxr : x = r
    · subst hxr; rfl
    obtain ⟨y, hy, hyx⟩ := hpred x hx hxr
    refine (Adj.reachable ?_).trans (ih _ (by omega) y hy rfl)
    show (grayG d).Adj x y
    exact Or.inr hyx
  haveI : Nonempty S := ⟨⟨r, hr⟩⟩
  exact ⟨fun a b => (key _ a.1 a.2 rfl).trans (key _ b.1 b.2 rfl).symm⟩

variable (X : Finset (Cube d))

/-- An interval may start at index `k`. -/
def StartAt (k : ℕ) : Prop := k = 0 ∨ rowAt d (k - 1) ∈ X

instance (k : ℕ) : Decidable (StartAt X k) := by unfold StartAt; infer_instance

/-- The start of the interval through `x`. -/
def startIdx (x : Cube d) : ℕ := Nat.findGreatest (StartAt X) (grayIdx x)

/-- The representative of the block of `x`. -/
def blkRep (x : Cube d) : Cube d := if x ∈ X then x else rowAt d (startIdx X x)

variable {X}

lemma startAt_startIdx (x : Cube d) : StartAt X (startIdx X x) :=
  Nat.findGreatest_spec (Nat.zero_le _) (Or.inl rfl)

lemma startIdx_le (x : Cube d) : startIdx X x ≤ grayIdx x := Nat.findGreatest_le _

lemma startIdx_lt (x : Cube d) : startIdx X x < (grayList d).length :=
  lt_of_le_of_lt (startIdx_le x) (grayIdx_lt x)

lemma rowAt_start_notMem {x : Cube d} (hx : x ∉ X) : rowAt d (startIdx X x) ∉ X := by
  by_cases h : startIdx X x = grayIdx x
  · rw [h, rowAt_grayIdx]; exact hx
  · have hlt : startIdx X x < startIdx X x + 1 := Nat.lt_succ_self _
    have := Nat.findGreatest_is_greatest hlt (by have := startIdx_le (X := X) x; omega)
    unfold StartAt at this
    simp only [Nat.add_sub_cancel, not_or] at this
    exact this.2

lemma startIdx_rowAt_start (x : Cube d) : startIdx X (rowAt d (startIdx X x)) = startIdx X x := by
  have h1 := grayIdx_rowAt (startIdx_lt (X := X) x)
  have h2 := startAt_startIdx (X := X) x
  unfold startIdx at h1 h2 ⊢
  rw [h1]
  exact Nat.findGreatest_eq h2

lemma blkRep_of_mem {x : Cube d} (hx : x ∈ X) : blkRep X x = x := by
  unfold blkRep; rw [if_pos hx]

lemma blkRep_of_notMem {x : Cube d} (hx : x ∉ X) : blkRep X x = rowAt d (startIdx X x) := by
  unfold blkRep; rw [if_neg hx]

lemma blkRep_notMem {x : Cube d} (hx : x ∉ X) : blkRep X x ∉ X := by
  rw [blkRep_of_notMem hx]; exact rowAt_start_notMem hx

lemma blkRep_idem (x : Cube d) : blkRep X (blkRep X x) = blkRep X x := by
  by_cases hx : x ∈ X
  · rw [blkRep_of_mem hx, blkRep_of_mem hx]
  · rw [blkRep_of_notMem hx, blkRep_of_notMem (rowAt_start_notMem hx), startIdx_rowAt_start]

variable (X)

/-- Block representatives. -/
abbrev GrayRep := {r : Cube d // blkRep X r = r}

/-- The block of a representative. -/
def grayBlk (i : GrayRep X) : Finset (Cube d) := univ.filter fun x => blkRep X x = i.1

/-- The block of a row. -/
def grayBlkOf (x : Cube d) : GrayRep X := ⟨blkRep X x, blkRep_idem x⟩

variable {X}

lemma mem_grayBlkOf (x : Cube d) : x ∈ grayBlk X (grayBlkOf X x) := by
  unfold grayBlk grayBlkOf; exact mem_filter.mpr ⟨mem_univ _, rfl⟩

lemma grayBlk_disjoint (i j : GrayRep X) (h : i ≠ j) : Disjoint (grayBlk X i) (grayBlk X j) := by
  rw [Finset.disjoint_left]
  intro x hi hj
  simp only [grayBlk, mem_filter, mem_univ, true_and] at hi hj
  exact h (Subtype.ext (hi.symm.trans hj))

lemma grayBlk_nonempty (i : GrayRep X) : (grayBlk X i).Nonempty :=
  ⟨i.1, by simp [grayBlk, i.2]⟩

/-- An exceptional block is its row. -/
lemma grayBlk_of_mem (i : GrayRep X) (hi : i.1 ∈ X) : grayBlk X i = {i.1} := by
  ext x
  simp only [grayBlk, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    by_cases hx : x ∈ X
    · rw [blkRep_of_mem hx] at h; exact h
    · exact absurd (h ▸ hi) (blkRep_notMem hx)
  · rintro rfl; exact blkRep_of_mem hi

/-- **An ordinary block is a connected Gray set.** -/
theorem grayBlk_connected (i : GrayRep X) (hi : i.1 ∉ X) : (grayOn (grayBlk X i)).Connected := by
  have hr : i.1 ∈ grayBlk X i := by simp [grayBlk, i.2]
  apply grayOn_connected_of_pred _ hr
  intro x hx hxr
  simp only [grayBlk, mem_filter, mem_univ, true_and] at hx
  have hxX : x ∉ X := by
    intro h; rw [blkRep_of_mem h] at hx; exact hxr hx
  rw [blkRep_of_notMem hxX] at hx
  have hs : startIdx X x = grayIdx i.1 := by rw [← hx, grayIdx_rowAt (startIdx_lt x)]
  have hne : startIdx X x ≠ grayIdx x := by
    intro h; apply hxr; rw [← hx, h, rowAt_grayIdx]
  have hlt : startIdx X x < grayIdx x := lt_of_le_of_ne (startIdx_le x) hne
  have hns := Nat.findGreatest_is_greatest hlt le_rfl
  unfold StartAt at hns
  push Not at hns
  obtain ⟨h0, hpX⟩ := hns
  have hlen : grayIdx x - 1 < (grayList d).length := by have := grayIdx_lt x; omega
  refine ⟨rowAt d (grayIdx x - 1), ?_, by rw [grayIdx_rowAt hlen]; omega⟩
  simp only [grayBlk, mem_filter, mem_univ, true_and]
  rw [blkRep_of_notMem hpX, ← hx]
  congr 1
  unfold startIdx
  rw [grayIdx_rowAt hlen]
  have e : grayIdx x = grayIdx x - 1 + 1 := by omega
  have := Nat.findGreatest_of_not (P := StartAt X) (n := grayIdx x - 1)
    (by rw [← e]; unfold StartAt; push Not; exact ⟨h0, hpX⟩)
  rw [← e] at this
  exact this.symm

/-- **At most `2|X| + 1` blocks.** -/
theorem card_grayRep_le : Fintype.card (GrayRep X) ≤ 2 * X.card + 1 := by
  classical
  rw [Fintype.card_subtype]
  have hsub : (univ.filter fun r : Cube d => blkRep X r = r) ⊆
      X ∪ insert (rowAt d 0) (X.image fun y => rowAt d (grayIdx y + 1)) := by
    intro r hr
    have hr' := (mem_filter.mp hr).2
    by_cases hX : r ∈ X
    · exact mem_union_left _ hX
    · refine mem_union_right _ ?_
      rw [blkRep_of_notMem hX] at hr'
      have hs : startIdx X r = grayIdx r := by
        rw [← grayIdx_rowAt (startIdx_lt r), hr']
      have := startAt_startIdx (X := X) r
      rw [hs] at this
      rcases this with h0 | hp
      · rw [mem_insert]; left; rw [← h0, rowAt_grayIdx]
      · rw [mem_insert]; right
        refine mem_image.mpr ⟨_, hp, ?_⟩
        have hlen : grayIdx r - 1 < (grayList d).length := by have := grayIdx_lt r; omega
        rw [grayIdx_rowAt hlen]
        have hpos : 0 < grayIdx r := by
          by_contra h0
          have : grayIdx r = 0 := by omega
          apply hX
          have e : grayIdx r - 1 = grayIdx r := by omega
          rw [e, rowAt_grayIdx] at hp; exact hp
        rw [show grayIdx r - 1 + 1 = grayIdx r by omega, rowAt_grayIdx]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := card_insert_le (rowAt d 0) (X.image fun y => rowAt d (grayIdx y + 1))
  have := card_image_le (s := X) (f := fun y => rowAt d (grayIdx y + 1))
  omega

end X1362
