import X1362.Coords

/-!
# Survivor assembly: light coordinates

`X1362-proof.md` l. 2711–2716. A variant of `choose_coords` that also keeps a
set `Hv` of heavy axes out of the buffer `O` (**`choose_coords_light`**).
For a matching `M` of `Q_n` the heavy axes (more than `λ 2^n` matched
vertices in direction `i`) number at most `1/λ` (**`card_heavyAx_le`**): each
matched vertex lies on one `M`-edge, which has one direction.
-/

namespace X1362

open Finset

variable {n : ℕ}

/-- **The coordinate sets, avoiding heavy axes.** -/
theorem choose_coords_light (j : Fin n) (D t : ℕ) (Hv : Finset (Fin n))
    (h : D + t + 1 + Hv.card ≤ n) :
    ∃ (Ob O : Finset (Fin n)) (_ : Ob ⊆ O) (j₀ : Fin (n - O.card)),
      j ∉ O ∧ Hv ∩ O = ∅ ∧ Ob.card = D ∧ O.card = D + t ∧ inO O j₀ = j := by
  classical
  have hS : D + t ≤ ((univ \ Hv).erase j).card := by
    have h1 : (univ \ Hv).card = n - Hv.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h2 := pred_card_le_card_erase (s := univ \ Hv) (a := j)
    omega
  obtain ⟨O, hOS, hOc⟩ := exists_subset_card_eq hS
  obtain ⟨Ob, hObO, hObc⟩ := exists_subset_card_eq (show D ≤ O.card by omega)
  have hj : j ∉ O := fun h => by simpa using hOS h
  have hHv : Hv ∩ O = ∅ := by
    rw [← disjoint_iff_inter_eq_empty, disjoint_right]
    intro i hi
    have := hOS hi
    simp only [mem_erase, mem_sdiff, mem_univ, true_and] at this
    exact this.2
  obtain ⟨j₀, hj₀⟩ := inO_surj O hj
  exact ⟨Ob, O, hObO, j₀, hj, hHv, hObc, hOc, hj₀⟩

lemma flip_inj_dir {i i' : Fin n} {x : Cube n} (h : flip i x = flip i' x) : i = i' := by
  by_contra hne
  have := congrFun h i
  rw [flip_apply_self, flip_apply_ne hne] at this
  simp at this

open Classical in
/-- The number of `M`-matched vertices in direction `i`. -/
noncomputable def mDirCount (M : (cubeGraph n).Subgraph) (i : Fin n) : ℕ :=
  (univ.filter fun x : Cube n => M.Adj x (flip i x)).card

open Classical in
/-- The heavy axes: more than `λ 2^n` matched vertices in that direction. -/
noncomputable def heavyAx (M : (cubeGraph n).Subgraph) (lam : ℝ) : Finset (Fin n) :=
  univ.filter fun i => (mDirCount M i : ℝ) > lam * 2 ^ n

lemma mem_heavyAx {M : (cubeGraph n).Subgraph} {lam : ℝ} {i : Fin n} :
    i ∈ heavyAx M lam ↔ (mDirCount M i : ℝ) > lam * 2 ^ n := by
  classical simp [heavyAx]

/-- **Each matched vertex has one direction**: `Σ_i #{x | M.Adj x (flip i x)} ≤ 2^n`. -/
theorem sum_mDirCount_le {M : (cubeGraph n).Subgraph} (hM : M.IsMatching) :
    ∑ i, mDirCount M i ≤ 2 ^ n := by
  classical
  have hx : ∀ x : Cube n, (univ.filter fun i : Fin n => M.Adj x (flip i x)).card ≤ 1 := by
    intro x
    apply card_le_one.mpr
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact flip_inj_dir ((hM (M.edge_vert ha')).unique ha' hb')
  calc ∑ i, mDirCount M i
      = ∑ i : Fin n, ∑ x : Cube n, (if M.Adj x (flip i x) then 1 else 0) := by
        refine sum_congr rfl fun i _ => ?_
        unfold mDirCount
        rw [card_filter]
    _ = ∑ x : Cube n, ∑ i : Fin n, (if M.Adj x (flip i x) then 1 else 0) := sum_comm
    _ = ∑ x : Cube n, (univ.filter fun i : Fin n => M.Adj x (flip i x)).card := by
        refine sum_congr rfl fun x _ => ?_
        rw [card_filter]
    _ ≤ ∑ _x : Cube n, 1 := sum_le_sum fun x _ => hx x
    _ = 2 ^ n := by rw [sum_const, smul_eq_mul, mul_one, card_cube]

/-- **At most `1/λ` heavy axes.** -/
theorem card_heavyAx_le {M : (cubeGraph n).Subgraph} (hM : M.IsMatching) {lam : ℝ} (hlam : 0 < lam) :
    ((heavyAx M lam).card : ℝ) ≤ 1 / lam := by
  have hsum : ((heavyAx M lam).card : ℝ) * (lam * 2 ^ n) ≤ 2 ^ n := by
    calc ((heavyAx M lam).card : ℝ) * (lam * 2 ^ n)
        = ∑ _i ∈ heavyAx M lam, lam * 2 ^ n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ heavyAx M lam, (mDirCount M i : ℝ) :=
          sum_le_sum fun i hi => (mem_heavyAx.mp hi).le
      _ ≤ ∑ i, (mDirCount M i : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
      _ = ((∑ i, mDirCount M i : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ 2 ^ n := by exact_mod_cast sum_mDirCount_le hM
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [le_div_iff₀ hlam]
  have : ((heavyAx M lam).card : ℝ) * lam * 2 ^ n ≤ 1 * 2 ^ n := by linarith
  exact le_of_mul_le_mul_right this h2

/-- **Light axes.** -/
theorem light_of_not_heavy {M : (cubeGraph n).Subgraph} {lam : ℝ} {i : Fin n}
    (hi : i ∉ heavyAx M lam) : (mDirCount M i : ℝ) ≤ lam * 2 ^ n := by
  rw [mem_heavyAx] at hi; exact not_lt.mp hi

open Classical in
lemma mDirCount_eq (M : (cubeGraph n).Subgraph) (i : Fin n) (P : Cube n → Prop) [DecidablePred P]
    (hP : ∀ x, P x ↔ M.Adj x (flip i x)) :
    (univ.filter P).card = mDirCount M i := by
  unfold mDirCount; congr 1; ext x; simp [hP]

end X1362
