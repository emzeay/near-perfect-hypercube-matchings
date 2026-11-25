import X1362.ClockCorrect

/-!
# The clock opening in the box

`clock-opening.md`, the whole section. From `ClockIn` the opening and the
phase corrections give a path forest whose ends are the live labels of the
surviving rows, with at most two faults per row, all inner moments and the
parity balanced, few faults overall, and few new pairs in each outer
direction.
-/

namespace X1362

open Finset SimpleGraph

variable {d m : ℕ}

open Classical in
lemma sum_compl_liveU (U : Finset (Cube d)) (A : Cube d → Finset (Cube m)) (f : Cube d × Cube m → ℤ) :
    ∑ q ∈ (liveU U A)ᶜ, f q =
      ∑ x, if x ∈ U then ∑ w, f (x, w) else ∑ w ∈ A x, f (x, w) := by
  have e : (liveU U A)ᶜ = univ.filter fun q : Cube d × Cube m => q.1 ∈ U ∨ q.2 ∈ A q.1 := by
    ext q; simp [mem_liveU, or_iff_not_imp_left]
  rw [e, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl; intro x _
  split_ifs with hx
  · simp [hx]
  · simp only [hx, false_or]
    rw [sum_ite_mem, univ_inter]

open Classical in
/-- The interior moments are the moments of the faults of the surviving rows. -/
lemma compl_moment_eq (hm : 2 ≤ m) (U : Finset (Cube d)) (A : Cube d → Finset (Cube m))
    (k : Option (Fin m)) :
    ∑ q ∈ (liveU U A)ᶜ, moment q.1 q.2 k = ∑ x : SurvRow U, rowMoment x.1 (A x.1) k := by
  rw [sum_compl_liveU]
  simp only [sum_row_moment hm, ite_self]
  rw [← sum_survRow]
  apply sum_congr rfl; intro x _
  by_cases hx : x ∈ U
  · simp [hx]
  · simp [hx, rowMoment]

lemma abs_mDef_le (hm : 2 ≤ m) (U : Finset (Cube d)) (A : Cube d → Finset (Cube m)) (i : Fin m) :
    (mDef U A i).natAbs ≤ ∑ x, (A x).card := by
  classical
  unfold mDef
  rw [sum_compl_liveU]
  simp only [sum_row_moment hm]
  calc (∑ x, if x ∈ U then (0 : ℤ) else ∑ w ∈ A x, moment x w (some i)).natAbs
      ≤ ∑ x, (if x ∈ U then (0 : ℤ) else ∑ w ∈ A x, moment x w (some i)).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ x, (A x).card := by
        apply sum_le_sum; intro x _
        split_ifs
        · simp
        · refine (Int.natAbs_sum_le _ _).trans ?_
          calc ∑ w ∈ A x, (moment x w (some i)).natAbs ≤ ∑ _w ∈ A x, 1 := by
                apply sum_le_sum; intro w _
                rcases moment_cases x w (some i) with h | h <;> rw [h] <;> simp
            _ = (A x).card := by simp

lemma liveU_congr {U : Finset (Cube d)} {A A' : Cube d → Finset (Cube m)} (h : ∀ x, x ∉ U → A x = A' x) :
    liveU U A = liveU U A' := by
  ext q; rw [mem_liveU, mem_liveU]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h q.1 h1]; exact h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h q.1 h1]; exact h2⟩

variable {Fp P : SimpleGraph (Cube d × Cube m)} {W : Finset (Cube d × Cube m)}
  {U Rv : Finset (Cube d)} {J : Finset (Fin m)} {w : Cube d × Cube m → Cube d × Cube m → ℝ}
  {η ε₀ : ℝ} {g : ℕ}

open Classical in
/-- **The clock opening.** -/
theorem clock_open_box (hHax : HaxellIT) (hm : 2 ≤ m) (h : ClockIn Fp P W U Rv J w η ε₀ g) {L : ℕ}
    [NeZero L] {τ : ℝ} (hη : 0 < η) (hε : 0 ≤ ε₀) (hτκ : 2 ^ m * η < τ)
    (hL : Real.exp 1 * Real.exp (-(τ - 2 ^ m * η) ^ 2 / η) *
      ((((1 + (d + m) + (d + m) + 2 ^ m + 2 ^ m * (d + m)) * (6 + 2 * (d + m) + 4 * (d + m)) : ℕ) : ℝ)
        + 2) ≤ 1)
    (h2τ : 2 * τ ≤ 1 / (2 * L) * ε₀) (h3τ : 3 * τ ≤ 1 / (2 * L))
    (hnum : 2 * (4 * (2 ^ m * (d * d)) + 8 * (d * d) + 1) ≤ L * (g * (g - 3)))
    (havail : ∀ i, i ∉ J → ∀ s : ℤ, (s = 1 ∨ s = -1) →
      8 * (m + 1) * (W.filter fun q => q.1 ∈ U).card < (rowsAvail P U i s).card) :
    ∃ (Fp' P' : SimpleGraph (Cube d × Cube m)) (A : Cube d → Finset (Cube m)),
      PathData Fp' P' (liveU U A) ∧ Fp ≤ Fp' ∧ Fp' ≤ boxHost d m ∧
      (∀ x, x ∉ U → (A x).card ≤ 2) ∧
      (∀ k, ∑ x : SurvRow U, rowMoment x.1 (A x.1) k = 0) ∧
      ∑ x, (A x).card ≤ 4 * (m + 1) * (W.filter fun q => q.1 ∈ U).card ∧
      ∀ i, pairsDir P' i ≤ pairsDir P i + 8 * (m + 1) * (W.filter fun q => q.1 ∈ U).card := by
  obtain ⟨Fp1, P1, A1, Tch, hPD1, hle1, hle1', hA1, hbal1, hTch, hint1, hnew1⟩ :=
    clock_stage1 hHax h hη hε hτκ hL h2τ h3τ hnum
  set a := (W.filter fun q => q.1 ∈ U).card
  choose! m0 hm0 using fun q (hq : q ∈ W) => h.path.pairing.exists hq
  set A1' : Cube d → Finset (Cube m) := fun x => if x ∈ U then ∅ else A1 x
  have hlive : liveU U A1 = liveU U A1' := liveU_congr fun x hx => by simp [A1', hx]
  set Bad0 := Tch ∪ Tch.image m0
  have hBad0 : Bad0.card ≤ 8 * a := by
    show (Tch ∪ Tch.image m0).card ≤ 8 * a
    have := card_union_le Tch (Tch.image m0)
    have := card_image_le (s := Tch) (f := m0)
    omega
  have hint : ∀ x, x ∉ U → ∀ w ∈ A1' x, (x, w) ∈ Bad0 := by
    intro x hx w' hw'
    simp only [A1', if_neg hx] at hw'
    exact mem_union_left _ (hint1 x hx w' hw')
  have hpairs : ∀ p q, P1.Adj p q → P.Adj p q ∨ p ∈ Bad0 := by
    intro p q hpq
    by_cases hP : P.Adj p q
    · exact Or.inl hP
    · obtain ⟨p', hpp', hp'⟩ := hnew1 p q hpq hP
      have hp'W : p' ∈ W := h.path.pairing.mem_right hpp'
      have : p = m0 p' := h.path.pairing.eq hpp'.symm (hm0 p' hp'W)
      exact Or.inr (mem_union_right _ (mem_image.mpr ⟨p', hp', this.symm⟩))
  have hS1 : ∑ x, (A1' x).card ≤ 4 * a := by
    have hc : (univ.filter fun q : Cube d × Cube m => q.2 ∈ A1' q.1).card = ∑ x, (A1' x).card := by
      rw [card_filter, Fintype.sum_prod_type]
      apply sum_congr rfl; intro x _
      rw [← card_filter]; congr 1; ext w'; simp
    have hsub : (univ.filter fun q : Cube d × Cube m => q.2 ∈ A1' q.1) ⊆ Tch := by
      intro q hq
      have hq' := (mem_filter.mp hq).2
      by_cases hx : q.1 ∈ U
      · simp [A1', hx] at hq'
      · simp only [A1', if_neg hx] at hq'
        exact hint1 q.1 hx q.2 hq'
    have := card_le_card hsub
    omega
  set μ0 := ∑ i, (mDef U A1' i).natAbs
  have hμ0 : μ0 ≤ m * (4 * a) := by
    calc μ0 ≤ ∑ _i : Fin m, ∑ x, (A1' x).card := sum_le_sum fun i _ => abs_mDef_le hm U A1' i
      _ = m * ∑ x, (A1' x).card := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ m * (4 * a) := Nat.mul_le_mul_left _ hS1
  have hK : Bad0.card + 2 * μ0 ≤ 8 * (m + 1) * a := by nlinarith
  rw [hlive] at hPD1
  obtain ⟨Fp2, P2, A2, Bad2, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    clock_correct hm P (8 * (m + 1) * a) havail μ0 Fp1 P1 A1' Bad0 hPD1 hle1'
      (fun x hx => by simp only [A1', if_neg hx]; exact hA1 x hx) hint hpairs
      (fun k hk => by rw [← hlive]; exact hbal1 k hk) rfl hK
  refine ⟨Fp2, P2, A2, h1, hle1.trans h2, h3, h4, fun k => ?_, by nlinarith, fun i => ?_⟩
  · rw [← compl_moment_eq hm]; exact h5 k
  · unfold pairsDir
    have hsub : (univ.filter fun p : Cube d × Cube m => P2.Adj p (flip i p.1, p.2)) ⊆
        (univ.filter fun p : Cube d × Cube m => P.Adj p (flip i p.1, p.2)) ∪ Bad2 := by
      intro p hp
      rcases h6 _ _ (mem_filter.mp hp).2 with h' | h'
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h'⟩)
      · exact mem_union_right _ h'
    have := card_le_card hsub
    have := card_union_le (univ.filter fun p : Cube d × Cube m => P.Adj p (flip i p.1, p.2)) Bad2
    omega

end X1362
