import X1362.ClockFilter1

/-!
# The filter on open paths: the three tests

`clock-opening.md` l. 42–68. Arc weights `w a b` from sources `a` to
targets `b`; rows `row : V → R`. With `c = 1/(2L)`:
* source test (`a ∈ Asrc`): surviving outweight `≥ c - τ`;
* target test: surviving inweight `≤ c · (inweight) + τ`;
* row test (`y ∈ Rext`): surviving row inweight `≤ c · (row inweight) + τ`.
Each fails with probability at most `exp (-(τ-κ)²/η)` (conditioning on the
own path variables), and the symmetric local lemma gives a choice of phases
passing all tests.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {L : ℕ}

lemma card_rep_fiber_le {P : SimpleGraph V} (hP : IsMatchingGraph P) (i : V) :
    (univ.filter fun v => rep P v = i).card ≤ 2 := by
  classical
  have hsub : (univ.filter fun v => rep P v = i) ⊆ insert i (univ.filter fun y => P.Adj i y) := by
    intro v hv
    have hv' := (mem_filter.mp hv).2
    by_cases hy : ∃ y, P.Adj v y
    · obtain ⟨y, hy⟩ := hy
      rcases rep_pair hP hy with ⟨h1, -⟩ | ⟨h1, -⟩
      · rw [h1] at hv'; subst hv'; exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hy.symm⟩)
      · rw [h1] at hv'; subst hv'; exact mem_insert_self _ _
    · have : rep P v = v := by
        unfold rep; rw [dif_neg]; rintro ⟨y, hy', -⟩; exact hy ⟨y, hy'⟩
      rw [this] at hv'; subst hv'; exact mem_insert_self _ _
  have h1 : (univ.filter fun y => P.Adj i y).card ≤ 1 := by
    rw [card_le_one]; intro a ha b hb
    exact hP _ _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))

variable [NeZero L]

open Classical in
lemma pE_ind_slice1 {P : SimpleGraph V} {a b : V} (hab : rep P a ≠ rep P b) {Q : Finset V}
    (haQ : rep P a ∈ Q) (hbQ : rep P b ∉ Q) (ω₀ : V → Fin L × Bool) :
    pE (unifP V L) (fun ω => if Elig P (merge ω₀ ω Q) a b then 1 else 0) = 1 / (2 * L) := by
  have e : (fun ω : V → Fin L × Bool => if Elig P (merge ω₀ ω Q) a b then (1 : ℝ) else 0) =
      fun ω => (fun x => if Elig P (Function.update ω₀ (rep P b) x) a b then (1 : ℝ) else 0) (ω (rep P b)) := by
    funext ω
    simp only
    congr 1; apply propext; apply elig_congr
    · rw [merge_of_mem haQ, Function.update_of_ne hab]
    · rw [merge_of_notMem hbQ, Function.update_self]
  rw [e]
  exact (pE_coord (Ω := fun _ : V => Fin L × Bool) (p := unifP V L) (fun i => unifP_sum i) (rep P b)
    (fun x => if Elig P (Function.update ω₀ (rep P b) x) a b then (1 : ℝ) else 0)).trans
    (sum_elig_update hab ω₀)

open Classical in
lemma pE_ind_slice2 {P : SimpleGraph V} {a b : V} (hab : rep P a ≠ rep P b) {Q : Finset V}
    (haQ : rep P a ∉ Q) (hbQ : rep P b ∈ Q) (ω₀ : V → Fin L × Bool) :
    pE (unifP V L) (fun ω => if Elig P (merge ω₀ ω Q) a b then 1 else 0) = 1 / (2 * L) := by
  have e : (fun ω : V → Fin L × Bool => if Elig P (merge ω₀ ω Q) a b then (1 : ℝ) else 0) =
      fun ω => (fun x => if Elig P (Function.update ω₀ (rep P a) x) a b then (1 : ℝ) else 0) (ω (rep P a)) := by
    funext ω
    simp only
    congr 1; apply propext; apply elig_congr
    · rw [merge_of_notMem haQ, Function.update_self]
    · rw [merge_of_mem hbQ, Function.update_of_ne (Ne.symm hab)]
  rw [e]
  exact (pE_coord (Ω := fun _ : V => Fin L × Bool) (p := unifP V L) (fun i => unifP_sum i) (rep P a)
    (fun x => if Elig P (Function.update ω₀ (rep P a) x) a b then (1 : ℝ) else 0)).trans
    (sum_elig_update' hab ω₀)

lemma pPr_false' {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    {p : ∀ i, Ω i → ℝ} : pPr p (fun _ => False) = 0 := by
  unfold pPr pE; simp

end X1362
