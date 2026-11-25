import X1362.ClockBridge

/-!
# Closing the erasure

`repair-and-row-closure.md` l. 218–242 (`X1362-proof.md` l. 3385–3410). In
a cube `Q_D` with a set `N0` of nonreserve addresses of minimum inner degree
`δeg`, start from a seed `U0 ⊆ N0`. While some nonempty `S ⊆ N0 \ U` with
`|S| ≤ sc` has fewer than `a |S|` edges to `N0 \ (U ∪ S)`, add `S` to `U`.
Each addition raises the internal degree sum `inDeg U` by at least
`(δeg - a) |S|`, and `inDeg U ≤ |U| log₂ |U|` (the cube edge bound), so the
final erasure is small.
-/

namespace X1362

open Finset Real

variable {D : ℕ}

open Classical in
/-- Edges from `S` into `T`, counted at `S`. -/
noncomputable def bdryTo (S T : Finset (Cube D)) : ℕ :=
  ∑ x ∈ S, (univ.filter fun i : Fin D => flip i x ∈ T).card

open Classical in
lemma inDeg_union_ge {N0 U S : Finset (Cube D)} (hSU : Disjoint S U) (hS : S ⊆ N0) :
    inDeg U + (∑ x ∈ S, (univ.filter fun i : Fin D => flip i x ∈ N0).card) ≤
      inDeg (U ∪ S) + bdryTo S (N0 \ (U ∪ S)) := by
  unfold inDeg bdryTo
  rw [sum_union hSU.symm]
  have h1 : ∑ x ∈ U, (univ.filter fun i : Fin D => flip i x ∈ U).card ≤
      ∑ x ∈ U, (univ.filter fun i : Fin D => flip i x ∈ U ∪ S).card :=
    sum_le_sum fun x _ => card_le_card fun i hi =>
      mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_filter.mp hi).2⟩
  have h2 : ∀ x ∈ S, (univ.filter fun i : Fin D => flip i x ∈ N0).card ≤
      (univ.filter fun i : Fin D => flip i x ∈ U ∪ S).card +
        (univ.filter fun i : Fin D => flip i x ∈ N0 \ (U ∪ S)).card := by
    intro x _
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro i hi
    have := (mem_filter.mp hi).2
    by_cases h : flip i x ∈ U ∪ S
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨this, h⟩⟩)
  have h3 := sum_le_sum h2
  rw [sum_add_distrib] at h3
  omega

open Classical in
/-- **Closing the erasure.** -/
theorem erasure_closure (N0 : Finset (Cube D)) (a δeg sc Cb : ℕ)
    (hdeg : ∀ x ∈ N0, δeg ≤ (univ.filter fun i : Fin D => flip i x ∈ N0).card) (haδ : a ≤ δeg)
    (U0 : Finset (Cube D)) (hU0 : U0 ⊆ N0) (hU0C : U0.card ≤ Cb)
    (hnum : ∀ u : ℕ, U0.card ≤ u → u ≤ Cb + sc →
      ((δeg - a : ℕ) : ℝ) * (u - U0.card) * log 2 ≤ u * log u → u ≤ Cb) :
    ∃ U, U0 ⊆ U ∧ U ⊆ N0 ∧ U.card ≤ Cb ∧
      ∀ S ⊆ N0 \ U, S.Nonempty → S.card ≤ sc → a * S.card ≤ bdryTo S (N0 \ (U ∪ S)) := by
  -- the invariant
  suffices key : ∀ k : ℕ, ∀ U : Finset (Cube D), (N0 \ U).card = k → U0 ⊆ U → U ⊆ N0 →
      U.card ≤ Cb → (δeg - a) * (U.card - U0.card) ≤ inDeg U →
      ∃ U', U0 ⊆ U' ∧ U' ⊆ N0 ∧ U'.card ≤ Cb ∧
        ∀ S ⊆ N0 \ U', S.Nonempty → S.card ≤ sc → a * S.card ≤ bdryTo S (N0 \ (U' ∪ S)) by
    exact key _ U0 rfl subset_rfl hU0 hU0C (by simp)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro U hk hU0U hUN hUC hinv
  by_cases hcert : ∀ S ⊆ N0 \ U, S.Nonempty → S.card ≤ sc → a * S.card ≤ bdryTo S (N0 \ (U ∪ S))
  · exact ⟨U, hU0U, hUN, hUC, hcert⟩
  push Not at hcert
  obtain ⟨S, hSsub, hSne, hSc, hSb⟩ := hcert
  have hSU : Disjoint S U := by
    rw [Finset.disjoint_left]; intro x hx hxU; exact (mem_sdiff.mp (hSsub hx)).2 hxU
  have hSN : S ⊆ N0 := fun x hx => (mem_sdiff.mp (hSsub hx)).1
  set U' := U ∪ S
  have hgain := inDeg_union_ge hSU hSN
  have hdegS : δeg * S.card ≤ ∑ x ∈ S, (univ.filter fun i : Fin D => flip i x ∈ N0).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]; exact sum_le_sum fun x hx => hdeg x (hSN hx)
  have hcardU' : U'.card = U.card + S.card := card_union_of_disjoint hSU.symm
  have hinv' : (δeg - a) * (U'.card - U0.card) ≤ inDeg U' := by
    have h0 : U0.card ≤ U.card := card_le_card hU0U
    have e1 : (δeg - a) * (U'.card - U0.card) = (δeg - a) * (U.card - U0.card) + (δeg - a) * S.card := by
      rw [hcardU', ← mul_add]; congr 1; omega
    have e2 : (δeg - a) * S.card + a * S.card = δeg * S.card := by rw [← add_mul]; congr 1; omega
    have g1 : inDeg U + (∑ x ∈ S, (univ.filter fun i : Fin D => flip i x ∈ N0).card) ≤
        inDeg U' + bdryTo S (N0 \ U') := hgain
    have g2 : bdryTo S (N0 \ U') < a * S.card := hSb
    rw [e1]
    omega
  have hU'C : U'.card ≤ Cb := by
    apply hnum
    · rw [hcardU']; have := card_le_card hU0U; omega
    · rw [hcardU']; omega
    · have hlog := inDeg_log_le D U'
      have h0 : U0.card ≤ U'.card := (card_le_card hU0U).trans (card_le_card subset_union_left)
      have : ((δeg - a : ℕ) : ℝ) * ((U'.card : ℝ) - U0.card) = (((δeg - a) * (U'.card - U0.card) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub h0]; ring
      rw [this]
      calc (((δeg - a) * (U'.card - U0.card) : ℕ) : ℝ) * log 2 ≤ (inDeg U' : ℝ) * log 2 := by
            apply mul_le_mul_of_nonneg_right _ (log_nonneg (by norm_num))
            exact_mod_cast hinv'
        _ ≤ _ := hlog
  have hk' : (N0 \ U').card < k := by
    rw [← hk]
    apply card_lt_card
    refine ⟨sdiff_subset_sdiff subset_rfl subset_union_left, fun h => ?_⟩
    obtain ⟨x, hx⟩ := hSne
    have := h (hSsub hx)
    exact (mem_sdiff.mp this).2 (mem_union_right _ hx)
  exact ih _ hk' U' rfl (hU0U.trans subset_union_left) (union_subset hUN hSN) hU'C hinv'

end X1362
