import X1362.RepairW0
import X1362.RepairGrowth

/-!
# Running the diffuse repair from the baseline

`X1362-proof.md` l. 3351–3387. Start from the truncated baseline: one unit on
every baseline edge (a subgraph `Bg` of the live graph, of degree at most
`L0`, never joining two flats). The diffuse repair (`diffuse_repair_q`) makes
every degree exactly `L0` and changes the assignment only inside a set `Ch`
of at most `deficit × (path length)` labels. For any union of full flats
containing `Ch`, the internal assignment `wInt` is then exact on its labels.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The baseline assignment. -/
noncomputable def baseX (col : V → Bool) (Bg : SimpleGraph V) (u v : V) : ℕ :=
  if col u = true ∧ Bg.Adj u v then 1 else 0

open Classical in
lemma degB_baseX (col : V → Bool) (Bg : SimpleGraph V) (hbip : ∀ u v, Bg.Adj u v → col u ≠ col v)
    (u : V) : degB col (baseX col Bg) u = (univ.filter fun v => Bg.Adj u v).card := by
  unfold degB baseX
  split_ifs with hc
  · rw [card_eq_sum_ones, sum_filter]; apply sum_congr rfl; intro v _
    simp [hc]
  · rw [card_eq_sum_ones, sum_filter]; apply sum_congr rfl; intro v _
    by_cases h : Bg.Adj u v
    · have := hbip u v h
      have hcv : col v = true := by cases h' : col v <;> simp_all
      simp [hcv, h.symm, h]
    · simp only [h, and_false, if_false]; rw [if_neg]; rintro ⟨-, h'⟩; exact h h'.symm

open Classical in
/-- **The repair run.** -/
theorem repair_run (col : V → Bool) (H : SimpleGraph V) (K L0 : ℕ) (hK : 1 ≤ K) (hL0 : 0 < L0)
    (hbip : ∀ u v, H.Adj u v → col u ≠ col v)
    (hshores : (univ.filter fun v => col v = true).card = (univ.filter fun v => col v = false).card)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hcut : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) → S.Nonempty →
      L0 * S.card + L0 * growthF q (univ.filter fun v => col v = true).card S.card ≤
        L0 * T.card + K * eB H S T)
    (Bg : SimpleGraph V) (hBgH : Bg ≤ H) (hBgdeg : ∀ u, (univ.filter fun v => Bg.Adj u v).card ≤ L0)
    {A : Type*} [DecidableEq A] (fl : V → A) (hfl : ∀ u v, Bg.Adj u v → fl u = fl v) :
    ∃ x : V → V → ℕ, ∃ Ch : Finset V,
      Ch.card ≤ (∑ u ∈ univ.filter (fun v => col v = true),
          (L0 - (univ.filter fun v => Bg.Adj u v).card)) *
        (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 (univ.filter fun v => col v = true).card + 1)) + 1) + 2) ∧
      ∀ U : Finset A, (∀ c ∈ Ch, fl c ∈ U) →
        let Z := univ.filter fun v => fl v ∈ U
        (∀ u v, 0 ≤ wInt x L0 Z u v) ∧
        (∀ u v, wInt x L0 Z u v = wInt x L0 Z v u) ∧
        (∀ u v, wInt x L0 Z u v ≤ K / L0) ∧
        (∀ u v, wInt x L0 Z u v ≠ 0 → u ∈ Z ∧ v ∈ Z ∧ H.Adj u v) ∧
        (∀ u ∈ Z, ∑ v, wInt x L0 Z u v = 1) ∧
        (∀ v ∈ Z, ∑ u, wInt x L0 Z u v = 1) := by
  have hBgbip : ∀ u v, Bg.Adj u v → col u ≠ col v := fun u v h => hbip u v (hBgH h)
  have hx0 : ∀ u v, baseX col Bg u v ≤ capB col H K u v := by
    intro u v; unfold baseX capB
    split_ifs with h1 h2
    · exact hK
    · exact absurd ⟨h1.1, hBgH h1.2⟩ h2
    · exact Nat.zero_le _
    · exact le_refl _
  have hdeg0 : ∀ u, degB col (baseX col Bg) u ≤ L0 := fun u => by
    rw [degB_baseX col Bg hBgbip]; exact hBgdeg u
  obtain ⟨x, hxcap, hxdeg, Ch, hCh, hdiff⟩ :=
    diffuse_repair_q col H K L0 hbip hshores hq0 hq1 hcut (baseX col Bg) hx0 hdeg0
  refine ⟨x, Ch, ?_, ?_⟩
  · refine hCh.trans (Nat.mul_le_mul_right _ (le_of_eq (sum_congr rfl fun u _ => ?_)))
    rw [degB_baseX col Bg hBgbip]
  · intro U hU Z
    apply wInt_props col H K L0 hL0 hbip x hxcap hxdeg Z
    intro u v huv
    by_cases hd : x u v = baseX col Bg u v
    · -- a baseline edge stays in its flat
      rw [hd] at huv
      unfold baseX at huv
      split_ifs at huv with h
      · simp only [Z, mem_filter, mem_univ, true_and]; rw [hfl u v h.2]
      · exact absurd rfl huv
    · obtain ⟨hu, hv⟩ := hdiff u v hd
      simp only [Z, mem_filter, mem_univ, true_and]
      exact ⟨fun _ => hU v hv, fun _ => hU u hu⟩

end X1362
