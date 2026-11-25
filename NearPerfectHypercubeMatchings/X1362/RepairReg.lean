import X1362.ForwardCut3

/-!
# Weighted degree regularity for the repair cut

`X1362-proof.md` l. 3340–3346. From the weighted identity
`p₀ - r₀ = Nw Δ` and `r₀ ≥ 0`, the weighted forward count is at least
`Nw Δ`. It is at most `(1 + ω)` times the unweighted forward count, which is
at most `e_live + (pairs) + Δm |Int|`. The forbidden pairs leaving `S` form a
matching between `S` and the odd live labels outside `T`, so there are at
most `min(|S|, |O \ T|)` of them.
-/

namespace X1362

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The live forward bound with the pairing counted on both sides.** -/
theorem fwd_live_le_min (G P : SimpleGraph V) (hP : IsMatchingGraph P) (col : V → Bool)
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v) (NR Int' : Finset V)
    (Δm : ℕ) (hΔm : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ Δm)
    (S T : Finset V) (hS : ∀ v ∈ S, v ∈ NR \ Int' ∧ col v = true) :
    ∑ q ∈ S, (univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T).card ≤
      eB (liveG G P (NR \ Int')) S T +
        min S.card ((((NR \ Int').filter fun v => col v = false) \ T).card) + Δm * Int'.card := by
  set Oc := ((NR \ Int').filter fun v => col v = false) \ T
  have hq : ∀ q ∈ S, (univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T).card ≤
      (univ.filter fun v => (liveG G P (NR \ Int')).Adj q v ∧ v ∉ T).card +
        (Oc.filter fun v => P.Adj q v).card + (Int'.filter fun v => G.Adj q v).card := by
    intro q hqS
    have hsub : (univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T) ⊆
        (univ.filter fun v => (liveG G P (NR \ Int')).Adj q v ∧ v ∉ T) ∪
          (Oc.filter fun v => P.Adj q v) ∪ (Int'.filter fun v => G.Adj q v) := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hv).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases hI : v ∈ Int'
      · exact Or.inr ⟨hI, h1⟩
      · by_cases hPa : P.Adj q v
        · refine Or.inl (Or.inr ⟨?_, hPa⟩)
          have hc := hbip q v h1
          rw [(hS q hqS).2] at hc
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨h2, hI⟩, ?_⟩, h3⟩
          cases h : col v <;> simp_all
        · exact Or.inl (Or.inl ⟨⟨(hS q hqS).1, mem_sdiff.mpr ⟨h2, hI⟩, h1, hPa⟩, h3⟩)
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := by have := card_union_le (univ.filter fun v => (liveG G P (NR \ Int')).Adj q v ∧ v ∉ T)
                    (Oc.filter fun v => P.Adj q v); omega
  have hint : ∑ q ∈ S, (Int'.filter fun v => G.Adj q v).card ≤ Δm * Int'.card := by
    have e : ∑ q ∈ S, (Int'.filter fun v => G.Adj q v).card =
        ∑ v ∈ Int', (S.filter fun q => G.Adj v q).card := by
      simp only [card_eq_sum_ones, sum_filter]
      rw [sum_comm]; apply sum_congr rfl; intro v _; apply sum_congr rfl; intro q _
      simp only [G.adj_comm]
    rw [e, mul_comm]
    calc _ ≤ ∑ v ∈ Int', Δm := sum_le_sum fun v _ =>
            (card_le_card (by intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq.2)).trans (hΔm v)
      _ = _ := by rw [sum_const, smul_eq_mul]
  have hpair : ∑ q ∈ S, (Oc.filter fun v => P.Adj q v).card ≤ min S.card Oc.card := by
    apply le_min
    · calc _ ≤ ∑ q ∈ S, 1 := sum_le_sum fun q _ => by
            rw [card_le_one]; intro x hx y hy
            exact hP _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
        _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
    · have e : ∑ q ∈ S, (Oc.filter fun v => P.Adj q v).card =
          ∑ v ∈ Oc, (S.filter fun q => P.Adj v q).card := by
        simp only [card_eq_sum_ones, sum_filter]
        rw [sum_comm]; apply sum_congr rfl; intro v _; apply sum_congr rfl; intro q _
        simp only [P.adj_comm]
      rw [e]
      calc _ ≤ ∑ v ∈ Oc, 1 := sum_le_sum fun v _ => by
            rw [card_le_one]; intro x hx y hy
            exact hP _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
        _ = _ := by rw [sum_const, smul_eq_mul, mul_one]
  calc _ ≤ ∑ q ∈ S, ((univ.filter fun v => (liveG G P (NR \ Int')).Adj q v ∧ v ∉ T).card +
        (Oc.filter fun v => P.Adj q v).card + (Int'.filter fun v => G.Adj q v).card) := sum_le_sum hq
    _ = _ + _ := by rw [sum_add_distrib, sum_add_distrib]
    _ ≤ _ := by unfold eB; omega

open Classical in
/-- **Weighted degree regularity.** -/
theorem reg_le (G P : SimpleGraph V) (hP : IsMatchingGraph P) (col : V → Bool)
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v) (NR Int' : Finset V)
    (w : V → V → ℝ) (Nw ω : ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u ∈ NR ∧ v ∈ NR ∧ G.Adj u v)
    (hw1 : ∀ u v, u ∈ NR → v ∈ NR → G.Adj u v → 1 ≤ w u v) (hwω : ∀ u v, w u v ≤ 1 + ω)
    (hω : 0 ≤ ω) (hdeg : ∀ v ∈ NR, ∑ u, w v u = Nw) (Δm : ℕ) (hΔm : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ Δm)
    (S T : Finset V) (hS : ∀ v ∈ S, v ∈ NR \ Int' ∧ col v = true) (hT : ∀ v ∈ T, v ∈ NR \ Int' ∧ col v = false) :
    Nw * ((S.card : ℝ) - T.card) ≤
      (1 + ω) * ((eB (liveG G P (NR \ Int')) S T : ℝ) +
        min (S.card : ℝ) ((((NR \ Int').filter fun v => col v = false) \ T).card : ℝ) + Δm * Int'.card) := by
  have hsuppc : ∀ u v, w u v ≠ 0 → u ∈ NR ∧ v ∈ NR ∧ col u ≠ col v := fun u v h =>
    ⟨(hsupp u v h).1, (hsupp u v h).2.1, hbip u v (hsupp u v h).2.2⟩
  have hw0 : ∀ u v, 0 ≤ w u v := by
    intro u v; by_cases h : w u v = 0
    · rw [h]
    · obtain ⟨h1, h2, h3⟩ := hsupp u v h; linarith [hw1 u v h1 h2 h3]
  have hid := wFwd_sub_wRev col NR w Nw hsymm hsuppc hdeg S T (fun v hv => ⟨(mem_sdiff.mp (hS v hv).1).1,
    (hS v hv).2⟩) (fun v hv => ⟨(mem_sdiff.mp (hT v hv).1).1, (hT v hv).2⟩)
  have hr0 : 0 ≤ wFwd (fun v => !col v) NR w T S := by
    unfold wFwd; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hw0 _ _
  have hA := (wcmp G col hbip NR w ω hsupp hw1 hwω S T true
    (fun q hq => ⟨(mem_sdiff.mp (hS q hq).1).1, (hS q hq).2⟩)).2
  have eF : wFwd col NR w S T = ∑ q ∈ S, ∑ v ∈ (NR.filter fun u => col u = !true) \ T, w q v := by
    unfold wFwd; simp
  have hfl := fwd_live_le_min G P hP col hbip NR Int' Δm hΔm S T hS
  have hfl' : ∑ q ∈ S, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T).card : ℝ) ≤
      (eB (liveG G P (NR \ Int')) S T : ℝ) +
        min (S.card : ℝ) ((((NR \ Int').filter fun v => col v = false) \ T).card : ℝ) + Δm * Int'.card := by
    have h := (Nat.cast_le (α := ℝ)).mpr hfl
    push_cast at h
    exact h
  have h1ω : 0 ≤ 1 + ω := by linarith
  have := mul_le_mul_of_nonneg_left hfl' h1ω
  linarith

end X1362
