import X1362.ForwardCut2

/-!
# The forward-cut bound, part 3: counting crossings

`X1362-proof.md` l. 3257–3266. For sources `S` (even) and targets `T`
(odd) among the live labels, the crossing nonreserve edges of `C = S ∪ T`
are the forward edges from `S` and the reverse edges from `T`, each counted
twice. A forward edge goes to an internal label, to the pairing partner, or
is a live forward edge.
-/

namespace X1362

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **Crossings are twice the boundary.** -/
lemma cross_eq_two_bdry (G : SimpleGraph V) (NR C : Finset V) (hC : C ⊆ NR) :
    ∑ q ∈ NR, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ (q ∈ C) ≠ (v ∈ C)).card : ℝ) =
      2 * ∑ q ∈ C, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ C).card : ℝ) := by
  rw [← sum_filter_add_sum_filter_not NR (fun q => q ∈ C)]
  have h1 : NR.filter (fun q => q ∈ C) = C := by
    ext q; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hC h, h⟩⟩
  rw [h1]
  have h2 : ∑ q ∈ C, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ (q ∈ C) ≠ (v ∈ C)).card : ℝ) =
      ∑ q ∈ C, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ C).card : ℝ) := by
    apply sum_congr rfl; intro q hq
    congr 2; ext v; simp [hq]
  have h3 : ∑ q ∈ NR.filter (fun q => q ∉ C),
      ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ (q ∈ C) ≠ (v ∈ C)).card : ℝ) =
      ∑ q ∈ C, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ C).card : ℝ) := by
    -- both count the pairs `(q, v)` with `q ∈ C`, `v ∈ NR \ C` adjacent
    have e1 : ∀ q ∈ NR.filter (fun q => q ∉ C),
        ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ (q ∈ C) ≠ (v ∈ C)).card : ℝ) =
        ∑ v ∈ C, (if G.Adj v q then (1 : ℝ) else 0) := by
      intro q hq
      have hqC := (mem_filter.mp hq).2
      rw [sum_boole]
      congr 1; congr 1; ext v
      simp only [mem_filter, mem_univ, true_and, hqC, false_ne_true]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by simpa using h3.symm, h1.symm⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2.symm, hC h1, by simpa using h1⟩
    have e2 : ∀ v ∈ C, ((univ.filter fun u => G.Adj v u ∧ u ∈ NR ∧ u ∉ C).card : ℝ) =
        ∑ q ∈ NR.filter (fun q => q ∉ C), (if G.Adj v q then (1 : ℝ) else 0) := by
      intro v _
      rw [sum_boole]
      congr 1; congr 1; ext u
      simp only [mem_filter, mem_univ, true_and]
      tauto
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_comm]
  rw [h2, h3]; ring

open Classical in
/-- The live graph: live labels, host edges, no pairs of `P`. -/
def liveG (G P : SimpleGraph V) (Lv : Finset V) : SimpleGraph V where
  Adj u v := u ∈ Lv ∧ v ∈ Lv ∧ G.Adj u v ∧ ¬ P.Adj u v
  symm := ⟨fun u v h => ⟨h.2.1, h.1, h.2.2.1.symm, fun h' => h.2.2.2 h'.symm⟩⟩
  loopless := ⟨fun u h => G.loopless.1 u h.2.2.1⟩

open Classical in
/-- **The live forward bound.** A non-`T` neighbour of a source is interior,
the source's pair, or a live edge. -/
theorem fwd_live_le (G P : SimpleGraph V) (hP : IsMatchingGraph P) (NR Int' : Finset V)
    (Δm : ℕ) (hΔm : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ Δm)
    (S T : Finset V) (hS : ∀ v ∈ S, v ∈ NR \ Int') :
    ∑ q ∈ S, (univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T).card ≤
      eB (liveG G P (NR \ Int')) S T + S.card + Δm * Int'.card := by
  have hq : ∀ q ∈ S, (univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T).card ≤
      (univ.filter fun v => (liveG G P (NR \ Int')).Adj q v ∧ v ∉ T).card + 1 +
        (Int'.filter fun v => G.Adj q v).card := by
    intro q hqS
    have hsub : (univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T) ⊆
        (univ.filter fun v => (liveG G P (NR \ Int')).Adj q v ∧ v ∉ T) ∪
          (univ.filter fun v => P.Adj q v) ∪ (Int'.filter fun v => G.Adj q v) := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hv).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      by_cases hI : v ∈ Int'
      · exact Or.inr ⟨hI, h1⟩
      · by_cases hPa : P.Adj q v
        · exact Or.inl (Or.inr hPa)
        · exact Or.inl (Or.inl ⟨⟨hS q hqS, mem_sdiff.mpr ⟨h2, hI⟩, h1, hPa⟩, h3⟩)
    have hP1 : (univ.filter fun v => P.Adj q v).card ≤ 1 := by
      rw [card_le_one]; intro x hx y hy; exact hP _ _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    calc _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := by have := card_union_le (univ.filter fun v => (liveG G P (NR \ Int')).Adj q v ∧ v ∉ T)
                    (univ.filter fun v => P.Adj q v); omega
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
  calc _ ≤ ∑ q ∈ S, ((univ.filter fun v => (liveG G P (NR \ Int')).Adj q v ∧ v ∉ T).card + 1 +
        (Int'.filter fun v => G.Adj q v).card) := sum_le_sum hq
    _ = _ + _ := by rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one]
    _ ≤ _ := by unfold eB; omega

open Classical in
/-- Unweighted `≤` weighted `≤ (1 + ω)` unweighted, for one colour class. -/
lemma wcmp (G : SimpleGraph V) (col : V → Bool) (hbip : ∀ u v, G.Adj u v → col u ≠ col v)
    (NR : Finset V) (w : V → V → ℝ) (ω : ℝ)
    (hsupp : ∀ u v, w u v ≠ 0 → u ∈ NR ∧ v ∈ NR ∧ G.Adj u v)
    (hw1 : ∀ u v, u ∈ NR → v ∈ NR → G.Adj u v → 1 ≤ w u v) (hwω : ∀ u v, w u v ≤ 1 + ω) :
    ∀ (X Y : Finset V) (c : Bool), (∀ q ∈ X, q ∈ NR ∧ col q = c) →
      ∑ q ∈ X, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ Y).card : ℝ) ≤
        ∑ q ∈ X, ∑ v ∈ (NR.filter fun u => col u = !c) \ Y, w q v ∧
      ∑ q ∈ X, ∑ v ∈ (NR.filter fun u => col u = !c) \ Y, w q v ≤
        (1 + ω) * ∑ q ∈ X, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ Y).card : ℝ) := by
  intro X Y c hX
  have hq : ∀ q ∈ X, ∑ v ∈ (NR.filter fun u => col u = !c) \ Y, w q v =
      ∑ v ∈ univ.filter (fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ Y), w q v := by
    intro q hqX
    symm; apply sum_subset
    · intro v hv
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hv).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨h2, ?_⟩, h3⟩
      have := hbip q v h1; rw [(hX q hqX).2] at this
      cases hc : col v <;> cases c <;> simp_all
    · intro v hv hv'
      by_contra hne
      obtain ⟨-, h2, h3⟩ := hsupp q v hne
      exact hv' (mem_filter.mpr ⟨mem_univ _, h3, h2, (mem_sdiff.mp hv).2⟩)
  constructor
  · rw [sum_congr rfl hq]
    apply sum_le_sum; intro q hqX
    rw [card_eq_sum_ones, Nat.cast_sum]
    apply sum_le_sum; intro v hv
    obtain ⟨h1, h2, -⟩ := (mem_filter.mp hv).2
    have := hw1 q v (hX q hqX).1 h2 h1
    simpa using this
  · rw [sum_congr rfl hq, mul_sum]
    apply sum_le_sum; intro q _
    rw [card_eq_sum_ones, Nat.cast_sum, mul_sum]
    apply sum_le_sum; intro v _
    simpa using hwω q v

open Classical in
/-- **The boundary of `S ∪ T` from the weighted identity.** -/
theorem bdry_le (G P : SimpleGraph V) (hP : IsMatchingGraph P) (col : V → Bool)
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v) (NR Int' : Finset V) (hInt : Int' ⊆ NR)
    (w : V → V → ℝ) (Nw ω : ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u ∈ NR ∧ v ∈ NR ∧ G.Adj u v)
    (hw1 : ∀ u v, u ∈ NR → v ∈ NR → G.Adj u v → 1 ≤ w u v) (hwω : ∀ u v, w u v ≤ 1 + ω)
    (hω : 0 ≤ ω) (hdeg : ∀ v ∈ NR, ∑ u, w v u = Nw) (Δm : ℕ) (hΔm : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ Δm)
    (S T : Finset V) (hS : ∀ v ∈ S, v ∈ NR \ Int' ∧ col v = true) (hT : ∀ v ∈ T, v ∈ NR \ Int' ∧ col v = false) :
    ∑ q ∈ S ∪ T, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ S ∪ T).card : ℝ) ≤
      2 * (1 + ω) * (eB (liveG G P (NR \ Int')) S T + S.card + Δm * Int'.card) - Nw * (S.card - T.card) := by
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (hS v h1).2; rw [(hT v h2).2] at this; exact absurd this (by simp)
  have hsuppc : ∀ u v, w u v ≠ 0 → u ∈ NR ∧ v ∈ NR ∧ col u ≠ col v := fun u v h =>
    ⟨(hsupp u v h).1, (hsupp u v h).2.1, hbip u v (hsupp u v h).2.2⟩
  have hw0 : ∀ u v, 0 ≤ w u v := by
    intro u v; by_cases h : w u v = 0
    · rw [h]
    · obtain ⟨h1, h2, h3⟩ := hsupp u v h; linarith [hw1 u v h1 h2 h3]
  have hid := wFwd_sub_wRev col NR w Nw hsymm hsuppc hdeg S T (fun v hv => ⟨(mem_sdiff.mp (hS v hv).1).1,
    (hS v hv).2⟩) (fun v hv => ⟨(mem_sdiff.mp (hT v hv).1).1, (hT v hv).2⟩)
  -- forward and reverse unweighted counts
  set fwdU := ∑ q ∈ S, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T).card : ℝ)
  set revU := ∑ q ∈ T, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ S).card : ℝ)
  have hsplit : ∑ q ∈ S ∪ T, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ S ∪ T).card : ℝ) =
      fwdU + revU := by
    rw [sum_union hST]
    congr 1
    · apply sum_congr rfl; intro q hq
      congr 2; ext v; simp only [mem_filter, mem_univ, true_and, mem_union, not_or]
      constructor
      · rintro ⟨h1, h2, -, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, fun hv => ?_, h3⟩
        have := hbip q v h1; rw [(hS q hq).2, (hS v hv).2] at this; exact this rfl
    · apply sum_congr rfl; intro q hq
      congr 2; ext v; simp only [mem_filter, mem_univ, true_and, mem_union, not_or]
      constructor
      · rintro ⟨h1, h2, h3, -⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, h3, fun hv => ?_⟩
        have := hbip q v h1; rw [(hT q hq).2, (hT v hv).2] at this; exact this rfl
  -- unweighted ≤ weighted ≤ (1+ω) unweighted
  have hcmp := wcmp G col hbip NR w ω hsupp hw1 hwω
  have hA := hcmp S T true (fun q hq => ⟨(mem_sdiff.mp (hS q hq).1).1, (hS q hq).2⟩)
  have hB := hcmp T S false (fun q hq => ⟨(mem_sdiff.mp (hT q hq).1).1, (hT q hq).2⟩)
  have eF : wFwd col NR w S T = ∑ q ∈ S, ∑ v ∈ (NR.filter fun u => col u = !true) \ T, w q v := by
    unfold wFwd; simp
  have eR : wFwd (fun v => !col v) NR w T S =
      ∑ q ∈ T, ∑ v ∈ (NR.filter fun u => col u = !false) \ S, w q v := by
    unfold wFwd; simp
  have hfl := fwd_live_le G P hP NR Int' Δm hΔm S T (fun v hv => (hS v hv).1)
  have hfl' : fwdU ≤ (eB (liveG G P (NR \ Int')) S T : ℝ) + S.card + Δm * Int'.card := by
    have : (fwdU : ℝ) = ((∑ q ∈ S, (univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ v ∉ T).card : ℕ) : ℝ) := by
      push_cast; rfl
    rw [this]; exact_mod_cast hfl
  have h1ω : 0 ≤ 1 + ω := by linarith
  rw [hsplit]
  nlinarith [hA.1, hA.2, hB.1, hB.2, hid, eF, eR, hfl', h1ω]

open Classical in
/-- **The crossing bound.** With few live forward edges (`≤ c₂ s`) and
`Δ ≥ -c₁ s / Nw`, the directed nonreserve crossings of `S ∪ T` number at most
`2 (1 + ω + c₁ + 2 (1 + ω) c₂) s + 4 (1 + ω) Δm |Int|`, `s = |S| + |T|`. -/
theorem cross_le (G P : SimpleGraph V) (hP : IsMatchingGraph P) (col : V → Bool)
    (hbip : ∀ u v, G.Adj u v → col u ≠ col v) (NR Int' : Finset V) (hInt : Int' ⊆ NR)
    (w : V → V → ℝ) (Nw ω : ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u ∈ NR ∧ v ∈ NR ∧ G.Adj u v)
    (hw1 : ∀ u v, u ∈ NR → v ∈ NR → G.Adj u v → 1 ≤ w u v) (hwω : ∀ u v, w u v ≤ 1 + ω)
    (hω : 0 ≤ ω) (hdeg : ∀ v ∈ NR, ∑ u, w v u = Nw) (Δm : ℕ) (hΔm : ∀ v, (univ.filter fun u => G.Adj v u).card ≤ Δm)
    (S T : Finset V) (hS : ∀ v ∈ S, v ∈ NR \ Int' ∧ col v = true) (hT : ∀ v ∈ T, v ∈ NR \ Int' ∧ col v = false)
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hNw : 1 + ω ≤ Nw)
    (hΔ : -(c₁ * ((S.card : ℝ) + T.card) / Nw) ≤ (S.card : ℝ) - T.card)
    (hlive : (eB (liveG G P (NR \ Int')) S T : ℝ) ≤ c₂ * ((S.card : ℝ) + T.card)) :
    ∑ q ∈ NR, ((univ.filter fun v => G.Adj q v ∧ v ∈ NR ∧ (q ∈ S ∪ T) ≠ (v ∈ S ∪ T)).card : ℝ) ≤
      2 * (1 + ω + c₁ + 2 * (1 + ω) * c₂) * (S ∪ T).card + 4 * (1 + ω) * Δm * Int'.card := by
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (hS v h1).2; rw [(hT v h2).2] at this; exact absurd this (by simp)
  have hsub : S ∪ T ⊆ NR := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact (mem_sdiff.mp (hS v h).1).1
    · exact (mem_sdiff.mp (hT v h).1).1
  rw [cross_eq_two_bdry G NR (S ∪ T) hsub, card_union_of_disjoint hST]
  have hb := bdry_le G P hP col hbip NR Int' hInt w Nw ω hsymm hsupp hw1 hwω hω hdeg Δm hΔm S T hS hT
  have hNw0 : 0 < Nw := by linarith
  -- the term `(1 + ω - Nw) Δ ≤ c₁ s`
  have hkey : (1 + ω - Nw) * ((S.card : ℝ) - T.card) ≤ c₁ * ((S.card : ℝ) + T.card) := by
    have hs0 : (0 : ℝ) ≤ (S.card : ℝ) + T.card := by positivity
    rcases le_or_gt 0 ((S.card : ℝ) - T.card) with h | h
    · nlinarith
    · have h1 : -((S.card : ℝ) - T.card) * Nw ≤ c₁ * ((S.card : ℝ) + T.card) := by
        have h2 : -((S.card : ℝ) - T.card) ≤ c₁ * ((S.card : ℝ) + T.card) / Nw := by linarith
        rw [le_div_iff₀ hNw0] at h2
        linarith
      nlinarith
  push_cast
  have h1ω : 0 ≤ 1 + ω := by linarith
  nlinarith [hb, hkey, hlive, mul_le_mul_of_nonneg_left hlive h1ω]

end X1362
