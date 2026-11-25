import X1362.RepairBaseBox
import X1362.RepairRun

/-!
# The exact diffuse repair on the box chart

`X1362-proof.md` l. 3309–3387, assembled. `RepairHyp` collects the chart
data (the box `Q_D □ Q_R` with its identification `ψ` with `Q_N`, reserve
flags `F`, the pairing `P`, the matching `M`, colours, internal labels
`Int`, reference weights `w` of exact weighted degree `Nw`, thickening pairs
`tp`), the two small-set estimates, and the numerical conditions of the
case analysis. **`repair_box`**: there is a set of seed addresses
`Ch0` (the flats of the internal labels and of the changed labels), with
`|Ch0| ≤ |Int| + h |Int| · len`, such that for every erasure `U ⊇ Ch0` there
is an exact internal unit assignment `w₀` on the live labels of the flats of
`U`: symmetric, at most `K/h`, supported on live edges inside `U`, with unit
outgoing and incoming weight at every live label of `U`.
-/

namespace X1362

open Finset SimpleGraph

open Classical in
/-- **The hypotheses of the repair on the box chart.** -/
structure RepairHyp (N D R h : ℕ) where
  ψ : cubeGraph N ≃g boxHost D R
  hN2 : 2 ≤ N
  F : Finset (Cube D)
  sF : ℕ
  hsF : ∀ b, (flagD F b).card ≤ sF
  hD : 10 * sF + 10 ≤ D
  P : SimpleGraph (Cube D × Cube R)
  M : SimpleGraph (Cube D × Cube R)
  hP : IsMatchingGraph P
  col : Cube D × Cube R → Bool
  hbip : ∀ u v, (boxHost D R).Adj u v → col u ≠ col v
  hcol : ∀ x, col (ψ x) = true ↔ IsEven x
  Int' : Finset (Cube D × Cube R)
  hInt : Int' ⊆ univ.filter fun q : Cube D × Cube R => q.1 ∉ F
  w : Cube D × Cube R → Cube D × Cube R → ℝ
  Nw : ℝ
  ω : ℝ
  hsymm : ∀ u v, w u v = w v u
  hsupp : ∀ u v, w u v ≠ 0 → u.1 ∉ F ∧ v.1 ∉ F ∧ (boxHost D R).Adj u v
  hw1 : ∀ u v, u.1 ∉ F → v.1 ∉ F → (boxHost D R).Adj u v → 1 ≤ w u v
  hwω : ∀ u v, w u v ≤ 1 + ω
  hω : 0 ≤ ω
  hdeg : ∀ v : Cube D × Cube R, v.1 ∉ F → ∑ u, w v u = Nw
  Δm : ℕ
  hΔm : ∀ v, (univ.filter fun u => (boxHost D R).Adj v u).card ≤ Δm
  tp : ThickPairs R h
  K : ℕ
  s₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  κ : ℝ
  η : ℝ
  ηr : ℝ
  ηi : ℝ
  q : ℝ
  δ₄ : ℝ
  lam₂ : ℝ
  ε : ℝ
  hs₀ : 0 ≤ s₀
  hc₁ : 0 ≤ c₁
  hc₂ : 0 ≤ c₂
  hNw : 1 + ω ≤ Nw
  hκ : ∀ s : ℝ, s₀ < s → (1 + 30 * sF / D) * (1 + (ω + c₁ + 2 * (1 + ω) * c₂ +
    2 * (1 + ω) * Δm * Int'.card / s)) + 1 / (2 * s) ≤ 1 + κ
  hκ0 : 0 ≤ κ
  hκ1 : κ ≤ 1 / 10
  hnoweak : ∀ (i : Fin N) (c : Bool),
    (((phaseSet i c).filter fun x => M.Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤ 99 / 100 * (2 ^ N / 4)
  hnew : ∀ (i : Fin N) (c : Bool),
    (((phaseSet i c).filter fun x => P.Adj (ψ x) (ψ (flip i x)) ∧ ¬ M.Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤
      η * 2 ^ N
  hres : ((univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card : ℝ) ≤ ηr * 2 ^ N
  hIc : (Int'.card : ℝ) ≤ ηi * 2 ^ N
  hnum : 2 * (25 * κ ^ ((1 : ℝ) / 4) + ηr + ηi) + c₂ + η < 1 / 400
  hshores : (univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
      col v = true).card =
    (univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
      col v = false).card
  hsmallS : ∀ S T : Finset {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'},
    (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
    (S.card : ℝ) ≤ s₀ → δ₄ * S.card ≤ T.card + (K / h : ℝ) *
      eB ((liveG (boxHost D R) P ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int')).comap
        (Function.Embedding.subtype _)) S T - S.card
  hsmallT : ∀ S T : Finset {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'},
    (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
    (((univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
        col v = false) \ T).card : ℝ) ≤ s₀ →
    δ₄ * ((univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
        col v = false) \ T).card ≤ T.card + (K / h : ℝ) *
      eB ((liveG (boxHost D R) P ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int')).comap
        (Function.Embedding.subtype _)) S T - S.card
  hδ : 0 ≤ δ₄
  hq0 : 0 < q
  hq1 : q ≤ 1
  hqδ : q ≤ δ₄ / 2
  hq2 : q ≤ 1 / 2
  hlam₁ : q ≤ c₁ / Nw
  hlam₂ : 0 < lam₂
  hX : (Δm * Int'.card : ℝ) ≤ ε * s₀
  hε : 0 ≤ ε
  hfc : q ≤ (K / h : ℝ) * c₂ - lam₂
  hrg1 : 1 ≤ (K / h : ℝ) * (Nw / (1 + ω) - (1 + ε) / lam₂)
  hrg2 : q ≤ lam₂ * ((K / h : ℝ) * (Nw / (1 + ω) - (1 + ε) / lam₂) - 1)
  hK : 1 ≤ K
  hh : 0 < h

open Classical in
/-- **The exact diffuse repair on the box chart.** -/
theorem repair_box (hBB : BonamiBeckner) {N D R h : ℕ} (X : RepairHyp N D R h) :
    let Lv := (univ.filter fun q : Cube D × Cube R => q.1 ∉ X.F) \ X.Int'
    ∃ Ch0 : Finset (Cube D),
      Ch0.card ≤ X.Int'.card + h * X.Int'.card *
        (2 * (2 * (⌈1 / X.q⌉₊ * (Nat.log 2 (univ.filter fun v : {q // q ∈ Lv} =>
          X.col v = true).card + 1)) + 1) + 2) ∧
      (∀ v ∈ X.Int', v.1 ∈ Ch0) ∧ (∀ x ∈ Ch0, x ∉ X.F) ∧
      ∀ U : Finset (Cube D), Ch0 ⊆ U → ∃ w₀ : Cube D × Cube R → Cube D × Cube R → ℝ,
        (∀ a b, 0 ≤ w₀ a b) ∧ (∀ a b, w₀ a b = w₀ b a) ∧ (∀ a b, w₀ a b ≤ X.K / h) ∧
        (∀ a b, w₀ a b ≠ 0 → a ∈ Lv ∧ b ∈ Lv ∧ a.1 ∈ U ∧ b.1 ∈ U ∧ (boxHost D R).Adj a b ∧
          ¬ X.P.Adj a b) ∧
        (∀ a ∈ Lv, a.1 ∈ U → ∑ b, w₀ a b = 1) ∧
        (∀ b ∈ Lv, b.1 ∈ U → ∑ a, w₀ a b = 1) := by
  intro Lv
  set emb := Function.Embedding.subtype fun q => q ∈ Lv
  set H := (liveG (boxHost D R) X.P Lv).comap emb
  have hcut := live_hcut hBB X.ψ X.hN2 X.F X.hsF X.hD X.P X.M X.hP X.col X.hbip X.hcol X.Int' X.hInt
    X.w X.Nw X.ω X.hsymm X.hsupp X.hw1 X.hwω X.hω X.hdeg X.Δm X.hΔm X.hs₀ X.hc₁ X.hc₂ X.hNw X.hκ
    X.hκ0 X.hκ1 X.hnoweak X.hnew X.hres X.hIc X.hnum X.hshores X.K h X.hh X.hsmallS X.hsmallT X.hδ
    X.hq0.le X.hqδ X.hq2 X.hlam₁ X.hlam₂ X.hX X.hε X.hfc X.hrg1 X.hrg2
  obtain ⟨hBgH, hBgdeg, hBgfl, hdef⟩ := live_base X.tp X.P X.hP X.col X.F X.Int'
  have hHbip : ∀ u v : {q // q ∈ Lv}, H.Adj u v → X.col u ≠ X.col v := fun u v h' => X.hbip _ _ h'.2.2.1
  obtain ⟨x, Ch, hCh, hZ⟩ := repair_run (fun v : {q // q ∈ Lv} => X.col v) H X.K h X.hK X.hh hHbip
    (by convert X.hshores) X.hq0 X.hq1 hcut _ hBgH hBgdeg (fun v : {q // q ∈ Lv} => (v : Cube D × Cube R).1)
    hBgfl
  set len := 2 * (2 * (⌈1 / X.q⌉₊ * (Nat.log 2 (univ.filter fun v : {q // q ∈ Lv} =>
    X.col v = true).card + 1)) + 1) + 2
  refine ⟨Ch.image (fun v : {q // q ∈ Lv} => v.1.1) ∪ X.Int'.image Prod.fst, ?_, ?_, ?_, ?_⟩
  · calc _ ≤ (Ch.image (fun v : {q // q ∈ Lv} => v.1.1)).card + (X.Int'.image Prod.fst).card :=
          card_union_le _ _
      _ ≤ Ch.card + X.Int'.card := add_le_add card_image_le card_image_le
      _ ≤ h * X.Int'.card * len + X.Int'.card := add_le_add (hCh.trans (Nat.mul_le_mul_right _ hdef))
          le_rfl
      _ = _ := by ring
  · intro v hv; exact mem_union_right _ (mem_image_of_mem _ hv)
  · intro x hx
    rcases mem_union.mp hx with h1 | h1
    · obtain ⟨v, -, rfl⟩ := mem_image.mp h1
      exact (mem_filter.mp (mem_sdiff.mp v.2).1).2
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp h1
      exact (mem_filter.mp (X.hInt hv)).2
  · intro U hU
    obtain ⟨p0, psymm, pK, psupp, pout, pin⟩ := hZ U (fun c hc => hU (mem_union_left _ (mem_image_of_mem _ hc)))
    set Z := univ.filter fun v : {q // q ∈ Lv} => (v : Cube D × Cube R).1 ∈ U
    let w₀ : Cube D × Cube R → Cube D × Cube R → ℝ := fun a b =>
      if h' : a ∈ Lv ∧ b ∈ Lv then wInt x h Z ⟨a, h'.1⟩ ⟨b, h'.2⟩ else 0
    have hsumout : ∀ a (ha : a ∈ Lv), ∑ b, w₀ a b = ∑ b : {q // q ∈ Lv}, wInt x h Z ⟨a, ha⟩ b := by
      intro a ha
      rw [← sum_subset (subset_univ Lv) (fun b _ hb => by simp only [w₀]; rw [dif_neg (fun h' => hb h'.2)])]
      rw [← Finset.sum_coe_sort Lv]
      apply sum_congr rfl; intro b _
      simp only [w₀]; rw [dif_pos ⟨ha, b.2⟩]
    have hsumin : ∀ b (hb : b ∈ Lv), ∑ a, w₀ a b = ∑ a : {q // q ∈ Lv}, wInt x h Z a ⟨b, hb⟩ := by
      intro b hb
      rw [← sum_subset (subset_univ Lv) (fun a _ ha => by simp only [w₀]; rw [dif_neg (fun h' => ha h'.1)])]
      rw [← Finset.sum_coe_sort Lv]
      apply sum_congr rfl; intro a _
      simp only [w₀]; rw [dif_pos ⟨a.2, hb⟩]
    refine ⟨w₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [w₀]; split_ifs
      · exact p0 _ _
      · exact le_rfl
    · intro a b; simp only [w₀]
      by_cases h1 : a ∈ Lv ∧ b ∈ Lv
      · rw [dif_pos h1, dif_pos ⟨h1.2, h1.1⟩]; exact psymm _ _
      · rw [dif_neg h1, dif_neg (fun h' => h1 ⟨h'.2, h'.1⟩)]
    · intro a b; simp only [w₀]; split_ifs
      · exact pK _ _
      · positivity
    · intro a b hab
      simp only [w₀] at hab
      split_ifs at hab with h1
      · obtain ⟨hz1, hz2, hadj⟩ := psupp _ _ hab
        simp only [Z, mem_filter, mem_univ, true_and] at hz1 hz2
        exact ⟨h1.1, h1.2, hz1, hz2, hadj.2.2.1, hadj.2.2.2⟩
      · exact absurd rfl hab
    · intro a ha haU
      rw [hsumout a ha]
      exact pout ⟨a, ha⟩ (by simp only [Z, mem_filter, mem_univ, true_and]; exact haU)
    · intro b hb hbU
      rw [hsumin b hb]
      exact pin ⟨b, hb⟩ (by simp only [Z, mem_filter, mem_univ, true_and]; exact hbU)

end X1362
