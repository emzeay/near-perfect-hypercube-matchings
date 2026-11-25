import X1362.RepairFwd
import X1362.RepairReg
import X1362.RepairSmall

/-!
# The cut condition on the live labels

`X1362-proof.md` l. 3318–3349 on the subtype of live labels
`Lv = NR \ Int`: weighted regularity (`live_hreg`, from `reg_le`) and the
forward-cut input (`live_hfwd`) feed `hcut_of_cases`, which gives the `hcut`
hypothesis of `diffuse_repair_q` (`live_hcut`). The two small-set estimates
remain inputs; they come from the survivor-capacity assignments through
`cut_of_assign` and `cut_test_rev`.
-/

namespace X1362

open Finset SimpleGraph

variable {N D R : ℕ}

open Classical in
/-- **Weighted regularity on the live labels.** -/
theorem live_hreg (P : SimpleGraph (Cube D × Cube R)) (hP : IsMatchingGraph P) (col : Cube D × Cube R → Bool)
    (hbip : ∀ u v, (boxHost D R).Adj u v → col u ≠ col v) (F : Finset (Cube D))
    (Int' : Finset (Cube D × Cube R))
    (w : Cube D × Cube R → Cube D × Cube R → ℝ) (Nw ω : ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u.1 ∉ F ∧ v.1 ∉ F ∧ (boxHost D R).Adj u v)
    (hw1 : ∀ u v, u.1 ∉ F → v.1 ∉ F → (boxHost D R).Adj u v → 1 ≤ w u v) (hwω : ∀ u v, w u v ≤ 1 + ω)
    (hω : 0 ≤ ω) (hdeg : ∀ v : Cube D × Cube R, v.1 ∉ F → ∑ u, w v u = Nw) (Δm : ℕ)
    (hΔm : ∀ v, (univ.filter fun u => (boxHost D R).Adj v u).card ≤ Δm) :
    let Lv := (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'
    let H := (liveG (boxHost D R) P Lv).comap (Function.Embedding.subtype fun q => q ∈ Lv)
    ∀ S T : Finset {q // q ∈ Lv}, (∀ v ∈ S, col v = true) → (∀ v ∈ T, col v = false) →
      Nw * ((S.card : ℝ) - T.card) ≤
        (1 + ω) * (eB H S T + min (S.card : ℝ)
          ((univ.filter fun v : {q // q ∈ Lv} => col v = false) \ T).card + Δm * Int'.card) := by
  intro Lv H S T hS hT
  set NR := univ.filter fun q : Cube D × Cube R => q.1 ∉ F
  set emb := Function.Embedding.subtype fun q => q ∈ Lv
  have hLvG : ∀ u v, (liveG (boxHost D R) P Lv).Adj u v → u ∈ Lv ∧ v ∈ Lv := fun u v h => ⟨h.1, h.2.1⟩
  have hS0 : ∀ v ∈ S.map emb, v ∈ NR \ Int' ∧ col v = true := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := mem_map.mp hv; exact ⟨u.2, hS u hu⟩
  have hT0 : ∀ v ∈ T.map emb, v ∈ NR \ Int' ∧ col v = false := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := mem_map.mp hv; exact ⟨u.2, hT u hu⟩
  have h := reg_le (boxHost D R) P hP col hbip NR Int' w Nw ω hsymm
    (fun u v h => by obtain ⟨a, b, c⟩ := hsupp u v h; exact ⟨by simpa [NR] using a, by simpa [NR] using b, c⟩)
    (fun u v hu hv => hw1 u v (by simpa [NR] using hu) (by simpa [NR] using hv)) hwω hω
    (fun v hv => hdeg v (by simpa [NR] using hv)) Δm hΔm (S.map emb) (T.map emb) hS0 hT0
  have hOc : (((NR \ Int').filter fun v => col v = false) \ T.map emb) =
      ((univ.filter fun v : {q // q ∈ Lv} => col v = false) \ T).map emb := by
    ext v
    simp only [mem_sdiff, mem_filter, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hv, hc⟩, hvT⟩
      refine ⟨⟨v, mem_sdiff.mpr hv⟩, ⟨hc, fun h' => hvT ⟨⟨v, mem_sdiff.mpr hv⟩, h', rfl⟩⟩, rfl⟩
    · rintro ⟨u, ⟨hc, huT⟩, rfl⟩
      refine ⟨⟨mem_sdiff.mp u.2, hc⟩, ?_⟩
      rintro ⟨u', hu', he⟩
      rw [Subtype.ext he] at hu'; exact huT hu'
  rw [hOc, card_map, card_map, card_map, ← eB_subtype Lv _ hLvG S T] at h
  exact h

open Classical in
/-- **The `hcut` input of the repair on the live labels.** -/
theorem live_hcut (hBB : BonamiBeckner) (ψ : cubeGraph N ≃g boxHost D R) (hN2 : 2 ≤ N)
    (F : Finset (Cube D)) {sF : ℕ} (hsF : ∀ b, (flagD F b).card ≤ sF) (hD : 10 * sF + 10 ≤ D)
    (P M : SimpleGraph (Cube D × Cube R)) (hP : IsMatchingGraph P) (col : Cube D × Cube R → Bool)
    (hbip : ∀ u v, (boxHost D R).Adj u v → col u ≠ col v) (hcol : ∀ x, col (ψ x) = true ↔ IsEven x)
    (Int' : Finset (Cube D × Cube R)) (hInt : Int' ⊆ univ.filter fun q : Cube D × Cube R => q.1 ∉ F)
    (w : Cube D × Cube R → Cube D × Cube R → ℝ) (Nw ω : ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u.1 ∉ F ∧ v.1 ∉ F ∧ (boxHost D R).Adj u v)
    (hw1 : ∀ u v, u.1 ∉ F → v.1 ∉ F → (boxHost D R).Adj u v → 1 ≤ w u v) (hwω : ∀ u v, w u v ≤ 1 + ω)
    (hω : 0 ≤ ω) (hdeg : ∀ v : Cube D × Cube R, v.1 ∉ F → ∑ u, w v u = Nw) (Δm : ℕ)
    (hΔm : ∀ v, (univ.filter fun u => (boxHost D R).Adj v u).card ≤ Δm)
    {s₀ c₁ c₂ κ η ηr ηi : ℝ} (hs₀ : 0 ≤ s₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hNw : 1 + ω ≤ Nw)
    (hκ : ∀ s : ℝ, s₀ < s → (1 + 30 * sF / D) * (1 + (ω + c₁ + 2 * (1 + ω) * c₂ +
      2 * (1 + ω) * Δm * Int'.card / s)) + 1 / (2 * s) ≤ 1 + κ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 10)
    (hnoweak : ∀ (i : Fin N) (c : Bool),
      (((phaseSet i c).filter fun x => M.Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤ 99 / 100 * (2 ^ N / 4))
    (hnew : ∀ (i : Fin N) (c : Bool),
      (((phaseSet i c).filter fun x => P.Adj (ψ x) (ψ (flip i x)) ∧ ¬ M.Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤
        η * 2 ^ N)
    (hres : ((univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card : ℝ) ≤ ηr * 2 ^ N)
    (hIc : (Int'.card : ℝ) ≤ ηi * 2 ^ N)
    (hnum : 2 * (25 * κ ^ ((1 : ℝ) / 4) + ηr + ηi) + c₂ + η < 1 / 400)
    (hshores : (univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
        col v = true).card =
      (univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
        col v = false).card)
    (K L0 : ℕ) (hL0 : 0 < L0) {q δ₄ lam₂ ε : ℝ}
    (hsmallS : ∀ S T : Finset {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'},
      (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      (S.card : ℝ) ≤ s₀ → δ₄ * S.card ≤ T.card + (K / L0 : ℝ) *
        eB ((liveG (boxHost D R) P ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int')).comap
          (Function.Embedding.subtype _)) S T - S.card)
    (hsmallT : ∀ S T : Finset {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'},
      (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      (((univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
          col v = false) \ T).card : ℝ) ≤ s₀ →
      δ₄ * ((univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
          col v = false) \ T).card ≤ T.card + (K / L0 : ℝ) *
        eB ((liveG (boxHost D R) P ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int')).comap
          (Function.Embedding.subtype _)) S T - S.card)
    (hδ : 0 ≤ δ₄) (hq0 : 0 ≤ q) (hqδ : q ≤ δ₄ / 2) (hq2 : q ≤ 1 / 2) (hlam₁ : q ≤ c₁ / Nw)
    (hlam₂ : 0 < lam₂) (hX : (Δm * Int'.card : ℝ) ≤ ε * s₀) (hε : 0 ≤ ε)
    (hfc : q ≤ (K / L0 : ℝ) * c₂ - lam₂)
    (hrg1 : 1 ≤ (K / L0 : ℝ) * (Nw / (1 + ω) - (1 + ε) / lam₂))
    (hrg2 : q ≤ lam₂ * ((K / L0 : ℝ) * (Nw / (1 + ω) - (1 + ε) / lam₂) - 1)) :
    let Lv := (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'
    let H := (liveG (boxHost D R) P Lv).comap (Function.Embedding.subtype fun q => q ∈ Lv)
    ∀ S T : Finset {q // q ∈ Lv}, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) → S.Nonempty →
      L0 * S.card + L0 * growthF q (univ.filter fun v : {q // q ∈ Lv} => col v = true).card S.card ≤
        L0 * T.card + K * eB H S T := by
  intro Lv H
  exact hcut_of_cases (fun v : {q // q ∈ Lv} => col v) H K L0 hL0 (s₀ := s₀) (lam₁ := c₁ / Nw)
    (lam₂ := lam₂) (c₂ := c₂) (ω := ω) (Nw := Nw) (X := Δm * Int'.card) (ε := ε)
    hsmallS hsmallT
    (live_hfwd hBB ψ hN2 F hsF hD P M hP col hbip hcol Int' hInt w Nw ω hsymm hsupp hw1 hwω hω hdeg Δm hΔm
      hs₀ hc₁ hc₂ hNw hκ hκ0 hκ1 hnoweak hnew hres hIc hnum hshores)
    (live_hreg P hP col hbip F Int' w Nw ω hsymm hsupp hw1 hwω hω hdeg Δm hΔm)
    (by convert hshores) hδ hq0 hqδ hq2 hlam₁ hlam₂ hω hs₀ hX hε hfc hrg1 hrg2

end X1362
