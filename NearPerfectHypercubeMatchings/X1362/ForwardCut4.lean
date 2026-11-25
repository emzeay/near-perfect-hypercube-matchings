import X1362.ForwardCut3
import X1362.PhaseCount

/-!
# The forward-cut bound, part 4: the phase contradiction

`X1362-proof.md` l. 3242–3306. Sources `S` (even) and targets `T` (odd) of
live nonreserve labels with `Δ = |S| - |T| ≥ -c₁ s / Nw` and at most
`c₂ s` live forward edges give, by `cross_le` and `near_half_box`, a cut
close to a coordinate half. All but few edges of one phase of that half are
then live forward edges or pairs of `P`; the pairs are mostly in `M`. If no
phase of `M` is nearly full, this is impossible: the live forward count is
more than `c₂ s`.

The hypothesis `hnoweak` (no phase of `M` is nearly full) is the
no-weak-axis input; the weak-slab variant (l. 3299–3306) is discharged where
this theorem is applied.
-/

namespace X1362

open Finset SimpleGraph

variable {N D R : ℕ}

lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → Prop)
    [DecidablePred p] : (univ.filter fun x => p (e x)).card = (univ.filter p).card :=
  card_bij (fun x _ => e x) (by intro x hx; simpa using hx) (fun _ _ _ _ h => e.injective h)
    (fun y hy => ⟨e.symm y, by simpa using hy, by simp⟩)

open Classical in
/-- Good non-pair phase edges are live forward edges. -/
theorem phase_live_le (ψ : cubeGraph N ≃g boxHost D R) (F : Finset (Cube D))
    (P : SimpleGraph (Cube D × Cube R)) (col : Cube D × Cube R → Bool)
    (hcol : ∀ x, col (ψ x) = true ↔ IsEven x) (Int' S T : Finset (Cube D × Cube R))
    (hT : ∀ v ∈ T, col v = false)
    (C' : Finset (Cube N)) (hagree : ∀ x, (ψ x).1 ∉ F → (x ∈ C' ↔ ψ x ∈ S ∪ T)) (i : Fin N) (c : Bool) :
    ((phaseSet i c).filter fun x =>
        x ∉ (univ.filter fun x => (x ∈ C') ≠ (x i = c) ∨ (ψ x).1 ∈ F ∨ ψ x ∈ Int') ∧
        flip i x ∉ (univ.filter fun x => (x ∈ C') ≠ (x i = c) ∨ (ψ x).1 ∈ F ∨ ψ x ∈ Int') ∧
        ¬ P.Adj (ψ x) (ψ (flip i x))).card ≤
      eB (liveG (boxHost D R) P ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int')) S T := by
  set L := liveG (boxHost D R) P ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int')
  have heB : eB L S T = (S.sigma fun v => univ.filter fun w => L.Adj v w ∧ w ∉ T).card := by
    rw [card_sigma]; rfl
  rw [heB]
  apply card_le_card_of_injOn (fun x => (⟨ψ x, ψ (flip i x)⟩ : Σ _ : Cube D × Cube R, Cube D × Cube R))
  · intro x hx
    simp only [mem_coe, mem_filter, mem_univ, true_and, not_or, not_not, phaseSet] at hx
    obtain ⟨⟨hev, hxi⟩, ⟨hC1, hF1, hI1⟩, ⟨hC2, hF2, hI2⟩, hPa⟩ := hx
    have hxC : x ∈ C' := by rw [hC1]; exact hxi
    have hfC : flip i x ∉ C' := by
      rw [hC2, flip_apply_self, hxi]; cases c <;> simp
    have hxST := (hagree x hF1).mp hxC
    have hfST : ψ (flip i x) ∉ S ∪ T := fun h => hfC ((hagree _ hF2).mpr h)
    have hxS : ψ x ∈ S := by
      rcases mem_union.mp hxST with h | h
      · exact h
      · have := hT _ h; rw [(hcol x).mpr hev] at this; exact absurd this (by simp)
    simp only [mem_coe, mem_sigma, mem_filter, mem_univ, true_and]
    refine ⟨hxS, ⟨?_, ?_, ψ.map_adj_iff.mpr (adj_flip i x), hPa⟩, fun h => hfST (mem_union_right _ h)⟩
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hF1⟩, hI1⟩
    · exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hF2⟩, hI2⟩
  · intro x _ y _ h
    simp only [Sigma.mk.injEq] at h
    exact ψ.injective h.1

lemma two_pow_eq_box (ψ : cubeGraph N ≃g boxHost D R) : (2 : ℕ) ^ N = 2 ^ D * 2 ^ R := by
  have := Fintype.card_congr ψ.toEquiv
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact this

open Classical in
/-- **The absolute forward-cut bound.** -/
theorem forward_cut (hBB : BonamiBeckner) (ψ : cubeGraph N ≃g boxHost D R) (hN2 : 2 ≤ N)
    (F : Finset (Cube D)) {sF : ℕ} (hsF : ∀ b, (flagD F b).card ≤ sF) (hD : 10 * sF + 10 ≤ D)
    (P M : SimpleGraph (Cube D × Cube R)) (hP : IsMatchingGraph P) (col : Cube D × Cube R → Bool)
    (hbip : ∀ u v, (boxHost D R).Adj u v → col u ≠ col v) (hcol : ∀ x, col (ψ x) = true ↔ IsEven x)
    (Int' : Finset (Cube D × Cube R)) (hInt : Int' ⊆ univ.filter fun q : Cube D × Cube R => q.1 ∉ F)
    (w : Cube D × Cube R → Cube D × Cube R → ℝ) (Nw ω : ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u.1 ∉ F ∧ v.1 ∉ F ∧ (boxHost D R).Adj u v)
    (hw1 : ∀ u v, u.1 ∉ F → v.1 ∉ F → (boxHost D R).Adj u v → 1 ≤ w u v) (hwω : ∀ u v, w u v ≤ 1 + ω)
    (hω : 0 ≤ ω) (hdeg : ∀ v : Cube D × Cube R, v.1 ∉ F → ∑ u, w v u = Nw) (Δm : ℕ)
    (hΔm : ∀ v, (univ.filter fun u => (boxHost D R).Adj v u).card ≤ Δm)
    (S T : Finset (Cube D × Cube R))
    (hS : ∀ v ∈ S, (v.1 ∉ F ∧ v ∉ Int') ∧ col v = true) (hT : ∀ v ∈ T, (v.1 ∉ F ∧ v ∉ Int') ∧ col v = false)
    (hs1 : 1 ≤ (S ∪ T).card)
    (hNRs : (S ∪ T).card ≤ ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ (S ∪ T)).card)
    {c₁ c₂ κ η ηr ηi : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hNw : 1 + ω ≤ Nw)
    (hΔ : -(c₁ * ((S.card : ℝ) + T.card) / Nw) ≤ (S.card : ℝ) - T.card)
    (hκ : (1 + 30 * sF / D) * (1 + (ω + c₁ + 2 * (1 + ω) * c₂ +
      2 * (1 + ω) * Δm * Int'.card / (S ∪ T).card)) + 1 / (2 * (S ∪ T).card) ≤ 1 + κ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 10)
    (hnoweak : ∀ (i : Fin N) (c : Bool),
      (((phaseSet i c).filter fun x => M.Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤ 99 / 100 * (2 ^ N / 4))
    (hnew : ∀ (i : Fin N) (c : Bool),
      (((phaseSet i c).filter fun x => P.Adj (ψ x) (ψ (flip i x)) ∧ ¬ M.Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤
        η * 2 ^ N)
    (hres : ((univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card : ℝ) ≤ ηr * 2 ^ N)
    (hIc : (Int'.card : ℝ) ≤ ηi * 2 ^ N)
    (hnum : 2 * (25 * κ ^ ((1 : ℝ) / 4) + ηr + ηi) + c₂ + η < 1 / 400) :
    c₂ * ((S.card : ℝ) + T.card) <
      eB (liveG (boxHost D R) P ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int')) S T := by
  set NR := univ.filter fun q : Cube D × Cube R => q.1 ∉ F
  by_contra hcon
  push Not at hcon
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (hS v h1).2; rw [(hT v h2).2] at this; exact absurd this (by simp)
  have hS' : ∀ v ∈ S, v ∈ NR \ Int' ∧ col v = true := fun v hv =>
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hS v hv).1.1⟩, (hS v hv).1.2⟩, (hS v hv).2⟩
  have hT' : ∀ v ∈ T, v ∈ NR \ Int' ∧ col v = false := fun v hv =>
    ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hT v hv).1.1⟩, (hT v hv).1.2⟩, (hT v hv).2⟩
  have hX := cross_le (boxHost D R) P hP col hbip NR Int' hInt w Nw ω hsymm
    (fun u v h => by obtain ⟨a, b, c⟩ := hsupp u v h; exact ⟨by simpa [NR] using a, by simpa [NR] using b, c⟩)
    (fun u v hu hv => hw1 u v (by simpa [NR] using hu) (by simpa [NR] using hv)) hwω hω
    (fun v hv => hdeg v (by simpa [NR] using hv)) Δm hΔm S T hS' hT' hc₁ hNw hΔ hcon
  set s : ℝ := ((S ∪ T).card : ℝ)
  have hs0 : (0 : ℝ) < s := by simp only [s]; exact_mod_cast hs1
  set κ₀ := ω + c₁ + 2 * (1 + ω) * c₂ + 2 * (1 + ω) * Δm * Int'.card / s
  have hκ₀ : 0 ≤ κ₀ := by simp only [κ₀]; positivity
  have hX' : ∑ q ∈ NR, ((univ.filter fun v => (boxHost D R).Adj q v ∧ v.1 ∉ F ∧
      (q ∈ S ∪ T) ≠ (v ∈ S ∪ T)).card : ℝ) ≤ 2 * (1 + κ₀) * s := by
    have e : 2 * (1 + κ₀) * s = 2 * (1 + ω + c₁ + 2 * (1 + ω) * c₂) * s + 4 * (1 + ω) * Δm * Int'.card := by
      simp only [κ₀]; field_simp; ring
    rw [e]
    convert hX using 4 with q _ v
    simp [NR]
  obtain ⟨C', hagree, i, c, hhalf⟩ := near_half_box hBB ψ F hsF hD (S ∪ T)
    (fun q hq => by rcases mem_union.mp hq with h | h; exacts [(hS q h).1.1, (hT q h).1.1]) hs1 hNRs
    hX' hκ hκ0 hκ1 hκ₀
  -- the bad labels
  set Bad := univ.filter fun x : Cube N => (x ∈ C') ≠ (x i = c) ∨ (ψ x).1 ∈ F ∨ ψ x ∈ Int'
  have hBad : (Bad.card : ℝ) ≤ (25 * κ ^ ((1 : ℝ) / 4) + ηr + ηi) * 2 ^ N := by
    have hsub : Bad ⊆ (univ.filter fun x : Cube N => (x ∈ C') ≠ (x i = c)) ∪
        (univ.filter fun x : Cube N => (ψ x).1 ∈ F) ∪ (univ.filter fun x : Cube N => ψ x ∈ Int') := by
      intro x hx
      simp only [Bad, mem_filter, mem_univ, true_and] at hx
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have h1 := card_le_card hsub
    have h2 := card_union_le ((univ.filter fun x : Cube N => (x ∈ C') ≠ (x i = c)) ∪
        (univ.filter fun x : Cube N => (ψ x).1 ∈ F)) (univ.filter fun x : Cube N => ψ x ∈ Int')
    have h3 := card_union_le (univ.filter fun x : Cube N => (x ∈ C') ≠ (x i = c))
        (univ.filter fun x : Cube N => (ψ x).1 ∈ F)
    have e2 : (univ.filter fun x : Cube N => (ψ x).1 ∈ F).card =
        (univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card :=
      card_filter_equiv ψ.toEquiv (fun q => q.1 ∈ F)
    have e3 : (univ.filter fun x : Cube N => ψ x ∈ Int').card = Int'.card :=
      (card_filter_equiv ψ.toEquiv (fun q => q ∈ Int')).trans (by congr 1; ext q; simp)
    have h4 : (Bad.card : ℝ) ≤ (univ.filter fun x : Cube N => (x ∈ C') ≠ (x i = c)).card +
        (univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card + Int'.card := by
      have : Bad.card ≤ (univ.filter fun x : Cube N => (x ∈ C') ≠ (x i = c)).card +
          (univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card + Int'.card := by omega
      exact_mod_cast this
    linarith
  -- the phase count
  obtain ⟨j, hij⟩ : ∃ j : Fin N, i ≠ j := by
    by_cases h : (i : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => by rw [Fin.ext_iff] at e; simp at e; omega⟩
  have hph := card_phaseSet i j hij c
  have hpc : (phaseSet i c).card ≤ ((phaseSet i c).filter fun x => M.Adj (ψ x) (ψ (flip i x))).card +
      2 * Bad.card + ((phaseSet i c).filter fun x => x ∉ Bad ∧ flip i x ∉ Bad ∧
        ¬ P.Adj (ψ x) (ψ (flip i x))).card +
      ((phaseSet i c).filter fun x => P.Adj (ψ x) (ψ (flip i x)) ∧ ¬ M.Adj (ψ x) (ψ (flip i x))).card :=
    phase_count i c Bad (P.comap ψ.toEmbedding.toEmbedding) (M.comap ψ.toEmbedding.toEmbedding)
  have hlive : ((phaseSet i c).filter fun x => x ∉ Bad ∧ flip i x ∉ Bad ∧
        ¬ P.Adj (ψ x) (ψ (flip i x))).card ≤ eB (liveG (boxHost D R) P (NR \ Int')) S T :=
    phase_live_le ψ F P col hcol Int' S T (fun v hv => (hT v hv).2) C' hagree i c
  have hsN : s ≤ 2 ^ N := by
    have := card_le_univ (S ∪ T)
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, ← two_pow_eq_box ψ] at this
    simp only [s]; exact_mod_cast this
  have hpcR : ((phaseSet i c).card : ℝ) ≤
      (((phaseSet i c).filter fun x => M.Adj (ψ x) (ψ (flip i x))).card : ℝ) + 2 * Bad.card +
      (eB (liveG (boxHost D R) P (NR \ Int')) S T : ℝ) +
      (((phaseSet i c).filter fun x => P.Adj (ψ x) (ψ (flip i x)) ∧ ¬ M.Adj (ψ x) (ψ (flip i x))).card : ℝ) := by
    exact_mod_cast hpc.trans (by omega)
  have hphR : ((phaseSet i c).card : ℝ) = 2 ^ N / 4 := by
    have : ((phaseSet i c).card : ℝ) * 4 = 2 ^ N := by exact_mod_cast hph
    linarith
  have hlive' := hcon
  have hcs : c₂ * ((S.card : ℝ) + T.card) ≤ c₂ * 2 ^ N := by
    have : ((S.card : ℝ) + T.card) = s := by simp only [s]; rw [card_union_of_disjoint hST]; push_cast; ring
    rw [this]; exact mul_le_mul_of_nonneg_left hsN hc₂
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  nlinarith [hnoweak i c, hnew i c, hBad, hpcR, hphR, hcs, hlive']

end X1362
