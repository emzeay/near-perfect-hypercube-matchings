import X1362.FG6
import X1362.T13Main

/-!
# The erased witness of the survivor section

`X1362-proof.md` l. 2886–2916. For a maximal matching of `Q_{d+1}` with `k`
holes of each parity and axis `j`, the fixed part (`fixed_part_cube`) gives
the erased columns `Om`. The chart `chartOf M hM j Om` then has `ka ≥ k/2`
active holes of each parity and `|Om| ≤ θ ka` with `θ = 3ξ`. Theorem 14
gives a feasible witness and Lemma 13 bounds its optional mass
(**`witness_stage`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

open Classical in
/-- A column holds at most one hole of each parity. -/
lemma card_holes_tag_le {M : (cubeGraph (d + 1)).Subgraph} (j : Fin (d + 1)) (Om : Finset (Cube d))
    (e : ZMod 2) :
    ((holes M).filter fun x => parity x = e ∧ (labEquiv j x).2 ∈ Om).card ≤ Om.card := by
  apply card_le_card_of_injOn (fun x => (labEquiv j x).2)
  · intro x hx; exact (Finset.mem_filter.mp hx).2.2
  · intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2.1
    have hy' := (Finset.mem_filter.mp hy).2.1
    have hl : lpar (labEquiv j x) = lpar (labEquiv j y) := by
      rw [lpar_labEquiv, lpar_labEquiv, hx', hy']
    have h2 : (labEquiv j x).2 = (labEquiv j y).2 := hxy
    have h1 : (labEquiv j x).1 = (labEquiv j y).1 := by
      unfold lpar at hl
      rw [h2] at hl
      have hl' : (if (labEquiv j x).1 then (1 : ZMod 2) else 0) = if (labEquiv j y).1 then 1 else 0 :=
        add_left_cancel hl
      cases h : (labEquiv j x).1 <;> cases h' : (labEquiv j y).1 <;> simp_all
    exact (labEquiv j).injective (Prod.ext h1 h2)

open Classical in
/-- **The erased witness with its mass bound.** -/
theorem witness_stage (hB : BrouwerFixedPoint) (hd : 1 ≤ d) {M : (cubeGraph (d + 1)).Subgraph}
    (hM : IsMaximalMatching M) (j : Fin (d + 1)) (k : ℕ) (hk : 0 < k)
    (hk0 : ((holes M).filter fun x => parity x = 0).card = k)
    (hk1 : ((holes M).filter fun x => parity x = 1).card = k)
    {lam ξ β D : ℝ} (hlam : 0 < lam) (hlam1 : 200 * lam ≤ 1) (hlξ : 384 * lam ≤ ξ) (hξ1 : ξ ≤ 1)
    (hξd : 36 ≤ ξ * d) (hexp : 18 * d * exp (-(ξ ^ 2 * d / 54)) ≤ 1) (hlk : 1 ≤ lam * k)
    (hpad : 40 * ⌈lam * k⌉₊ * (9 * d ^ 2 + 1) + 2 * k + 10 * ⌈lam * k⌉₊ ≤ 2 ^ (d - 1))
    (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθs : 3 * ξ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hRA : 2000 * d * ErasedChart.R0 d + 200 * d ≤ D ^ 2) (hRB : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (hlog : logb 2 (64 * d * k) ≤ d - D / 2) :
    ∃ Om arm Sw, (chartOf M hM j ∅).FixedPart ⌈lam * k⌉₊ (3 * ξ * d) Om arm Sw ∧
      (Om.card : ℝ) ≤ 100 * lam * k ∧ lam * k ≤ ⌈lam * k⌉₊ ∧
      ∃ ka : ℕ, (k : ℝ) / 2 ≤ ka ∧ ka ≤ k ∧
        (univ.filter fun v => (chartOf M hM j Om).Hole v ∧ lpar v = 0).card = ka ∧
        (univ.filter fun v => (chartOf M hM j Om).Hole v ∧ lpar v = 1).card = ka ∧
        (∀ v, (chartOf M hM j Om).Act v →
          ((univ.filter fun i : Fin d => flip i v.2 ∈ (chartOf M hM j Om).Om ∪
            (chartOf M hM j Om).PO).card : ℝ) ≤ 3 * ξ * d) ∧
        ∃ pp : Lab d → ℝ, (∀ v, (chartOf M hM j Om).Act v → (chartOf M hM j Om).Cov v →
            (chartOf M hM j Om).Act ((chartOf M hM j Om).mate v) →
            pp ((chartOf M hM j Om).mate v) = pp v) ∧
          ∃ W : (chartOf M hM j Om).PWit β pp,
            ∑ x, ∑ y, ErasedChart.optP W x y ≤
              8 * (2 * (d * (3 * ka + 7 * Om.card)) / D) + 2 * ErasedChart.K1 (C := chartOf M hM j Om) := by
  obtain ⟨Om, arm, Sw, hF, hOm, hlk', heq, hθl⟩ :=
    fixed_part_cube hd hM j k hk0 hk1 hlam hlξ hξ1 hξd hexp hlk hpad
  set C := chartOf M hM j Om
  set ka := (univ.filter fun v => C.Hole v ∧ lpar v = 0).card
  have hka_eq := card_activeHoles (M := M) (hM := hM) (j := j) (Om := Om) 0
  have hle := card_holes_tag_le (M := M) j Om 0
  rw [hk0] at hka_eq
  have hkak : ka ≤ k := by
    show (univ.filter fun v : Lab d => (chartOf M hM j Om).Hole v ∧ lpar v = 0).card ≤ k
    rw [hka_eq]; exact Nat.sub_le _ _
  have hkar : (k : ℝ) - Om.card ≤ ka := by
    have : k ≤ ka + Om.card := by
      show k ≤ (univ.filter fun v : Lab d => (chartOf M hM j Om).Hole v ∧ lpar v = 0).card + Om.card
      rw [hka_eq]; omega
    have : (k : ℝ) ≤ ka + Om.card := by exact_mod_cast this
    linarith
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hk2 : (k : ℝ) / 2 ≤ ka := by nlinarith
  have hkapos : 0 < ka := by
    have : (0 : ℝ) < ka := by linarith
    exact_mod_cast this
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : (C.Om.card : ℝ) ≤ 3 * ξ * ka := by
    show (Om.card : ℝ) ≤ 3 * ξ * ka
    nlinarith
  have hkakr : (ka : ℝ) ≤ k := by exact_mod_cast hkak
  have hlogK : logb 2 (64 * d * ka) ≤ d - D / 2 := by
    refine le_trans (logb_le_logb_of_le (by norm_num) (by positivity) ?_) hlog
    exact mul_le_mul_of_nonneg_left hkakr (by positivity)
  have hξ0 : 0 ≤ ξ := by linarith
  obtain ⟨pp, hpp, ⟨W⟩⟩ := C.theorem14 hB (θ := 3 * ξ) (by omega) (by positivity) hβ0 hD0 hDd
    (fun v hv => by rw [mul_assoc] at hθl ⊢; simpa [mul_assoc] using hθl v hv) hθs hβs hRA hRB ka hkapos rfl
    (by rw [← heq]) hr hlogK
  have hlogB : logb 2 (d * (3 * (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card + 7 * C.Om.card)) ≤
      d - D / 2 := by
    refine le_trans (logb_le_logb_of_le (by norm_num) ?_ ?_) hlog
    · have : (0 : ℝ) < ka := by exact_mod_cast hkapos
      show 0 < (d : ℝ) * (3 * ka + 7 * Om.card)
      positivity
    · show (d : ℝ) * (3 * ka + 7 * Om.card) ≤ 64 * d * k
      have : (3 * ka + 7 * Om.card : ℝ) ≤ 64 * k := by nlinarith
      nlinarith
  obtain ⟨W', -, -, hmass⟩ := C.lemma13 W (by omega) hβ0.le hβ1 hD0 hlogB
  exact ⟨Om, arm, Sw, hF, hOm, hlk', ka, hk2, hkak, rfl, heq.symm, hθl, pp, hpp, W', hmass⟩

end X1362
