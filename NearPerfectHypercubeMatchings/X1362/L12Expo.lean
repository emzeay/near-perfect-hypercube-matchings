import X1362.L12Test

/-!
# Exposure marginals

`X1362-proof.md` l. 3087–3092 ("by the one-label marginals"). A vertex is
exposed exactly when it is not covered (`expo_iff`); the covering events at
a vertex are disjoint, so its exposure probability is one minus its
weighted degree under exact marginals (**`pr_expo`**).
-/

namespace X1362

open Finset

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

lemma expo_iff (L : ℕ) (ω : V → Option V) (v : V) : F.expo L ω v ↔ ¬ F.covered L ω v := by
  unfold expo covered
  constructor
  · rintro ⟨h1, h2⟩ (h | ⟨w, hw, hsw⟩)
    · rw [h1] at h; exact absurd h (by simp)
    · have := ((F.sel_iff_eptr hw).mp hsw).1; rw [h2] at this; exact absurd this (by simp)
  · intro h
    push Not at h
    refine ⟨by simpa using h.1, ?_⟩
    rcases he : F.eptr L ω v with _ | w
    · rfl
    · exfalso
      have hpw := F.ptr_child (F.eptr_ptr he)
      have hs : F.sel L ω v = false := by simpa using h.1
      exact h.2 w hpw ((F.sel_iff_eptr hpw).mpr ⟨he, hs⟩)

open Classical in
lemma cover_ind (L : ℕ) (ω : V → Option V) (v : V) :
    (if F.covered L ω v then (1 : ℝ) else 0) =
      (if F.sel L ω v = true then (1 : ℝ) else 0) + ∑ w ∈ F.ch v, (if F.sel L ω w = true then (1 : ℝ) else 0) := by
  by_cases hs : F.sel L ω v = true
  · rw [if_pos (show F.covered L ω v from Or.inl hs), if_pos hs]
    have : ∀ w ∈ F.ch v, (if F.sel L ω w = true then (1 : ℝ) else 0) = 0 := by
      intro w hw
      rw [if_neg]; intro h; have := F.sel_not_par (mem_filter.mp hw).2 h; rw [hs] at this
      exact absurd this (by simp)
    rw [sum_eq_zero this]; ring
  · rw [if_neg hs, zero_add]
    by_cases hc : ∃ w, F.par w = some v ∧ F.sel L ω w = true
    · obtain ⟨w, hw, hsw⟩ := hc
      rw [if_pos (show F.covered L ω v from Or.inr ⟨w, hw, hsw⟩), sum_eq_single w]
      · rw [if_pos hsw]
      · intro w' hw' hne
        rw [if_neg]; intro h; exact hne (F.sel_unique (mem_filter.mp hw').2 hw h hsw)
      · intro h; exact absurd (show w ∈ F.ch v from mem_filter.mpr ⟨mem_univ _, hw⟩) h
    · rw [if_neg (show ¬ F.covered L ω v from by rintro (h | h) <;> [exact hs h; exact hc h])]
      symm; refine sum_eq_zero fun w hw => ?_
      rw [if_neg]; intro h; exact hc ⟨w, (mem_filter.mp hw).2, h⟩

/-- **The exposure marginal.** -/
theorem pr_expo {x p : V → ℝ} {c : ℝ} (hx : F.Params x c) (L : ℕ)
    (hm : ∀ v, (F.par v).isSome → pPr (F.plaw x) (fun ω => F.sel L ω v = true) = p v) (v : V) :
    pPr (F.plaw x) (fun ω => F.expo L ω v) = 1 - (F.up p v + ∑ w ∈ F.ch v, p w) := by
  classical
  have hp1 : ∀ i, ∑ o, F.plaw x i o = 1 := fun i => plaw_sum i
  have hcov : pPr (F.plaw x) (fun ω => F.covered L ω v) = F.up p v + ∑ w ∈ F.ch v, p w := by
    have h1 : pPr (F.plaw x) (fun ω => F.covered L ω v) =
        pPr (F.plaw x) (fun ω => F.sel L ω v = true) + ∑ w ∈ F.ch v, pPr (F.plaw x) (fun ω => F.sel L ω w = true) := by
      unfold pPr pE
      rw [sum_comm (s := F.ch v), ← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      rw [← mul_sum, ← mul_add]; congr 1
      convert F.cover_ind L ω v using 3
      rename_i w _
      simp only []
      by_cases h : F.sel L ω w = true <;> simp [h]
    rw [h1]
    congr 1
    · by_cases hs : (F.par v).isSome
      · rw [hm v hs]; simp [up, hs]
      · have hr : F.par v = none := by simpa using hs
        rw [sel_root_pr hr]; simp [up, hr]
    · refine sum_congr rfl fun w hw => ?_
      exact hm w (by rw [(mem_filter.mp hw).2]; rfl)
  have : (fun ω => F.expo L ω v) = fun ω => ¬ F.covered L ω v := by
    funext ω; exact propext (F.expo_iff L ω v)
  rw [this, pPr_not' hp1, hcov]

open Classical in
/-- The mean of a linear test. -/
theorem pE_test {x : V → ℝ} (L : ℕ) (N : Finset V) (a : V → ℝ) :
    pE (F.plaw x) (F.test L N a) = ∑ y ∈ N, a y * pPr (F.plaw x) (fun ω => F.expo L ω y) := by
  unfold test
  rw [pE_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold pPr
  rw [← pE_mul_const]


end RForest

end X1362
