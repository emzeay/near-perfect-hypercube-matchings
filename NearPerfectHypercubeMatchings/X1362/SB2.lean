import X1362.SB1
import X1362.T13Main

/-!
# The sampler forest of a witness

`X1362-proof.md` l. 3007–3035 and 2634–2640. Round the preparatory layer of
a witness to the grid `1/q` (`grid_round`): its support is a rooted forest
on two copies of the labels (`Sum.inl` for the even shore, `Sum.inr` for the
odd shore). With the holes mandatory, this forest satisfies the sampler
`Target` with slack `β/2`, minimum weight `1/q` and degree bound `q + 1`,
provided `2 ≤ βq` (**`pwit_forest`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

open Classical in
/-- The mandatory copies: even holes on the even shore, odd holes on the odd shore. -/
noncomputable def holeSet (C : ErasedChart d) : Finset (Lab d ⊕ Lab d) :=
  (univ.filter fun x => C.Hole x ∧ lpar x = 0).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (univ.filter fun y => C.Hole y ∧ lpar y = 1).map ⟨Sum.inr, Sum.inr_injective⟩

open Classical in
lemma mem_holeSet_inl (x : Lab d) : Sum.inl x ∈ C.holeSet ↔ C.Hole x ∧ lpar x = 0 := by
  simp [holeSet]

open Classical in
lemma mem_holeSet_inr (y : Lab d) : Sum.inr y ∈ C.holeSet ↔ C.Hole y ∧ lpar y = 1 := by
  simp [holeSet]

lemma row_le (W : C.PWit β pp) (hβ1 : β ≤ 1) (x : Lab d) (hx : ¬ (C.Hole x ∧ lpar x = 0)) :
    ∑ y, W.p x y ≤ 1 - β := by
  by_cases h : C.Act x ∧ C.Cov x ∧ lpar x = 0
  · exact W.pcov0 x h.1 h.2.1 h.2.2
  · have : ∀ y, W.p x y = 0 := fun y => by
      by_contra hne
      obtain ⟨h1, -, h3, -⟩ := W.p_supp x y hne
      exact h ⟨h1, by by_contra hc; exact hx ⟨⟨h1, hc⟩, h3⟩, h3⟩
    simp [this]; linarith

lemma col_le (W : C.PWit β pp) (hβ1 : β ≤ 1) (y : Lab d) (hy : ¬ (C.Hole y ∧ lpar y = 1)) :
    ∑ x, W.p x y ≤ 1 - β := by
  by_cases h : C.Act y ∧ C.Cov y ∧ lpar y = 1
  · exact W.pcov1 y h.1 h.2.1 h.2.2
  · have : ∀ x, W.p x y = 0 := fun x => by
      by_contra hne
      have hP := W.p_supp x y hne
      have h1 := lpar_parc_one hP
      exact h ⟨hP.2.1, by by_contra hc; exact hy ⟨⟨hP.2.1, hc⟩, h1⟩, h1⟩
    simp [this]; linarith

lemma ge_inv_of_grid {q : ℕ} (hq : 0 < q) {t : ℝ} (ht : 0 < t) (hk : ∃ k : ℕ, (q : ℝ) * t = k) :
    1 / (q : ℝ) ≤ t := by
  obtain ⟨k, hk⟩ := hk
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hk1 : (1 : ℝ) ≤ k := by
    have : (0 : ℝ) < k := by rw [← hk]; positivity
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne')
  rw [div_le_iff₀ hqr]; linarith

lemma ceil_le_add {s : ℝ} (hs : 0 ≤ s) : (⌈s⌉₊ : ℝ) ≤ s + 1 := (Nat.ceil_lt_add_one hs).le

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The sampler forest of a witness.** -/
theorem pwit_forest (W : C.PWit β pp) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (q : ℕ) (hq : 0 < q)
    (hqβ : 2 ≤ β * q) {G : Type} [Fintype G] [DecidableEq G] (gr : Lab d → G) :
    ∃ (w' : Lab d → Lab d → ℝ) (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
      (hdep : ∀ v u, par v = some u → dep u < dep v),
      (∀ a b, ∃ k : ℕ, (q : ℝ) * w' a b = k) ∧ (∀ a b, 0 ≤ w' a b) ∧ (∀ a b, 0 < w' a b → 0 < W.p a b) ∧
      (∀ g, (⌊(q : ℝ) * ∑ a ∈ univ.filter (fun a => gr a = g), ∑ b, W.p a b⌋₊ : ℝ) ≤
          q * ∑ a ∈ univ.filter (fun a => gr a = g), ∑ b, w' a b ∧
        (q : ℝ) * ∑ a ∈ univ.filter (fun a => gr a = g), ∑ b, w' a b ≤
          ⌈(q : ℝ) * ∑ a ∈ univ.filter (fun a => gr a = g), ∑ b, W.p a b⌉₊) ∧
      (∀ h, (⌊(q : ℝ) * ∑ b ∈ univ.filter (fun b => gr b = h), ∑ a, W.p a b⌋₊ : ℝ) ≤
          q * ∑ b ∈ univ.filter (fun b => gr b = h), ∑ a, w' a b ∧
        (q : ℝ) * ∑ b ∈ univ.filter (fun b => gr b = h), ∑ a, w' a b ≤
          ⌈(q : ℝ) * ∑ b ∈ univ.filter (fun b => gr b = h), ∑ a, W.p a b⌉₊) ∧
      ((q : ℝ) * ∑ a, ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ a, ∑ b, W.p a b⌉₊) ∧
      (∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
        (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊) ∧
      (∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
        (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊) ∧
      (∀ v u, par v = some u → 0 < pairW w' v u) ∧
      (∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a)) ∧
      (rfOf par dep hdep C.holeSet).Target (X1362.ewt w' par) (β / 2) (1 / q) (q + 1) ∧
      (rfOf par dep hdep C.holeSet).Indep := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hβ1' : β ≤ 1 := by linarith
  obtain ⟨w', hgrid, h0, hsupp, hrow, hcol, hexA, hexB, hgA, hgB, htot, par, dep, hpar, hroot⟩ :=
    GR.grid_round W.p W.p_nonneg q hq gr gr
  set hdep : ∀ v u, par v = some u → dep u < dep v := fun v u h => (hpar v u h).1
  set F := rfOf par dep hdep C.holeSet
  have hdegA := deg_inl w' h0 par dep hpar hroot C.holeSet
  have hdegB := deg_inr w' h0 par dep hpar hroot C.holeSet
  -- row and column sums of the rounded weights
  have hqinv : 1 / (q : ℝ) ≤ β / 2 := by rw [div_le_iff₀ hqr]; linarith
  have hrowA : ∀ x, ¬ (C.Hole x ∧ lpar x = 0) → ∑ b, w' x b ≤ 1 - β / 2 := by
    intro x hx
    have h1 := (hrow x).2
    have h2 := row_le W hβ1' x hx
    have h3 : 0 ≤ ∑ b, W.p x b := sum_nonneg fun b _ => W.p_nonneg x b
    have h4 := ceil_le_add (mul_nonneg hqr.le h3)
    have : (q : ℝ) * ∑ b, w' x b ≤ q * (1 - β / 2) := by nlinarith
    exact le_of_mul_le_mul_left this hqr
  have hrowB : ∀ y, ¬ (C.Hole y ∧ lpar y = 1) → ∑ a, w' a y ≤ 1 - β / 2 := by
    intro y hy
    have h1 := (hcol y).2
    have h2 := col_le W hβ1' y hy
    have h3 : 0 ≤ ∑ a, W.p a y := sum_nonneg fun a _ => W.p_nonneg a y
    have h4 := ceil_le_add (mul_nonneg hqr.le h3)
    have : (q : ℝ) * ∑ a, w' a y ≤ q * (1 - β / 2) := by nlinarith
    exact le_of_mul_le_mul_left this hqr
  have hholeA : ∀ x, C.Hole x ∧ lpar x = 0 → ∑ b, w' x b = 1 := by
    intro x hx
    have hs : ∑ b, W.p x b = 1 := W.phole0 x hx.1 hx.2
    rw [hexA x q (by rw [hs, mul_one])]; exact hs
  have hholeB : ∀ y, C.Hole y ∧ lpar y = 1 → ∑ a, w' a y = 1 := by
    intro y hy
    have hs : ∑ a, W.p a y = 1 := W.phole1 y hy.1 hy.2
    rw [hexB y q (by rw [hs, mul_one])]; exact hs
  have hpairpos : ∀ v u, par v = some u → 0 < pairW w' v u := by
    intro v u h
    have hs := (hpar v u h).2
    rcases u with a | b <;> rcases v with a' | b' <;> simp_all [GR.SuppAdj, pairW]
  have hpairgrid : ∀ v u, ∃ k : ℕ, (q : ℝ) * pairW w' v u = k := by
    intro v u
    rcases v with a | b <;> rcases u with a' | b' <;> simp only [pairW] <;>
      first | exact hgrid _ _ | exact ⟨0, by simp⟩
  have hewt_ge : ∀ v u, par v = some u → 1 / (q : ℝ) ≤ X1362.ewt w' par v := by
    intro v u h
    have : X1362.ewt w' par v = pairW w' v u := by simp [X1362.ewt, h]
    rw [this]; exact ge_inv_of_grid hq (hpairpos v u h) (hpairgrid v u)
  have hewt0 : ∀ v, 0 ≤ X1362.ewt w' par v := by
    intro v; unfold X1362.ewt
    split
    · rename_i u _
      rcases v with a | b <;> rcases u with a' | b' <;> simp only [pairW] <;> first | exact h0 _ _ | exact le_rfl
    · exact le_rfl
  -- degrees in the forest
  have hdeg : ∀ u, F.up (X1362.ewt w' par) u + ∑ c ∈ F.ch u, X1362.ewt w' par c ≤ 1 ∧
      (u ∈ C.holeSet → F.up (X1362.ewt w' par) u + ∑ c ∈ F.ch u, X1362.ewt w' par c = 1) ∧
      (u ∉ C.holeSet → F.up (X1362.ewt w' par) u + ∑ c ∈ F.ch u, X1362.ewt w' par c ≤ 1 - β / 2) := by
    intro u
    rcases u with x | y
    · rw [hdegA x]
      by_cases hx : C.Hole x ∧ lpar x = 0
      · refine ⟨(hholeA x hx).le, fun _ => hholeA x hx, fun h => absurd ((mem_holeSet_inl x).mpr hx) h⟩
      · exact ⟨(hrowA x hx).trans (by linarith), fun h => absurd ((mem_holeSet_inl x).mp h) hx,
          fun _ => hrowA x hx⟩
    · rw [hdegB y]
      by_cases hy : C.Hole y ∧ lpar y = 1
      · refine ⟨(hholeB y hy).le, fun _ => hholeB y hy, fun h => absurd ((mem_holeSet_inr y).mpr hy) h⟩
      · exact ⟨(hrowB y hy).trans (by linarith), fun h => absurd ((mem_holeSet_inr y).mp h) hy,
          fun _ => hrowB y hy⟩
  have hindep : F.Indep := by
    intro v u h ⟨hv, hu⟩
    have hpos := hpairpos v u h
    have hs := (hpar v u h).2
    rcases v with a | b <;> rcases u with a' | b'
    · simp [GR.SuppAdj] at hs
    · have ha := (mem_holeSet_inl a).mp hv
      have hb := (mem_holeSet_inr b').mp hu
      have hp := W.p_supp a b' (hsupp a b' (by simpa [pairW] using hpos)).ne'
      exact C.holes_indep ha.1 hb.1 hp.2.2.2.1
    · have ha := (mem_holeSet_inl a').mp hu
      have hb := (mem_holeSet_inr b).mp hv
      have hp := W.p_supp a' b (hsupp a' b (by simpa [pairW] using hpos)).ne'
      exact C.holes_indep ha.1 hb.1 hp.2.2.2.1
    · simp [GR.SuppAdj] at hs
  refine ⟨w', par, dep, hdep, hgrid, h0, hsupp, hgA, hgB, htot.2, hrow, hcol, hpairpos, hroot, ?_, hindep⟩
  refine ⟨hewt0, fun v hv => ?_, by positivity, by linarith, by linarith, fun u hu => (hdeg u).2.1 hu,
    fun u hu => (hdeg u).2.2 hu, fun v u h hvu => hindep v u h hvu, fun u => ?_, by omega⟩
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hv
    exact hewt_ge v u hu
  · -- at most `q` children
    have hsum : ∑ c ∈ F.ch u, X1362.ewt w' par c ≤ 1 := by
      have h1 := (hdeg u).1
      have h2 : 0 ≤ F.up (X1362.ewt w' par) u := RForest.up_nonneg hewt0 u
      linarith
    have hlow : ∑ c ∈ F.ch u, (1 / (q : ℝ)) ≤ ∑ c ∈ F.ch u, X1362.ewt w' par c :=
      sum_le_sum fun c hc => hewt_ge c u (mem_filter.mp hc).2
    rw [sum_const, nsmul_eq_mul] at hlow
    have : ((F.ch u).card : ℝ) ≤ q := by
      have := hlow.trans hsum
      rw [mul_one_div, div_le_one hqr] at this; exact this
    have : (F.ch u).card ≤ q := by exact_mod_cast this
    exact Nat.add_le_add_right this 1

end ErasedChart

end X1362
