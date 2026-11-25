import X1362.T13Pay

/-!
# Lemma 13: a bound on the total preparatory weight

`X1362-proof.md` l. 2421–2534. For every price vector the diffuse box
(weights `0 ≤ g ≤ 4/d` on active transverse arcs) together with the trimmed
optional vector pays every threshold, so by the layer-cake identity
`ξ·B ≤ ξ·div(g* + qT)` (`support_ineq`). The required demand `B` therefore
lies in the closed convex set `div(Gbox + OptBox_M)` (`mem_of_support`), and
restoring the floors and the fixed arms gives a witness with the same arms,
optional weights below the old ones, and optional mass
`≤ 8m + 2(k₀ + 2r)`, `m = 2d(3k₀ + 7r)/D` (**`lemma13`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

open Classical in
/-- The diffuse box capacity. -/
noncomputable def gcap (C : ErasedChart d) (x y : Lab d) : ℝ := if C.TArc x y then (4 : ℝ) / d else 0

open Classical in
/-- The optional box with a mass bound. -/
noncomputable def obox (W : C.PWit β pp) (M : ℝ) : Set (Lab d → Lab d → ℝ) :=
  fbox (optP W) ∩ {q | ∑ x, ∑ y, q x y ≤ M}

lemma isCompact_obox (W : C.PWit β pp) (M : ℝ) : IsCompact (obox W M) := by
  apply (isCompact_fbox _).inter_right
  exact isClosed_le (by fun_prop) continuous_const

/-- The set of achievable demands. -/
noncomputable def achK (W : C.PWit β pp) (M : ℝ) : Set (Lab d → ℝ) :=
  (fun gq : (Lab d → Lab d → ℝ) × (Lab d → Lab d → ℝ) => fun n => divg (fun u w => gq.1 u w + gq.2 u w) n) ''
    (fbox (gcap C) ×ˢ obox W M)

lemma isClosed_achK (W : C.PWit β pp) (M : ℝ) : IsClosed (achK W M) := by
  apply IsCompact.isClosed
  apply ((isCompact_fbox _).prod (isCompact_obox W M)).image
  apply continuous_pi; intro n
  unfold divg; fun_prop

lemma divg_add (f g : Lab d → Lab d → ℝ) (n : Lab d) :
    divg (fun u w => f u w + g u w) n = divg f n + divg g n := by
  unfold divg; simp only [sum_add_distrib]; ring

lemma divg_smul (a : ℝ) (f : Lab d → Lab d → ℝ) (n : Lab d) :
    divg (fun u w => a * f u w) n = a * divg f n := by
  unfold divg; rw [← mul_sum, ← mul_sum]; ring

lemma convex_achK (W : C.PWit β pp) (M : ℝ) : Convex ℝ (achK W M) := by
  rintro _ ⟨⟨g1, q1⟩, ⟨hg1, hq1⟩, rfl⟩ _ ⟨⟨g2, q2⟩, ⟨hg2, hq2⟩, rfl⟩ a b ha hb hab
  refine ⟨⟨fun u w => a * g1 u w + b * g2 u w, fun u w => a * q1 u w + b * q2 u w⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u w
    obtain ⟨h1, h2⟩ := hg1 u w; obtain ⟨h3, h4⟩ := hg2 u w
    constructor
    · positivity
    · calc a * g1 u w + b * g2 u w ≤ a * gcap C u w + b * gcap C u w := by gcongr
        _ = gcap C u w := by rw [← add_mul, hab, one_mul]
  · intro u w
    obtain ⟨h1, h2⟩ := hq1.1 u w; obtain ⟨h3, h4⟩ := hq2.1 u w
    constructor
    · positivity
    · calc a * q1 u w + b * q2 u w ≤ a * optP W u w + b * optP W u w := by gcongr
        _ = optP W u w := by rw [← add_mul, hab, one_mul]
  · show ∑ x, ∑ y, (a * q1 x y + b * q2 x y) ≤ M
    have h1 : ∑ x, ∑ y, q1 x y ≤ M := hq1.2
    have h2 : ∑ x, ∑ y, q2 x y ≤ M := hq2.2
    simp only [sum_add_distrib, ← mul_sum]
    have h3 := mul_le_mul_of_nonneg_left h1 ha
    have h4 := mul_le_mul_of_nonneg_left h2 hb
    have h5 : a * M + b * M = M := by rw [← add_mul, hab, one_mul]
    linarith
  · funext n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have e : (fun u w => (a * g1 u w + b * g2 u w) + (a * q1 u w + b * q2 u w)) =
        fun u w => a * (g1 u w + q1 u w) + b * (g2 u w + q2 u w) := by funext u w; ring
    show divg (fun u w => (a * g1 u w + b * g2 u w) + (a * q1 u w + b * q2 u w)) n = _
    rw [e, divg_add, divg_smul, divg_smul]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The support inequality**: every price direction is beaten by an achievable demand. -/
theorem support_ineq (W : C.PWit β pp) (hd : 0 < d) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) {D : ℝ} (hD0 : 0 < D)
    (hlogB : logb 2 (d * (3 * (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card + 7 * C.Om.card)) ≤
      d - D / 2) (ξ : Lab d → ℝ) :
    ∃ b ∈ achK W (8 * (2 * (d * (3 * (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card +
        7 * C.Om.card)) / D) + 2 * K1 (C := C)),
      ∑ i, ξ i * reqB W i ≤ ∑ i, ξ i * b i := by
  set Bd : ℝ := d * (3 * (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card + 7 * C.Om.card)
  set m : ℝ := 2 * Bd / D
  have hm0 : 0 ≤ m := by simp only [m, Bd]; positivity
  have hsmall : ∀ t, 0 < Lt W ξ t → ∀ s, (min (C.Tt ξ t s).card (C.Tt ξ t s)ᶜ.card : ℝ) ≤ m := by
    intro t ht s
    exact small_side _ (thr_small W (lcThr ξ t) hd hβ0 hβ1 ht s) hD0 hlogB
  set g : Lab d → Lab d → ℝ := fun u w => if C.TArc u w ∧ ξ w < ξ u then (4 : ℝ) / d else 0
  set q := qT W ξ m
  refine ⟨fun n => divg (fun u w => g u w + q u w) n, ⟨⟨g, q⟩, ⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
  · intro u w
    show 0 ≤ g u w ∧ g u w ≤ gcap C u w
    by_cases h1 : C.TArc u w
    · by_cases h2 : ξ w < ξ u
      · rw [show g u w = 4 / d from if_pos ⟨h1, h2⟩]
        simp only [gcap, if_pos h1]; exact ⟨by positivity, le_rfl⟩
      · rw [show g u w = 0 from if_neg (fun h => h2 h.2)]
        simp only [gcap, if_pos h1]; exact ⟨le_rfl, by positivity⟩
    · rw [show g u w = 0 from if_neg (fun h => h1 h.1)]
      simp only [gcap, if_neg h1]; exact ⟨le_rfl, le_rfl⟩
  · intro u w; exact ⟨qT_nonneg W ξ m u w, qT_le W ξ m u w⟩
  · show ∑ x, ∑ y, qT W ξ m x y ≤ _
    have h1 := qT_mass W ξ m hβ0
    have h2 := card_SE_le W ξ m hm0 hsmall
    have h3 := card_SO_le W ξ m hm0 hsmall
    linarith
  · -- the layer-cake bound
    have hb : ∑ n, reqB W n = 0 := sum_rdiv _
    have hpaid : ∀ t, lcDef (fun u w => gcap C u w + q u w) (reqB W) (lcThr ξ t) ≤ 0 := by
      intro t
      unfold lcDef
      have h1 := fwd_TArc (C := C) (lcThr ξ t)
      have e : ∑ u ∈ lcThr ξ t, ∑ w ∈ (lcThr ξ t)ᶜ, (gcap C u w + q u w) =
          4 / d * eF C (C.St ξ t) (C.Yt ξ t) + ∑ u ∈ lcThr ξ t, ∑ w ∈ (lcThr ξ t)ᶜ, q u w := by
        simp only [sum_add_distrib]; unfold gcap; rw [h1]; rfl
      rw [e]
      by_cases hL : 0 < Lt W ξ t
      · have := qT_pays W ξ m hd hβ0 (by linarith) hL
        unfold Lt at this; linarith
      · have h0 : 0 ≤ ∑ u ∈ lcThr ξ t, ∑ w ∈ (lcThr ξ t)ᶜ, q u w :=
          sum_nonneg fun u _ => sum_nonneg fun w _ => qT_nonneg W ξ m u w
        unfold Lt at hL; linarith
    have hm : ∀ n, -(∑ k, |ξ k|) ≤ ξ n := fun n => by
      have := single_le_sum (f := fun k => |ξ k|) (fun k _ => abs_nonneg _) (mem_univ n)
      have := neg_abs_le (ξ n); linarith
    have hlc := layer_cake (fun u w => gcap C u w + q u w) (reqB W) hb ξ hm le_rfl hpaid
      MeasurableSet.empty (by simp) (by simp : MeasureTheory.volume.real (∅ : Set ℝ) ≤ 0) (fun t _ _ => hpaid t)
    rw [dot_divg]
    have hpt : ∀ u w, (gcap C u w + q u w) * max (ξ u - ξ w) 0 = (g u w + q u w) * (ξ u - ξ w) := by
      intro u w
      have hq : q u w * max (ξ u - ξ w) 0 = q u w * (ξ u - ξ w) := by
        by_cases hz : q u w = 0
        · rw [hz]; ring
        · rw [max_eq_left (by linarith [qT_drop W ξ m hz])]
      have hg : gcap C u w * max (ξ u - ξ w) 0 = g u w * (ξ u - ξ w) := by
        simp only [g, gcap]
        by_cases h1 : C.TArc u w
        · by_cases h2 : ξ w < ξ u
          · rw [if_pos h1, if_pos ⟨h1, h2⟩, max_eq_left (by linarith)]
          · rw [if_pos h1, if_neg (fun h => h2 h.2), max_eq_right (by linarith [not_lt.mp h2])]; ring
        · rw [if_neg h1, if_neg (fun h => h1 h.1)]; ring
      rw [add_mul, add_mul, hq, hg]
    simp only [hpt] at hlc
    linarith

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Lemma 13** (mark mass). -/
theorem lemma13 (W : C.PWit β pp) (hd : 0 < d) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) {D : ℝ} (hD0 : 0 < D)
    (hlogB : logb 2 (d * (3 * (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card + 7 * C.Om.card)) ≤
      d - D / 2) :
    ∃ W' : C.PWit β pp, (∀ x y, armP W' x y = armP W x y) ∧ (∀ x y, optP W' x y ≤ optP W x y) ∧
      ∑ x, ∑ y, optP W' x y ≤ 8 * (2 * (d * (3 * (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card +
        7 * C.Om.card)) / D) + 2 * K1 (C := C) := by
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set M := 8 * (2 * (d * (3 * (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card +
        7 * C.Om.card)) / D) + 2 * K1 (C := C)
  have hmem := mem_of_support (convex_achK W M) (isClosed_achK W M) (reqB W)
    (support_ineq W hd hβ0 hβ1 hD0 hlogB)
  obtain ⟨⟨g, q⟩, ⟨hg, hq⟩, hgq⟩ := hmem
  have hB : ∀ n, divg (fun u w => g u w + q u w) n = reqB W n := fun n => congrFun hgq n
  have hg0 : ∀ u w, 0 ≤ g u w := fun u w => (hg u w).1
  have hq0 : ∀ u w, 0 ≤ q u w := fun u w => (hq.1 u w).1
  have hqo : ∀ u w, q u w ≤ optP W u w := fun u w => (hq.1 u w).2
  have hgT : ∀ u w, ¬ C.TArc u w → g u w = 0 := fun u w h =>
    le_antisymm ((hg u w).2.trans (by simp [gcap, h])) (hg0 u w)
  have hqP : ∀ u w, optP W u w = 0 → q u w = 0 := fun u w h => le_antisymm (h ▸ hqo u w) (hq0 u w)
  have harm0 : ∀ x y, 0 ≤ armP W x y := fun x y => by
    unfold armP; split_ifs <;> first | exact W.p_nonneg x y | exact le_rfl
  set f' : Lab d → Lab d → ℝ := fun x y => if C.TArc x y then β / d + g x y else 0
  set p' : Lab d → Lab d → ℝ := fun x y => armP W x y + q x y
  -- the sums of the new layers
  have hsf0 : ∀ x, C.Act x → lpar x = 0 → ∑ y, f' x y = β / d * (d - C.rho x) + ∑ y, g x y := by
    intro x hx h0
    have : ∀ y, f' x y = (if C.TArc x y then β / d else 0) + g x y := by
      intro y; simp only [f']
      by_cases h : C.TArc x y
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, hgT x y h]; ring
    rw [sum_congr rfl fun y _ => this y, sum_add_distrib, C.sum_TArc0 hx h0, C.card_act_tnbr]
  have hsf1 : ∀ y, C.Act y → lpar y = 1 → ∑ x, f' x y = β / d * (d - C.rho y) + ∑ x, g x y := by
    intro y hy h1
    have : ∀ x, f' x y = (if C.TArc x y then β / d else 0) + g x y := by
      intro x; simp only [f']
      by_cases h : C.TArc x y
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h, hgT x y h]; ring
    rw [sum_congr rfl fun x _ => this x, sum_add_distrib, C.sum_TArc1 hy h1, C.card_act_tnbr]
  -- the divergence equations at the two parities
  have hdiv0 : ∀ x, lpar x = 0 → ∑ y, g x y + ∑ y, q x y = ∑ y, gD W x y + ∑ y, optP W x y := by
    intro x h0
    have h := hB x
    unfold reqB divg at h
    have i1 : ∑ u, (g u x + q u x) = 0 := sum_eq_zero fun u _ => by
      rw [hgT u x (fun h => zmod_one_ne (by rw [← lpar_tgt_one h, h0])),
        hqP u x (optP_zero_of W (fun h => zmod_one_ne (by rw [← lpar_parc_one h, h0])))]; ring
    have i2 : ∑ u, (gD W u x + optP W u x) = 0 := sum_eq_zero fun u _ => by
      rw [gD_zero_of W (fun h => zmod_one_ne (by rw [← lpar_tgt_one h, h0])),
        optP_zero_of W (fun h => zmod_one_ne (by rw [← lpar_parc_one h, h0]))]; ring
    rw [i1, i2, sub_zero, sub_zero, sum_add_distrib, sum_add_distrib] at h
    exact h
  have hdiv1 : ∀ y, lpar y = 1 → ∑ x, g x y + ∑ x, q x y = ∑ x, gD W x y + ∑ x, optP W x y := by
    intro y h1
    have h := hB y
    unfold reqB divg at h
    have o1 : ∑ w, (g y w + q y w) = 0 := sum_eq_zero fun w _ => by
      rw [hgT y w (fun h => zmod_one_ne (by rw [← h1, h.2.2.1])),
        hqP y w (optP_zero_of W (fun h => zmod_one_ne (by rw [← h1, h.2.2.1])))]; ring
    have o2 : ∑ w, (gD W y w + optP W y w) = 0 := sum_eq_zero fun w _ => by
      rw [gD_zero_of W (fun h => zmod_one_ne (by rw [← h1, h.2.2.1])),
        optP_zero_of W (fun h => zmod_one_ne (by rw [← h1, h.2.2.1]))]; ring
    rw [o1, o2, zero_sub, zero_sub, sum_add_distrib, sum_add_distrib] at h
    linarith
  have hpsplit : ∀ x y, W.p x y = armP W x y + optP W x y := p_split W
  have F1 : ∀ x y, f' x y ≠ 0 → C.TArc x y := by
    intro x y h; by_contra h'; exact h (by simp only [f']; rw [if_neg h'])
  have F2 : ∀ x y, C.TArc x y → β / d ≤ f' x y := by
    intro x y h; simp only [f']; rw [if_pos h]; linarith [hg0 x y]
  have F3 : ∀ x y, C.TArc x y → f' x y ≤ (4 + β) / d := by
    intro x y h; simp only [f']; rw [if_pos h]
    have := (hg x y).2; simp only [gcap] at this; rw [if_pos h] at this
    have e : (4 + β) / d = β / d + 4 / d := by ring
    rw [e]; linarith
  have F4 : ∀ x y, 0 ≤ p' x y := fun x y => add_nonneg (harm0 x y) (hq0 x y)
  have F5 : ∀ x y, p' x y ≠ 0 → C.PArc x y := by
    intro x y h
    by_contra h'
    have h1 : W.p x y = 0 := p_zero_of W h'
    have ha : armP W x y = 0 := by unfold armP; split_ifs <;> first | exact h1 | rfl
    have ho : optP W x y = 0 := by unfold optP; split_ifs <;> first | exact h1 | rfl
    exact h (by simp only [p', ha, hqP x y ho]; ring)
  have F6 : ∀ x, C.Act x → lpar x = 0 → ∑ y, f' x y + ∑ y, p' x y = 1 + if C.Hole x then 1 else 0 := by
    intro x hx h0
    rw [hsf0 x hx h0]
    have hd' := W.deg0 x hx h0
    rw [sum_f0 W hx h0] at hd'
    simp only [p', sum_add_distrib]
    simp only [hpsplit, sum_add_distrib] at hd'
    have := hdiv0 x h0
    linarith
  have F7 : ∀ y, C.Act y → lpar y = 1 → ∑ x, f' x y + ∑ x, p' x y = 1 + if C.Hole y then 1 else 0 := by
    intro y hy h1
    rw [hsf1 y hy h1]
    have hd' := W.deg1 y hy h1
    rw [sum_f1 W hy h1] at hd'
    simp only [p', sum_add_distrib]
    simp only [hpsplit, sum_add_distrib] at hd'
    have := hdiv1 y h1
    linarith
  have F8 : ∀ x, C.Hole x → lpar x = 0 → ∑ y, p' x y = 1 := by
    intro x hh h0
    have hq' : ∑ y, q x y = 0 := sum_eq_zero fun y _ => hqP x y (by unfold optP; rw [if_neg (fun h => hh.2 h.1)])
    have ha : ∑ y, armP W x y = ∑ y, W.p x y := sum_congr rfl fun y _ => by unfold armP; rw [if_pos (Or.inl hh)]
    simp only [p', sum_add_distrib, hq', ha, add_zero]
    exact W.phole0 x hh h0
  have F9 : ∀ y, C.Hole y → lpar y = 1 → ∑ x, p' x y = 1 := by
    intro y hh h1
    have hq' : ∑ x, q x y = 0 := sum_eq_zero fun x _ => hqP x y (by unfold optP; rw [if_neg (fun h => hh.2 h.2)])
    have ha : ∑ x, armP W x y = ∑ x, W.p x y := sum_congr rfl fun x _ => by unfold armP; rw [if_pos (Or.inr hh)]
    simp only [p', sum_add_distrib, hq', ha, add_zero]
    exact W.phole1 y hh h1
  have F10 : ∀ x, C.Act x → C.Cov x → lpar x = 0 → ∑ y, p' x y ≤ 1 - β := by
    intro x hx hc h0
    have h1 : ∑ y, p' x y ≤ ∑ y, W.p x y := sum_le_sum fun y _ => by
      simp only [p']; rw [hpsplit x y]; linarith [hqo x y]
    linarith [W.pcov0 x hx hc h0]
  have F11 : ∀ y, C.Act y → C.Cov y → lpar y = 1 → ∑ x, p' x y ≤ 1 - β := by
    intro y hy hc h1
    have h2 : ∑ x, p' x y ≤ ∑ x, W.p x y := sum_le_sum fun x _ => by
      simp only [p']; rw [hpsplit x y]; linarith [hqo x y]
    linarith [W.pcov1 y hy hc h1]
  have F12 : ∀ x y, 0 < p' x y → C.Cov x → C.Cov y → pp y < pp x := by
    intro x y hpos hx hy
    have ha : armP W x y = 0 := by
      unfold armP; rw [if_neg]; rintro (h | h)
      · exact h.2 hx
      · exact h.2 hy
    have hqpos : 0 < q x y := by simp only [p', ha, zero_add] at hpos; exact hpos
    have hop : 0 < optP W x y := lt_of_lt_of_le hqpos (hqo x y)
    have hp : 0 < W.p x y := by unfold optP at hop; rw [if_pos ⟨hx, hy⟩] at hop; exact hop
    exact W.order x y hp hx hy
  let W' : C.PWit β pp := ⟨f', p', F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12⟩
  have hopt : ∀ x y, optP W' x y ≤ q x y := by
    intro x y
    show (if C.Cov x ∧ C.Cov y then armP W x y + q x y else 0) ≤ q x y
    split_ifs with h
    · have ha : armP W x y = 0 := by
        unfold armP; rw [if_neg]; rintro (h' | h')
        · exact h'.2 h.1
        · exact h'.2 h.2
      rw [ha, zero_add]
    · exact hq0 x y
  refine ⟨W', ?_, fun x y => (hopt x y).trans (hqo x y), ?_⟩
  · intro x y
    show (if C.Hole x ∨ C.Hole y then armP W x y + q x y else 0) = armP W x y
    by_cases h : C.Hole x ∨ C.Hole y
    · rw [if_pos h]
      have : q x y = 0 := hqP x y (by
        unfold optP; rw [if_neg]; rintro ⟨h1, h2⟩
        rcases h with h | h
        · exact h.2 h1
        · exact h.2 h2)
      rw [this, add_zero]
    · rw [if_neg h]; unfold armP; rw [if_neg h]
  · calc ∑ x, ∑ y, optP W' x y ≤ ∑ x, ∑ y, q x y := sum_le_sum fun x _ => sum_le_sum fun y _ => hopt x y
      _ ≤ M := hq.2

end ErasedChart

end X1362
