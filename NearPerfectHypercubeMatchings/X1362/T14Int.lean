import X1362.T14Rev1
import X1362.LayerCake

/-!
# The threshold integral for the split-port network (Theorem 14, step 7)

`X1362-proof.md` l. 2381–2391. For prices `ξ` with a median level `t₀`
(at most `2^d` diffuse prices above any `t > t₀`, and at most `2^d` below any
`t < t₀`), every threshold cut outside the finite set of price values,
`t₀`, and the short trim intervals is paid (`thr_paid`, `thr_paid_below`).
Those exceptional thresholds have total length at most `|L|² κ`, and every
deficit is at most `2|L|`, so by the layer-cake bound
`Σ c(u,w)(ξ_u - ξ_w)₊ - ξ·b ≥ -2|L|·|L|²κ` (**`price_bound`**).
-/

namespace X1362

open Finset Real MeasureTheory

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
/-- The exceptional thresholds. -/
noncomputable def badT (ξ : Lab d × Bool → ℝ) (t₀ κ : ℝ) : Set ℝ :=
  (Set.range ξ ∪ {t₀}) ∪ ⋃ p ∈ (univ.filter fun p : Lab d × Lab d => C.Cov p.1 ∧ C.Cov p.2 ∧
    0 < C.pot ξ t₀ p.1 - C.pot ξ t₀ p.2 ∧ C.pot ξ t₀ p.1 - C.pot ξ t₀ p.2 < κ),
      Set.Icc (C.pot ξ t₀ p.2) (C.pot ξ t₀ p.1)

lemma measurableSet_badT (ξ : Lab d × Bool → ℝ) (t₀ κ : ℝ) : MeasurableSet (C.badT ξ t₀ κ) := by
  unfold badT
  refine MeasurableSet.union (MeasurableSet.union (Set.finite_range ξ).measurableSet
    (measurableSet_singleton _)) ?_
  exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Icc

open Classical in
lemma volume_badT_le (ξ : Lab d × Bool → ℝ) (t₀ : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    volume (C.badT ξ t₀ κ) ≤ ENNReal.ofReal ((Fintype.card (Lab d) : ℝ) ^ 2 * κ) := by
  unfold badT
  have h0 : volume (Set.range ξ ∪ {t₀}) = 0 :=
    ((Set.finite_range ξ).union (Set.finite_singleton t₀)).measure_zero _
  refine (measure_union_le _ _).trans ?_
  rw [h0, zero_add]
  refine (measure_biUnion_finset_le _ _).trans ?_
  have : ∀ p ∈ (univ.filter fun p : Lab d × Lab d => C.Cov p.1 ∧ C.Cov p.2 ∧
      0 < C.pot ξ t₀ p.1 - C.pot ξ t₀ p.2 ∧ C.pot ξ t₀ p.1 - C.pot ξ t₀ p.2 < κ),
      volume (Set.Icc (C.pot ξ t₀ p.2) (C.pot ξ t₀ p.1)) ≤ ENNReal.ofReal κ := by
    intro p hp
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (mem_filter.mp hp).2.2.2.2.le
  refine (sum_le_sum this).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc : ((univ.filter fun p : Lab d × Lab d => C.Cov p.1 ∧ C.Cov p.2 ∧
      0 < C.pot ξ t₀ p.1 - C.pot ξ t₀ p.2 ∧ C.pot ξ t₀ p.1 - C.pot ξ t₀ p.2 < κ).card : ENNReal) ≤
      ENNReal.ofReal ((Fintype.card (Lab d) : ℝ) ^ 2) := by
    have h1 := card_filter_le (univ : Finset (Lab d × Lab d)) fun p : Lab d × Lab d => C.Cov p.1 ∧ C.Cov p.2 ∧
      0 < C.pot ξ t₀ p.1 - C.pot ξ t₀ p.2 ∧ C.pot ξ t₀ p.1 - C.pot ξ t₀ p.2 < κ
    rw [card_univ, Fintype.card_prod] at h1
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← Nat.cast_pow, sq]
    exact_mod_cast h1
  calc _ ≤ ENNReal.ofReal ((Fintype.card (Lab d) : ℝ) ^ 2) * ENNReal.ofReal κ := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The price bound.** -/
theorem price_bound (ξ : Lab d × Bool → ℝ) {t₀ Cp κ θ β D : ℝ} (hκ : 0 < κ)
    (hCp : 2 * (Fintype.card (Lab d) : ℝ) ≤ Cp)
    (hmedA : ∀ t, t₀ < t → (univ.filter fun v : Lab d => t < ξ (v, false)).card ≤ 2 ^ d)
    (hmedB : ∀ t, t < t₀ → (univ.filter fun v : Lab d => ξ (v, false) < t).card ≤ 2 ^ d)
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hRA : 2000 * d * R0 d + 200 * d ≤ D ^ 2) (hRB : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka) (hlogK : logb 2 (64 * d * ka) ≤ d - D / 2) :
    -(2 * (Fintype.card (Lab d) : ℝ) * ((Fintype.card (Lab d) : ℝ) ^ 2 * κ)) ≤
      ∑ u, ∑ w, C.ncap β (C.pcap ξ t₀ Cp κ) u w * max (ξ u - ξ w) 0 - ∑ n, ξ n * C.ndem β n := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hDd1 : D / d ≤ 1 := (div_le_one hdr).mpr hDd
  have hsq : (D / d) ^ 2 ≤ 1 := pow_le_one₀ (div_pos hD0 hdr).le hDd1
  have hβ1 : β ≤ 1 := by linarith
  have hCp0 : 0 ≤ Cp := le_trans (by positivity) hCp
  have hpc : ∀ x y, 0 ≤ C.pcap ξ t₀ Cp κ x y := C.pcap_nonneg ξ hCp0 hκ
  have h0 := C.sum_ndem_zero β (hka0.trans hka1.symm)
  have hm : ∀ n, -(∑ k, |ξ k|) ≤ ξ n := fun n => by
    have := single_le_sum (f := fun k => |ξ k|) (fun k _ => abs_nonneg _) (mem_univ n)
    have := neg_abs_le (ξ n)
    linarith
  refine layer_cake (C.ncap β (C.pcap ξ t₀ Cp κ)) (C.ndem β) h0 ξ hm (by positivity) ?_
    (C.measurableSet_badT ξ t₀ κ) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (C.volume_badT_le ξ t₀ hκ))
    (ENNReal.toReal_le_of_le_ofReal (by positivity) (C.volume_badT_le ξ t₀ hκ)) ?_
  · intro t
    show C.cdef β (C.pcap ξ t₀ Cp κ) (thrQ ξ t) ≤ _
    unfold cdef
    have h1 := C.dem_le hβ0.le hβ1 hd (thrQ ξ t)
    have h2 : 0 ≤ ∑ u ∈ thrQ ξ t, ∑ w ∈ (thrQ ξ t)ᶜ, C.ncap β (C.pcap ξ t₀ Cp κ) u w :=
      sum_nonneg fun u _ => sum_nonneg fun w _ => C.ncap_nonneg hβ1 hpc u w
    linarith
  · intro t _ htB
    show C.cdef β (C.pcap ξ t₀ Cp κ) (thrQ ξ t) ≤ 0
    have hgen : ∀ n, ξ n ≠ t := fun n h => htB (Or.inl (Or.inl ⟨n, h⟩))
    have ht0 : t ≠ t₀ := fun h => htB (Or.inl (Or.inr h))
    have htrim : ∀ x y, C.Cov x → C.Cov y → 0 < C.pot ξ t₀ x - C.pot ξ t₀ y →
        C.pot ξ t₀ x - C.pot ξ t₀ y < κ → ¬ (C.pot ξ t₀ y ≤ t ∧ t ≤ C.pot ξ t₀ x) := by
      intro x y hx hy h1 h2 h3
      apply htB
      refine Or.inr (Set.mem_biUnion (x := (x, y)) ?_ h3)
      simp only [coe_filter, mem_univ, true_and]
      exact ⟨hx, hy, h1, h2⟩
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · exact C.thr_paid_below ξ hlt hκ hgen hCp htrim (hmedB t hlt) hd hθ0 hβ0 hD0 hDd hθl hθs hβs hRA hRB
        ka hka hka0 hka1 hr hlogK
    · exact C.thr_paid ξ hgt hκ hCp htrim (hmedA t hgt) hd hθ0 hβ0 hD0 hDd hθl hθs hβs hRA hRB
        ka hka hka0 hka1 hr hlogK

end ErasedChart

end X1362
