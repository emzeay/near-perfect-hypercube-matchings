import X1362.T14Swap2
import X1362.T14CaseA

/-!
# A positive reduced deficit is impossible (Theorem 14, steps 4–6)

`X1362-proof.md` l. 2196–2238. At an oriented normalized threshold above
the median (`|X| + |Y| ≤ 2^d`), each slab is nearly empty or nearly full
(`slab_small`). Two near-full slabs contradict the median, two near-empty
slabs are excluded by `caseA_false`, and the mixed cases by `caseB_false`
and `caseB_false'` (**`posDeficit_false`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

lemma card_img_slab (Z : Finset (Lab d)) (s : Bool) (hZ : ∀ v ∈ Z, v.1 = s) :
    (Z.image Prod.snd).card = Z.card :=
  card_image_of_injOn fun a ha b hb h => Prod.ext (by rw [hZ a ha, hZ b hb]) h

lemma card_slabY_le (X Y : Finset (Lab d)) (s : Bool) :
    ((slab Y s).card : ℝ) ≤ ((slab X s ∪ slab Y s).image Prod.snd).card := by
  have h1 := card_img_slab (slab Y s) s fun v hv => (mem_filter.mp hv).2
  have h2 : ((slab Y s).image Prod.snd).card ≤ ((slab X s ∪ slab Y s).image Prod.snd).card :=
    card_le_card (image_subset_image subset_union_right)
  rw [h1] at h2; exact_mod_cast h2

lemma img_le_slabs (X Y : Finset (Lab d)) (s : Bool) :
    (((slab X s ∪ slab Y s).image Prod.snd).card : ℝ) ≤ (slab X s).card + (slab Y s).card := by
  have := (card_image_le (s := slab X s ∪ slab Y s) (f := Prod.snd)).trans (card_union_le (slab X s) (slab Y s))
  exact_mod_cast this

lemma img_add_compl (S : Finset (Cube d)) : (S.card : ℝ) + Sᶜ.card = 2 ^ d := by
  have h := card_add_card_compl S
  rw [← Finset.card_univ, card_cube] at h
  exact_mod_cast h

lemma lt_two_pow_of_logb {x D : ℝ} (hx : 0 < x) (hD : 0 < D) (h : logb 2 x ≤ d - D / 2) :
    x < 2 ^ d := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hx] at h
  have : (2 : ℝ) ^ ((d : ℝ) - D / 2) < 2 ^ (d : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_natCast] at this
  linarith

set_option maxHeartbeats 4000000 in
open Classical in
/-- **A positive reduced deficit is impossible above the median.** -/
theorem posDeficit_false (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {θ β D : ℝ}
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hRA : 2000 * d * R0 d + 200 * d ≤ D ^ 2)
    (hRB : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka)
    (hlogK : logb 2 (64 * d * ka) ≤ d - D / 2)
    (hmed : X.card + Y.card ≤ 2 ^ d)
    (hpos : 0 < β * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) -
      (1 - β) * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
      β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)) - 4 * eF C X Y / d) : False := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hkr : (0 : ℝ) < ka := by exact_mod_cast hka
  have hDd1 : D / d ≤ 1 := (div_le_one hdr).mpr hDd
  have hDd0 : 0 < D / d := div_pos hD0 hdr
  have hsq : (D / d) ^ 2 ≤ D / d := by
    rw [sq]; exact mul_le_of_le_one_left hDd0.le hDd1
  have hβ1 : β ≤ 1 / 10000 := by linarith
  have hθ1 : θ ≤ 1 / 10000 := by linarith
  have hD1 : 1 ≤ D := by
    by_contra h
    rw [not_le] at h
    have : D ^ 2 < 1 := by nlinarith
    have := mul_nonneg hdr.le (R7_nonneg d)
    nlinarith
  -- raw facts
  have hk0 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card : ℝ) = ka := by exact_mod_cast hka0
  have hk1 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card : ℝ) = ka := by exact_mod_cast hka1
  have F_ah := holeA_le hN
  have F_bh := holes_le_ko (C := C) B fun v hv => ⟨(hN.hB v hv).1, (lpar_cases v).resolve_left (hN.hB v hv).2⟩
  have F_yh := holeY_le hN
  have F_xy := xy_le hN hd
  have F_cX := card_cov_split (C := C) X
  have F_cA := card_cov_split (C := C) A
  have F_cB := card_cov_split (C := C) B
  have F_cY := card_cov_split (C := C) Y
  have F_AX : ((A.filter fun v => C.Cov v).card : ℝ) ≤ (X.filter fun v => C.Cov v).card := by
    exact_mod_cast card_le_card fun a ha =>
      mem_filter.mpr ⟨hN.normA a (mem_filter.mp ha).1 (mem_filter.mp ha).2, (mem_filter.mp ha).2⟩
  have F_Yc : ((Y.filter fun v => C.Cov v).card : ℝ) ≤ Y.card := by exact_mod_cast card_filter_le _ _
  have F_pd := pd_global hN hβ0 (by linarith) hd hpos
  have F_sX := card_slab_add X
  have F_sY := card_slab_add Y
  have F_y0 := card_slabY_le X Y false
  have F_y1 := card_slabY_le X Y true
  have F_i0 := img_le_slabs X Y false
  have F_i1 := img_le_slabs X Y true
  have F_c0 := img_add_compl ((slab X false ∪ slab Y false).image Prod.snd)
  have F_c1 := img_add_compl ((slab X true ∪ slab Y true).image Prod.snd)
  have F_BY : (((B ∪ Y.filter fun y => ¬ C.Cov y)).card : ℝ) ≤ B.card + (Y.filter fun y => ¬ C.Cov y).card := by
    exact_mod_cast card_union_le _ _
  have F_med : (X.card : ℝ) + Y.card ≤ 2 ^ d := by exact_mod_cast hmed
  have F_K : (64 * d * ka : ℝ) < 2 ^ d := lt_two_pow_of_logb (by positivity) hD0 hlogK
  have N_Bh : (0 : ℝ) ≤ (B.filter fun b => ¬ C.Cov b).card := Nat.cast_nonneg _
  have N_YH : (0 : ℝ) ≤ (Y.filter fun y => ¬ C.Cov y).card := Nat.cast_nonneg _
  have N_r : (0 : ℝ) ≤ C.Om.card := Nat.cast_nonneg _
  have HS := fun hB s => slab_small hN hβ0 (by linarith) hd hD0 hpos hB s
  have HA := fun hl => caseA_false hN hd hθ0 hβ0 hD0 hDd hθl hθs hβs hRA hl hpos
  have HB := fun h0 h1 => caseB_false hN hd hθ0 hβ0 hD0 hDd hθl hθs hβs hRB ka hka hka0 hka1 hr hlogK h0 h1 hpos
  have HB' := fun h0 h1 => caseB_false' hN hd hθ0 hβ0 hD0 hDd hθl hθs hβs hRB ka hka hka0 hka1 hr hlogK h0 h1 hpos
  -- abbreviations
  set hp : ℝ := ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card with hhp
  set r : ℝ := (C.Om.card : ℝ) with hrr
  set M : ℝ := max hp 0 with hMd
  have hM : M ≤ ka := max_le (by linarith) hkr.le
  have hM0 : 0 ≤ M := le_max_right hp 0
  have hpM : hp ≤ M := le_max_left hp 0
  have hrk : r ≤ ka / 10000 := by
    have := mul_le_mul_of_nonneg_right hθ1 hkr.le; linarith
  set m : ℝ := 2 * (d * (2 * M + 28 * r)) / D with hm
  have hmD : D * m = 2 * (d * (2 * M + 28 * r)) := by simp only [m]; field_simp
  have h2 : (d : ℝ) * M ≤ d * ka := mul_le_mul_of_nonneg_left hM hdr.le
  have h3 : (d : ℝ) * r ≤ d * (ka / 10000) := mul_le_mul_of_nonneg_left hrk hdr.le
  have h4 : (0 : ℝ) ≤ d * ka := mul_nonneg hdr.le hkr.le
  have h5 : (ka : ℝ) ≤ d * ka := le_mul_of_one_le_left hkr.le hd1
  have hm0 : 0 ≤ m := by
    simp only [m]; apply div_nonneg _ hD0.le
    have := mul_nonneg hdr.le (show 0 ≤ 2 * M + 28 * r by linarith); linarith
  have hmle : m ≤ 6 * d * ka := by
    have h1 : m ≤ D * m := le_mul_of_one_le_left hm0 hD1
    linarith
  have hc0 : 0 ≤ (d : ℝ) - D / 2 := by linarith
  have hlogB : logb 2 (d * (2 * M + 28 * r)) ≤ d - D / 2 :=
    logb_le_of_le' (mul_nonneg hdr.le (by linarith)) (by linarith) hlogK hc0
  have hs0 := HS hlogB false
  have hs1 := HS hlogB true
  rw [min_le_iff] at hs0 hs1
  have hβM : β * M ≤ 1 / 10000 * M := mul_le_mul_of_nonneg_right hβ1 hM0
  have hβr : β * r ≤ 1 / 10000 * r := mul_le_mul_of_nonneg_right hβ1 N_r
  rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1
  · -- two near-empty slabs
    apply HA
    refine logb_le_of_le' (by positivity) ?_ hlogK hc0
    have := abs_nonneg ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card +
      (Y.filter fun y => ¬ C.Cov y).card)
    have := le_abs_self ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card +
      (Y.filter fun y => ¬ C.Cov y).card)
    have hq : (0 : ℝ) ≤ eF C X Y / d := div_nonneg (Nat.cast_nonneg _) hdr.le
    linarith
  · exact HB' h1 h0
  · exact HB h0 h1
  · -- two near-full slabs contradict the median
    linarith

end ErasedChart

end X1362
