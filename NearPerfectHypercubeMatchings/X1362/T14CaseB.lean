import X1362.T14CaseB3

/-!
# One near-full and one near-empty slab (Theorem 14, step 6)

`X1362-proof.md` l. 2285–2373, with explicit constants. Slab zero is
nearly full and slab one nearly empty: the complement of the projection
of slab zero and the projection of slab one have at most
`m = 2d(2h'₊ + 28r)/D` tags (`slab_small`). With `k_a > 0` active holes
per parity, `r ≤ θ k_a`, `β, θ ≤ (D/d)²/10⁴`,
`D² ≥ 30000 d R7 + 3000 d` and `log₂(64 d k_a) ≤ d - D/2`, a positive
reduced deficit is impossible (**`caseB_false`**):

1. `hp_large`: `h' > 0` and `D k_a ≤ 3 d h'`, so `r ≤ 3·10⁻⁴ h'`;
2. the size bounds put `N = 1 + P + Q + T + U + G + X_H + Y_H` below
   `40 d h' / D`;
3. `Z_le` and `pop7_bound` give
   `(D/2)(h' - 2r) ≤ N(30 + 6·32√2 R7 + 2θd) + 12 dβ h' + 12 dβ r + 48 d r`,

which contradicts the size of `D`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

lemma one_le_of_cast_sub_pos {a b : ℕ} (h : 0 < (a : ℝ) - b) : 1 ≤ (a : ℝ) - b := by
  have : b < a := by exact_mod_cast (show (b : ℝ) < a by linarith)
  have : ((b + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast this
  push_cast at this; linarith

set_option maxHeartbeats 8000000 in
open Classical in
theorem caseB_false (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {θ β D : ℝ}
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hR : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka)
    (hlogK : logb 2 (64 * d * ka) ≤ d - D / 2)
    (hfull : (((slab X false ∪ slab Y false).image Prod.snd)ᶜ.card : ℝ) ≤
      2 * (d * (2 * max (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) 0 +
        28 * C.Om.card)) / D)
    (hempty : (((slab X true ∪ slab Y true).image Prod.snd).card : ℝ) ≤
      2 * (d * (2 * max (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) 0 +
        28 * C.Om.card)) / D)
    (hpos : 0 < β * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) -
      (1 - β) * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
      β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)) - 4 * eF C X Y / d) : False := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hkr : (0 : ℝ) < ka := by exact_mod_cast hka
  have hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ θ * d := by
    intro v hv
    refine le_trans ?_ (hθl v hv)
    exact_mod_cast card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact mem_union_left _ hi
  -- the raw facts
  have hk0 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card : ℝ) = ka := by exact_mod_cast hka0
  have hk1 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card : ℝ) = ka := by exact_mod_cast hka1
  have F_U := U_le hN
  have F_Q := Q_le hN
  have F_T := T_le hN
  have F_P := P_le hN
  have F_G := G_le_PQ hN
  have F_ah := holeA_le hN
  have F_xh := holeX_le hN
  have F_yh := holeY_le hN
  have F_cX := card_cov_split (C := C) X
  have F_cA := card_cov_split (C := C) A
  have F_cB := card_cov_split (C := C) B
  have F_cY := card_cov_split (C := C) Y
  have F_AX : ((A.filter fun v => C.Cov v).card : ℝ) ≤ (X.filter fun v => C.Cov v).card := by
    exact_mod_cast card_le_card fun a ha =>
      mem_filter.mpr ⟨hN.normA a (mem_filter.mp ha).1 (mem_filter.mp ha).2, (mem_filter.mp ha).2⟩
  have F_YB : ((Y.filter fun v => C.Cov v).card : ℝ) ≤ (B.filter fun v => C.Cov v).card := by
    exact_mod_cast card_le_card fun y hy =>
      mem_filter.mpr ⟨hN.normY y (mem_filter.mp hy).1 (mem_filter.mp hy).2, (mem_filter.mp hy).2⟩
  have F_xy := xy_le hN hd
  have F_s0 := slab0_compl hN
  have F_s1 := slab1_img hN
  have F_Z := Z_le hN
  have F_tt := transverse_targets_le hN
  have F_bud := budgets_le hN
  have F_L : (Lsrc C X A : ℝ) + Lorph C A B + Limg C A B ≤ 4 * d * C.Om.card := by
    have := lstar_le_global hN; exact_mod_cast this
  have F_Ls : (0 : ℝ) ≤ Lsrc C X A := Nat.cast_nonneg _
  have F_pd := pd_global hN hβ0 (by
    have : (D / d) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]; exact pow_le_pow_left₀ hD0.le hDd 2
    linarith) hd hpos
  have HL := fun hT hP => hp_large hN hd hβ0 hD0 hDd hθs hβs ka hka hka0 hka1 hr hT hP hpos
  have HI : 0 < ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card →
      1 ≤ ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card :=
    one_le_of_cast_sub_pos
  have F_pop := pop7_bound hN hρ (N := ((A.filter fun v => v.1 = true).card : ℝ) +
    (B.filter fun v => v.1 = true).card +
    ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card +
    ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card +
    (A.filter fun a => C.Good B a).card + (X.filter fun x => ¬ C.Cov x).card +
    (Y.filter fun y => ¬ C.Cov y).card + 1) (by positivity)
  -- nonnegativity of the atoms
  have N_P : (0 : ℝ) ≤ (A.filter fun v => v.1 = true).card := Nat.cast_nonneg _
  have N_Q : (0 : ℝ) ≤ (B.filter fun v => v.1 = true).card := Nat.cast_nonneg _
  have N_T : (0 : ℝ) ≤ ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card :=
    Nat.cast_nonneg _
  have N_U : (0 : ℝ) ≤ ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card :=
    Nat.cast_nonneg _
  have N_G : (0 : ℝ) ≤ (A.filter fun a => C.Good B a).card := Nat.cast_nonneg _
  have N_XH : (0 : ℝ) ≤ (X.filter fun x => ¬ C.Cov x).card := Nat.cast_nonneg _
  have N_YH : (0 : ℝ) ≤ (Y.filter fun y => ¬ C.Cov y).card := Nat.cast_nonneg _
  have N_Bh : (0 : ℝ) ≤ (B.filter fun b => ¬ C.Cov b).card := Nat.cast_nonneg _
  have N_P' : (0 : ℝ) ≤ (X.filter fun v => v.1 = true).card := Nat.cast_nonneg _
  have N_Q' : (0 : ℝ) ≤ (Y.filter fun v => v.1 = true).card := Nat.cast_nonneg _
  have N_U' : (0 : ℝ) ≤ ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ X).card :=
    Nat.cast_nonneg _
  have N_T' : (0 : ℝ) ≤ ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ Y).card :=
    Nat.cast_nonneg _
  have N_c0 : (0 : ℝ) ≤ (((slab X false ∪ slab Y false).image Prod.snd)ᶜ.card : ℝ) := Nat.cast_nonneg _
  have N_eF : (0 : ℝ) ≤ eF C X Y := Nat.cast_nonneg _
  have N_r : (0 : ℝ) ≤ C.Om.card := Nat.cast_nonneg _
  -- small parameters
  have hDd1 : D / d ≤ 1 := (div_le_one hdr).mpr hDd
  have hDd0 : 0 < D / d := div_pos hD0 hdr
  have hsq : (D / d) ^ 2 ≤ D / d := by
    rw [sq]; exact mul_le_of_le_one_left hDd0.le hDd1
  have hβ1 : β ≤ 1 / 10000 := by linarith
  have hθ1 : θ ≤ 1 / 10000 := by linarith
  have hR70 := R7_nonneg d
  have hdR : (0 : ℝ) ≤ d * R7 d := mul_nonneg hdr.le hR70
  have hD1 : 1 ≤ D := by
    by_contra h
    rw [not_le] at h
    have : D ^ 2 < 1 := by nlinarith
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hθd2 : θ * d ^ 2 ≤ D ^ 2 / 10000 := by
    calc θ * d ^ 2 ≤ (D / d) ^ 2 / 10000 * d ^ 2 := mul_le_mul_of_nonneg_right hθs (sq_nonneg _)
      _ = D ^ 2 / 10000 := by field_simp
  have hθd : θ * d ≤ D / 10000 := by
    calc θ * d ≤ D / d / 10000 * d := mul_le_mul_of_nonneg_right (by linarith) hdr.le
      _ = D / 10000 := by field_simp
  have hβd : β * d ≤ D / 10000 := by
    calc β * d ≤ D / d / 10000 * d := mul_le_mul_of_nonneg_right (by linarith) hdr.le
      _ = D / 10000 := by field_simp
  have hθd0 : 0 ≤ θ * d := mul_nonneg hθ0 hdr.le
  have hcR : 32 * √2 * R7 d ≤ 46 * R7 d := mul_le_mul_of_nonneg_right sqrt2_le hR70
  have hcR0 : 0 ≤ 32 * √2 * R7 d := by positivity
  -- abbreviations
  set Nn : ℝ := ((A.filter fun v => v.1 = true).card : ℝ) + (B.filter fun v => v.1 = true).card +
    ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card +
    ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card +
    (A.filter fun a => C.Good B a).card + (X.filter fun x => ¬ C.Cov x).card +
    (Y.filter fun y => ¬ C.Cov y).card + 1 with hNn
  set hp : ℝ := ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card with hhp
  set S : ℝ := (B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card +
    (Y.filter fun y => ¬ C.Cov y).card with hS
  set r : ℝ := (C.Om.card : ℝ) with hrr
  set eFr : ℝ := (eF C X Y : ℝ) with heFr
  set q : ℝ := eFr / d with hq
  set Ytn : ℝ := ((((S2 C A B).image tgt).filter fun y => C.mdir y ≠ none).card : ℝ) with hYt
  set Lg : ℝ := logb 2 Nn with hLg
  have heq : eFr = d * q := by simp only [q]; field_simp
  -- step 0: the slab sizes and the logarithm conditions
  have hM : max hp 0 ≤ ka := max_le (by linarith) hkr.le
  have hrk : r ≤ ka / 10000 := by
    have := mul_le_mul_of_nonneg_right hθ1 hkr.le; linarith
  set m : ℝ := 2 * (d * (2 * max hp 0 + 28 * r)) / D with hm
  have hmD : D * m = 2 * (d * (2 * max hp 0 + 28 * r)) := by simp only [m]; field_simp
  have hm0 : 0 ≤ m := le_trans N_c0 hfull
  have hmle : m ≤ 64 * d * ka := by
    have h1 : m ≤ D * m := le_mul_of_one_le_left hm0 hD1
    have h2 : (d : ℝ) * max hp 0 ≤ d * ka := mul_le_mul_of_nonneg_left hM hdr.le
    have h3 : (d : ℝ) * r ≤ d * (ka / 10000) := mul_le_mul_of_nonneg_left hrk hdr.le
    have h4 : (0 : ℝ) ≤ d * ka := mul_nonneg hdr.le hkr.le
    linarith
  have hc0 : 0 ≤ (d : ℝ) - D / 2 := by linarith
  have hlogT := logb_le_of_le' (by linarith) (by linarith) hlogK hc0 (x :=
    ((((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ Y).card : ℝ) +
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ X).card))
  have hlogP := logb_le_of_le' (by linarith) (by linarith) hlogK hc0 (x :=
    (((X.filter fun v => v.1 = true).card : ℝ) + (Y.filter fun v => v.1 = true).card))
  obtain ⟨hp0, hDka⟩ := HL hlogT hlogP
  have hp1 := HI hp0
  have hMhp : max hp 0 = hp := max_eq_left hp0.le
  rw [hMhp] at hmD F_pd
  -- step 1: the erasure is small
  have hDr : D * r ≤ 3 * (θ * d) * hp := by
    have h1 : D * r ≤ D * (θ * ka) := mul_le_mul_of_nonneg_left hr hD0.le
    have h2 : θ * (D * ka) ≤ θ * (3 * d * hp) := mul_le_mul_of_nonneg_left hDka hθ0
    linarith
  have hr3 : r ≤ 3 / 10000 * hp := by
    have h1 : θ * d * hp ≤ D / 10000 * hp := mul_le_mul_of_nonneg_right hθd hp0.le
    have : D * r ≤ D * (3 / 10000 * hp) := by linarith
    exact le_of_mul_le_mul_left this hD0
  have hβhp : β * hp ≤ 1 / 10000 * hp := mul_le_mul_of_nonneg_right hβ1 hp0.le
  have hβr : β * r ≤ 1 / 10000 * r := mul_le_mul_of_nonneg_right hβ1 N_r
  -- step 2: the population scale
  have hlinks : Nn ≤ 3 * m + 2008 / 1000 * hp + 8 * ka + 1 := by
    have := abs_nonneg S
    have := le_abs_self S
    linarith
  have hDN : D * Nn ≤ 40 * d * hp := by
    have h1 : D * Nn ≤ D * (3 * m + 2008 / 1000 * hp + 8 * ka + 1) := mul_le_mul_of_nonneg_left hlinks hD0.le
    have h2 : D * hp ≤ d * hp := mul_le_mul_of_nonneg_right hDd hp0.le
    have h3 : (d : ℝ) * r ≤ d * (3 / 10000 * hp) := mul_le_mul_of_nonneg_left hr3 hdr.le
    have h4 : (d : ℝ) * 1 ≤ d * hp := mul_le_mul_of_nonneg_left hp1 hdr.le
    linarith
  have hN1 : 1 ≤ Nn := by linarith
  have hNle : Nn ≤ 64 * d * ka := by
    have h1 : Nn ≤ D * Nn := le_mul_of_one_le_left (by linarith) hD1
    have h2 : (d : ℝ) * hp ≤ d * ka := by
      apply mul_le_mul_of_nonneg_left _ hdr.le; linarith
    have h4 : (0 : ℝ) ≤ d * ka := mul_nonneg hdr.le hkr.le
    linarith
  have hlogN : Lg ≤ d - D / 2 := logb_le_of_le' (by linarith) hNle hlogK hc0
  -- step 3: the weighted estimate
  have e1 := errZ7_le (d := d) (θ := θ) N_P (by linarith) (by linarith : 0 < Nn)
  have e2 := errZ7_le (d := d) (θ := θ) N_Q (by linarith) (by linarith : 0 < Nn)
  have e3 := errZ7_le (d := d) (θ := θ) N_T (by linarith) (by linarith : 0 < Nn)
  have e4 := errZ7_le (d := d) (θ := θ) N_U (by linarith) (by linarith : 0 < Nn)
  have e5 := errZ7_le (d := d) (θ := θ) N_G (by linarith) (by linarith : 0 < Nn)
  have e6 := errZ7_le (d := d) (θ := θ) N_XH (by linarith) (by linarith : 0 < Nn)
  have e7 := errZ7_le (d := d) (θ := θ) N_YH (by linarith) (by linarith : 0 < Nn)
  set Z : ℝ := ((A.filter fun v => v.1 = true).card : ℝ) + (B.filter fun v => v.1 = true).card -
        ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card -
        ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card -
        2 * (A.filter fun a => C.Good B a).card + (X.filter fun x => ¬ C.Cov x).card -
        (Y.filter fun y => ¬ C.Cov y).card with hZ
  have hlow : D / 2 * (hp - 2 * r) ≤ |(d - Lg) * Z| := by
    have h1 : D / 2 * (hp - 2 * r) ≤ (d - Lg) * (-Z) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : (d - Lg) * (-Z) ≤ |(d - Lg) * Z| := by rw [mul_neg]; exact neg_le_abs _
    linarith
  have hYt2 : Ytn * (1 + 32 * √2 * R7 d) ≤ (2 * Nn) * (1 + 32 * √2 * R7 d) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hsz : (((A.filter fun v => v.1 = true).card : ℝ) + (B.filter fun v => v.1 = true).card +
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card +
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card +
      2 * (A.filter fun a => C.Good B a).card + (X.filter fun x => ¬ C.Cov x).card +
      (Y.filter fun y => ¬ C.Cov y).card) * (1 + 32 * √2 * R7 d + θ * d) ≤ (2 * Nn) * (1 + 32 * √2 * R7 d + θ * d) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hdS : (d : ℝ) * S ≤ d * |S| := mul_le_mul_of_nonneg_left (le_abs_self S) hdr.le
  have hdS0 : (0 : ℝ) ≤ d * |S| := mul_nonneg hdr.le (abs_nonneg S)
  have hdpd : (d : ℝ) * (q + |S|) ≤ d * (3 * β * hp + 3 * β * r + 8 * r) :=
    mul_le_mul_of_nonneg_left F_pd hdr.le
  have main : D / 2 * (hp - 2 * r) ≤ Nn * (30 + 6 * (32 * √2 * R7 d) + 2 * (θ * d)) + 12 * (β * d) * hp +
      12 * (β * d) * r + 48 * d * r := by
    linarith
  -- step 4: multiply by `D` and compare
  have hD2 := mul_le_mul_of_nonneg_left main hD0.le
  have hW : 0 ≤ 30 + 6 * (32 * √2 * R7 d) + 2 * (θ * d) := by linarith
  have P2 : (D * Nn) * (30 + 6 * (32 * √2 * R7 d) + 2 * (θ * d)) ≤ (40 * d * hp) * (30 + 6 * (32 * √2 * R7 d) + 2 * (θ * d)) :=
    mul_le_mul_of_nonneg_right hDN hW
  have P3 : (d * hp) * (32 * √2 * R7 d) ≤ (d * hp) * (46 * R7 d) :=
    mul_le_mul_of_nonneg_left hcR (mul_nonneg hdr.le hp0.le)
  have P4 : (θ * d ^ 2) * hp ≤ (D ^ 2 / 10000) * hp := mul_le_mul_of_nonneg_right hθd2 hp0.le
  have P5 : (β * d) * (D * hp) ≤ (D / 10000) * (D * hp) :=
    mul_le_mul_of_nonneg_right hβd (mul_nonneg hD0.le hp0.le)
  have P6 : D ^ 2 * r ≤ D ^ 2 * (3 / 10000 * hp) := mul_le_mul_of_nonneg_left hr3 (sq_nonneg D)
  have P6' : (β * d) * (D * r) ≤ (D / 10000) * (D * r) :=
    mul_le_mul_of_nonneg_right hβd (mul_nonneg hD0.le N_r)
  have P7 : (d : ℝ) * (D * r) ≤ d * (3 * (θ * d) * hp) := mul_le_mul_of_nonneg_left hDr hdr.le
  have P8 : (30000 * d * R7 d + 3000 * d) * hp ≤ D ^ 2 * hp := mul_le_mul_of_nonneg_right hR hp0.le
  have P9 : 0 < (d : ℝ) * hp := mul_pos hdr hp0
  have P10 : 0 ≤ (d : ℝ) * R7 d * hp := mul_nonneg hdR hp0.le
  linarith [P2, P3, P4, P5, P6, P6', P7, P8, P9, P10, hD2]

end ErasedChart

end X1362
