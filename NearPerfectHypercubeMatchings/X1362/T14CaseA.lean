import X1362.T14CaseA0
import X1362.Deficit

/-!
# Two near-empty slabs (Theorem 14, step 5)

`X1362-proof.md` l. 2240–2283, with explicit constants. Let
`N = |B ∪ Y_H|` and assume `log₂(3N) ≤ d - D/2`, `β, θ ≤ (D/d)²/10⁴` and
`D² ≥ 2000 d R0 + 200 d` (`R0 = d^{3/4}(log(5+2d))^{1/4}`). A positive
reduced deficit is impossible (**`caseA_false`**):

1. the reduced-deficit estimate gives `q + |S_*| ≤ 12(β + θ) N`;
2. the reflected count gives `|B| ≥ (1 - 3ε) N`;
3. the net identity and the population estimates give
   `D(|B| - |G|) ≤ (23 + 327 R0 + 12 ε d) N`;
4. good stars grow: `(D/(2d) - 4θ)|G| ≤ |B| - |G|`, with `|G| ≥ N/2`;

which contradicts the size of `D`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

set_option maxHeartbeats 4000000 in
open Classical in
theorem caseA_false (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {θ β D : ℝ}
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hR : 2000 * d * R0 d + 200 * d ≤ D ^ 2)
    (hlog : logb 2 (3 * ((B ∪ Y.filter fun y => ¬ C.Cov y).card : ℝ)) ≤ d - D / 2)
    (hpos : 0 < β * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) -
      (1 - β) * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
      β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)) - 4 * eF C X Y / d) : False := by
  -- notation
  set G := A.filter fun a => C.Good B a
  set Ab := A.filter fun a => C.Cov a ∧ ¬ C.Good B a
  set XH := X.filter fun x => ¬ C.Cov x
  set YH := Y.filter fun y => ¬ C.Cov y
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ θ * d := by
    intro v hv
    refine le_trans ?_ (hθl v hv)
    exact_mod_cast card_le_card fun i hi => by
      simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact mem_union_left _ hi
  have hρ0 : ∀ v, (0 : ℝ) ≤ C.rho v := fun v => Nat.cast_nonneg _
  -- smallness of the parameters
  have hc1 : (D / d) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]; exact pow_le_pow_left₀ hD0.le hDd 2
  have hθ1 : θ ≤ 1 / 10000 := by linarith
  have hβ1 : β ≤ 1 / 10000 := by linarith
  -- the basic population facts
  set b : ℝ := (B.card : ℝ)
  set g : ℝ := (G.card : ℝ)
  set ab : ℝ := (Ab.card : ℝ)
  set xh : ℝ := (XH.card : ℝ)
  set yh : ℝ := (YH.card : ℝ)
  set x : ℝ := (X.card : ℝ)
  set y : ℝ := (Y.card : ℝ)
  set a : ℝ := (A.card : ℝ)
  set N : ℝ := ((B ∪ YH).card : ℝ)
  set q : ℝ := eF C X Y / d
  set L : ℝ := ((Lsrc C X A + Lorph C A B + Limg C A B : ℕ) : ℝ)
  set ℓ : ℝ := L / d
  set S : ℝ := b - a - xh + yh
  have hq0 : 0 ≤ q := by positivity
  have hL0 : 0 ≤ L := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have f_a : a = ab + g := card_A_split
  have f_g : (1 - θ) * g ≤ b := good_weak hN hd hρ
  have f_x : (1 - θ) * x ≤ y + q := by
    have := x_weak hN hρ
    have e : (eF C X Y : ℝ) = d * q := by simp only [q]; field_simp
    rw [e] at this
    have : d * ((1 - θ) * x) ≤ d * (y + q) := by linarith
    exact le_of_mul_le_mul_left this hdr
  have f_y : y ≤ N := by
    simp only [y, N]; exact_mod_cast card_le_card fun v hv => by
      by_cases hc : C.Cov v
      · exact mem_union_left _ (hN.normY v hv hc)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv, hc⟩)
  have f_b : b ≤ N := by simp only [b, N]; exact_mod_cast card_le_card subset_union_left
  have f_yh : yh ≤ N := by simp only [yh, N]; exact_mod_cast card_le_card subset_union_right
  have f_xh : xh ≤ x := by simp only [xh, x]; exact_mod_cast card_filter_le _ _
  have f_ab : ab ≤ x := by
    simp only [ab, x]; exact_mod_cast card_le_card fun v (hv : v ∈ Ab) => hN.normA v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1
  have f_g0 : 0 ≤ g := by positivity
  have f_x0 : 0 ≤ x := by positivity
  have f_b0 : 0 ≤ b := by positivity
  have f_ab0 : 0 ≤ ab := by positivity
  have f_xh0 : 0 ≤ xh := by positivity
  have f_yh0 : 0 ≤ yh := by positivity
  -- the erasure charges
  have f_L : L ≤ θ * d * (a + xh + b) := by
    have := lstar_le_local hN hθ0 hθl; simp only [L, a, xh, b]; exact this
  have f_ℓ : ℓ ≤ θ * (a + xh + b) := by
    simp only [ℓ]; rw [div_le_iff₀ hdr]; nlinarith
  have f_bO := bOmega_le hN hβ0.le hd hρ hρ0
  -- the reflected count
  have hrc := reflect_count hN
  have hrc' : ((d * A.card + d * XH.card + (Wst C X A).card + d * (YH \ B).card : ℕ) : ℝ) ≤
      ((d * B.card + d * YH.card + Lsrc C X A + eF C X Y + Lorph C A B + Limg C A B : ℕ) : ℝ) := by
    exact_mod_cast hrc
  push_cast at hrc'
  set yhB : ℝ := ((YH \ B).card : ℝ)
  have f_W : (0 : ℝ) ≤ (Wst C X A).card := by positivity
  have f_refl : d * yhB ≤ d * S + d * q + d * ℓ := by
    have e1 : (d : ℝ) * q = eF C X Y := by simp only [q]; field_simp
    have e2 : (d : ℝ) * ℓ = L := by simp only [ℓ]; field_simp
    have e3 : L = (Lsrc C X A : ℝ) + Lorph C A B + Limg C A B := by simp only [L]; push_cast; ring
    have e4 : (d : ℝ) * S = d * B.card - d * A.card - d * XH.card + d * YH.card := by simp only [S, a, b, xh, yh]; ring
    rw [e1, e2, e3, e4]
    linarith
  have f_S : -q - ℓ ≤ S := by
    have : d * (-q - ℓ) ≤ d * S := by nlinarith [f_refl, show (0 : ℝ) ≤ yhB by positivity]
    exact le_of_mul_le_mul_left this hdr
  have f_yhB : yhB ≤ S + q + ℓ := by
    have : d * yhB ≤ d * (S + q + ℓ) := by linarith
    exact le_of_mul_le_mul_left this hdr
  have f_N : N = b + yhB := card_BYH
  -- the reduced deficit
  set hp : ℝ := ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card
  have f_hp : max hp 0 ≤ g := by
    apply max_le
    · have := holeA_le_G (C := C) (A := A) (B := B)
      have : (0 : ℝ) ≤ (B.filter fun b => ¬ C.Cov b).card := by positivity
      simp only [hp, g, G]; linarith
    · exact f_g0
  set bO := β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ))
  have hpos' : 0 < β * hp - (1 - β) * S + bO - 4 * q := by
    have e : 4 * (eF C X Y : ℝ) / d = 4 * q := by simp only [q]; ring
    simp only [hp, S, bO, b, a, xh, yh]; rw [← e]; exact hpos
  have f_pd := pos_deficit hβ0 (by linarith) hq0 hℓ0 f_S hpos'
  -- step 1: sizes against `N`
  have s_x : x ≤ 1.01 * (N + q) := by nlinarith
  have s_g : g ≤ 1.01 * N := by nlinarith
  have s_ℓ : ℓ ≤ θ * (5 * N + 3 * q) := by
    have : a + xh + b ≤ 5 * N + 3 * q := by nlinarith
    nlinarith
  have s_bO : |bO| ≤ β * (3 * N + 2 * q) / 10000 := by
    have : x + y ≤ 3 * N + 2 * q := by nlinarith
    have h1 : β * θ * (x + y) ≤ β * (1 / 10000) * (x + y) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hθ1 hβ0.le
    have h2 : β * (1 / 10000) * (x + y) ≤ β * (1 / 10000) * (3 * N + 2 * q) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have s_βg : β * max hp 0 ≤ β * (1.01 * N) := mul_le_mul_of_nonneg_left (f_hp.trans s_g) hβ0.le
  have s_qS : q + |S| ≤ 3.04 * β * N + 10 * θ * N + (0.0006 * β + 6 * θ) * q := by nlinarith
  have hN0 : 0 ≤ N := by positivity
  have s_q : q ≤ 11 * (β + θ) * N := by nlinarith [abs_nonneg S]
  have s_S : |S| ≤ 12 * (β + θ) * N := by nlinarith [abs_nonneg S]
  set ε : ℝ := 12 * (β + θ)
  have hε : ε ≤ 0.0024 := by simp only [ε]; linarith
  have hε0 : 0 ≤ ε := by positivity
  have s_ℓ' : ℓ ≤ ε * N := by nlinarith
  -- the case `N = 0`
  have eεN : ε * N = 12 * (β * N) + 12 * (θ * N) := by simp only [ε]; ring
  rcases hN0.eq_or_lt with hN00 | hNpos
  · rw [← hN00] at s_q s_S s_bO s_g
    simp only [mul_zero, zero_add, add_zero, zero_mul] at s_q s_S s_bO s_g
    have hq' : q = 0 := le_antisymm s_q hq0
    rw [hq'] at s_bO
    simp only [mul_zero, zero_div] at s_bO
    have hS' : S = 0 := abs_eq_zero.mp (le_antisymm s_S (abs_nonneg S))
    have h1 : max hp 0 ≤ 0 := f_hp.trans s_g
    have h2 : β * hp ≤ 0 := by
      have := mul_le_mul_of_nonneg_left (le_max_left hp 0) hβ0.le
      have := mul_le_mul_of_nonneg_left h1 hβ0.le
      linarith
    have h3 := le_abs_self bO
    rw [hS', hq'] at hpos'
    linarith
  -- step 2: `|B| ≥ (1 - 3ε) N`
  have s_b : (1 - 3 * ε) * N ≤ b := by
    have := le_abs_self S
    have e : (1 - 3 * ε) * N = N - 36 * (β * N) - 36 * (θ * N) := by simp only [ε]; ring
    rw [e]; linarith
  -- step 3: the net identity
  have hR0 : 0 ≤ R0 d := by unfold R0; positivity
  have hs2 : 32 * √2 ≤ 46 := by
    have : √2 ≤ 1.4143 := by rw [sqrt_le_left (by norm_num)]; norm_num
    linarith
  have hpop := pop_net_bound hN hρ hNpos
  have hbud := budgets_le hN
  have hYp := Yp_le_B hN
  set U := (((B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))).card : ℝ) -
        ((S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card) +
      ((((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
        (fun p => C.Act (tgt p) ∧ tgt p ∉ A)).card : ℝ)
  have e_eF : (eF C X Y : ℝ) = d * q := by simp only [q]; field_simp
  have e_L : (d : ℝ) * ℓ = (Lsrc C X A : ℝ) + Lorph C A B + Limg C A B := by
    simp only [ℓ, L]; push_cast; field_simp
  have hLo : (Lorph C A B : ℝ) + Limg C A B ≤ d * ℓ := by
    rw [e_L]; have : (0 : ℝ) ≤ Lsrc C X A := by positivity
    linarith
  have hU : U ≤ d * (|S| + q + ℓ) := by
    have h1 : d * ((B.card : ℝ) - A.card - XH.card + YH.card) = d * S := by simp only [S, a, b, xh, yh]
    have h2 := le_abs_self S
    have h3 : d * S ≤ d * |S| := mul_le_mul_of_nonneg_left h2 hdr.le
    simp only [U]; rw [h1, e_eF] at hbud; nlinarith
  -- the error allowances
  have herr : ∀ z : ℝ, 0 ≤ z → z ≤ 2 * N →
      errZ d θ N z ≤ z * (1 + 46 * R0 d + θ * d) + 3 * N := by
    intro z hz0 hz
    unfold errZ
    have h1 := abs_mul_logb_le hz0 hNpos hz
    have h2 : z * (32 * √2 * R0 d) ≤ z * (46 * R0 d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs2 hR0) hz0
    have e1 : z * (1 + 32 * √2 * R0 d + θ * d) = z + z * (32 * √2 * R0 d) + z * (θ * d) := by ring
    have e2 : z * (1 + 46 * R0 d + θ * d) = z + z * (46 * R0 d) + z * (θ * d) := by ring
    rw [e1, e2]; linarith
  have hβN := mul_nonneg hβ0.le hN0
  have hθN := mul_nonneg hθ0 hN0
  have hqε : q ≤ ε * N := by linarith
  have hSε : |S| ≤ ε * N := by linarith
  have hεN : ε * N ≤ 0.0024 * N := mul_le_mul_of_nonneg_right hε hN0
  have s_x' : x ≤ 1.02 * N := by linarith
  have e1 := herr b f_b0 (by linarith)
  have e2 := herr ab f_ab0 (by linarith)
  have e3 := herr xh f_xh0 (by linarith)
  have e4 := herr g f_g0 (by linarith)
  have e5 := herr yh f_yh0 (by linarith)
  -- the total error `T`
  have hθdε : θ * d ≤ ε * d / 12 := by
    have : θ ≤ ε / 12 := by
      have e : ε = 12 * (β + θ) := rfl
      rw [e]; linarith
    calc θ * d ≤ ε / 12 * d := mul_le_mul_of_nonneg_right this hdr.le
      _ = ε * d / 12 := by ring
  set K := 1 + 46 * R0 d + θ * d
  have hK0 : 0 ≤ K := by positivity
  have hRHS : 2 * (((S2 C A B).image tgt).card : ℝ) * (1 + 32 * √2 * R0 d) +
      2 * (U + eF C X Y + Lorph C A B + Limg C A B) +
      errZ d θ N b + errZ d θ N ab + errZ d θ N xh + errZ d θ N g + errZ d θ N yh ≤
      (23 + 325 * R0 d + 11 * (ε * d)) * N := by
    have p1 : 2 * (((S2 C A B).image tgt).card : ℝ) * (1 + 32 * √2 * R0 d) ≤ 2 * N * (1 + 46 * R0 d) := by
      have hc : (((S2 C A B).image tgt).card : ℝ) ≤ N := hYp.trans f_b
      have hk : (1 + 32 * √2 * R0 d) ≤ 1 + 46 * R0 d := by
        have := mul_le_mul_of_nonneg_right hs2 hR0; linarith
      have := mul_le_mul hc hk (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num)
        (sqrt_nonneg _)) hR0)) hN0
      linarith
    have p2 : 2 * (U + eF C X Y + Lorph C A B + Limg C A B) ≤ 10 * (ε * d) * N := by
      rw [e_eF]
      have h1 : |S| + q + ℓ ≤ 3 * (ε * N) := by linarith
      have h2 : d * (|S| + q + ℓ) ≤ d * (3 * (ε * N)) := mul_le_mul_of_nonneg_left h1 hdr.le
      have h3 : d * q ≤ d * (ε * N) := mul_le_mul_of_nonneg_left hqε hdr.le
      have h4 : d * ℓ ≤ d * (ε * N) := mul_le_mul_of_nonneg_left s_ℓ' hdr.le
      have e : d * (ε * N) = ε * d * N := by ring
      linarith
    have p3 : (b + ab + xh + g + yh) * K ≤ 5.06 * N * K :=
      mul_le_mul_of_nonneg_right (by linarith) hK0
    have p4 : 5.06 * N * (θ * d) ≤ 0.43 * (ε * d) * N := by
      have := mul_le_mul_of_nonneg_left hθdε (show (0 : ℝ) ≤ 5.06 * N by linarith)
      have h0 : 0 ≤ ε * d * N := mul_nonneg (mul_nonneg hε0 hdr.le) hN0
      have e : 5.06 * N * (ε * d / 12) = 5.06 / 12 * (ε * d * N) := by ring
      have e' : 0.43 * (ε * d) * N = 0.43 * (ε * d * N) := by ring
      linarith
    have eK : 5.06 * N * K = 5.06 * N + 232.76 * (R0 d * N) + 5.06 * N * (θ * d) := by simp only [K]; ring
    have eT : (23 + 325 * R0 d + 11 * (ε * d)) * N = 23 * N + 325 * (R0 d * N) + 11 * (ε * d) * N := by ring
    have eP : 2 * N * (1 + 46 * R0 d) = 2 * N + 92 * (R0 d * N) := by ring
    have hRN : 0 ≤ R0 d * N := mul_nonneg hR0 hN0
    have eE : b * K + ab * K + xh * K + g * K + yh * K = (b + ab + xh + g + yh) * K := by ring
    have hεdN : 0 ≤ ε * d * N := mul_nonneg (mul_nonneg hε0 hdr.le) hN0
    linarith
  -- step 4: from the net identity to `|B| - |G|`
  have hN1 : 1 ≤ N := by
    have h : 0 < (B ∪ YH).card := Nat.cast_pos.mp hNpos
    have : (1 : ℝ) ≤ ((B ∪ YH).card : ℝ) := by exact_mod_cast h
    exact this
  have hlogN : logb 2 N ≤ d - D / 2 :=
    (logb_le_logb_of_le (by norm_num) hNpos (by linarith : N ≤ 3 * N)).trans hlog
  have hlogN0 : 0 ≤ logb 2 N := logb_nonneg (by norm_num) hN1
  set Δ := (d : ℝ) - logb 2 N
  have hΔ1 : D / 2 ≤ Δ := by simp only [Δ]; linarith
  have hΔ2 : Δ ≤ d := by simp only [Δ]; linarith
  have hΔ0 : 0 ≤ Δ := by linarith
  have hid : b + ab + xh - g - yh = 2 * (b - g) - S := by simp only [S]; rw [f_a]; ring
  have hp1 : Δ * (2 * (b - g) - S) ≤ (23 + 325 * R0 d + 11 * (ε * d)) * N := by
    rw [← hid]; exact (le_abs_self _).trans (hpop.trans hRHS)
  have hΔS : Δ * S ≤ d * (ε * N) := by
    have h1 : Δ * S ≤ Δ * |S| := mul_le_mul_of_nonneg_left (le_abs_self S) hΔ0
    have h2 : Δ * |S| ≤ d * |S| := mul_le_mul_of_nonneg_right hΔ2 (abs_nonneg S)
    have h3 : (d : ℝ) * |S| ≤ d * (ε * N) := mul_le_mul_of_nonneg_left hSε hdr.le
    linarith
  set T := (23 + 325 * R0 d + 12 * (ε * d)) * N
  have hT2 : 2 * (Δ * (b - g)) ≤ T := by
    have e : Δ * (2 * (b - g) - S) = 2 * (Δ * (b - g)) - Δ * S := by ring
    have e2 : d * (ε * N) = ε * d * N := by ring
    have e3 : (23 + 325 * R0 d + 11 * (ε * d)) * N = 23 * N + 325 * (R0 d * N) + 11 * (ε * d * N) := by ring
    have e4 : T = 23 * N + 325 * (R0 d * N) + 12 * (ε * d * N) := by simp only [T]; ring
    rw [e4]; linarith
  have hDT : D * (b - g) ≤ T := by
    rcases le_or_gt 0 (b - g) with h | h
    · have := mul_le_mul_of_nonneg_right hΔ1 h; linarith
    · have : D * (b - g) < 0 := mul_neg_of_pos_of_neg hD0 h
      have : 0 ≤ T := mul_nonneg (by have := mul_nonneg hε0 hdr.le; linarith) hN0
      linarith
  -- step 5: the constants
  set u : ℝ := D ^ 2 / d
  have hud : u * d = D ^ 2 := by simp only [u]; field_simp
  have hu1 : 2000 * R0 d + 200 ≤ u := by
    rw [le_div_iff₀ hdr]; linarith
  have hu2 : u ≤ D := by
    rw [div_le_iff₀ hdr]; have := mul_le_mul_of_nonneg_left hDd hD0.le; rw [sq]; linarith
  have hεd : ε * d ≤ 0.0024 * u := by
    have h1 : ε ≤ 24 * ((D / d) ^ 2 / 10000) := by simp only [ε]; linarith
    have h2 : (D / d) ^ 2 * d = u := by simp only [u]; field_simp
    have h3 := mul_le_mul_of_nonneg_right h1 hdr.le
    have e : 24 * ((D / d) ^ 2 / 10000) * d = 24 / 10000 * ((D / d) ^ 2 * d) := by ring
    linarith
  have hθD : θ * D ≤ u / 10000 := by
    have h1 := mul_le_mul_of_nonneg_right hθs hD0.le
    have h2 : (D / d) ^ 2 / 10000 * D ≤ (D / d) ^ 2 / 10000 * d :=
      mul_le_mul_of_nonneg_left hDd (by positivity)
    have h3 : (D / d) ^ 2 / 10000 * d = u / 10000 := by simp only [u]; field_simp
    linarith
  have hT' : T ≤ 0.31 * D * N := by
    have h1 : 23 + 325 * R0 d + 12 * (ε * d) ≤ 0.31 * D := by linarith
    have := mul_le_mul_of_nonneg_right h1 hN0
    have e : 0.31 * D * N = 0.31 * D * N := rfl
    simp only [T]; linarith
  have hbg : b - g ≤ 0.31 * N := by
    have : D * (b - g) ≤ D * (0.31 * N) := by
      have e : D * (0.31 * N) = 0.31 * D * N := by ring
      linarith
    exact le_of_mul_le_mul_left this hD0
  have hg68 : 0.68 * N ≤ g := by
    have e : (1 - 3 * ε) * N = N - 3 * (ε * N) := by ring
    linarith
  -- step 6: the growth of the good stars
  have hslab : ∀ s : Bool, logb 2 (((slab G s).card : ℝ) + (slab B s).card) ≤ d - D / 2 := by
    intro s
    have h1 : ((slab G s).card : ℝ) ≤ g := by simp only [g]; exact_mod_cast card_filter_le _ _
    have h2 : ((slab B s).card : ℝ) ≤ b := by simp only [b]; exact_mod_cast card_filter_le _ _
    rcases (show (0 : ℝ) ≤ ((slab G s).card : ℝ) + (slab B s).card from
      add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).eq_or_lt with h0 | h0
    · rw [← h0]; simp; linarith
    · exact (logb_le_logb_of_le (by norm_num) h0 (by linarith)).trans hlog
  have hgrow := good_growth hN hθ0 hρ hd hD0.le hDd hslab
  have hcoef : 0 ≤ D / (2 * d) - 4 * θ := by
    have : θ * D ≤ D ^ 2 / (2 * d) / 4 := by
      have hu0 : 0 ≤ u := by positivity
      have : u / 10000 ≤ u / 8 := by linarith
      have e : D ^ 2 / (2 * d) / 4 = u / 8 := by simp only [u]; ring
      linarith
    have e : D / (2 * d) - 4 * θ = (D ^ 2 / (2 * d) - 4 * (θ * D)) / D := by field_simp
    rw [e]; apply div_nonneg _ hD0.le; linarith
  have hfin : D * ((D / (2 * d) - 4 * θ) * g) ≤ T := by
    have h1 : (D / (2 * d) - 4 * θ) * g ≤ b - g := by
      have e : (1 + D / (2 * d) - 4 * θ) * g = g + (D / (2 * d) - 4 * θ) * g := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h1 hD0.le
    linarith
  have hfin2 : D * ((D / (2 * d) - 4 * θ) * (0.68 * N)) ≤ T :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg68 hcoef) hD0.le) hfin
  have e : D * ((D / (2 * d) - 4 * θ) * (0.68 * N)) = 0.68 * N * (u / 2 - 4 * (θ * D)) := by
    simp only [u]; field_simp
  rw [e] at hfin2
  simp only [T] at hfin2
  have h1 : 0.68 * N * (u / 2 - 4 * (θ * D)) ≥ 0.68 * N * (u / 2 - 4 * (u / 10000)) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  have h2 : (23 + 325 * R0 d + 12 * (ε * d)) * N ≤ (23 + 325 * R0 d + 12 * (0.0024 * u)) * N := by
    apply mul_le_mul_of_nonneg_right _ hN0; linarith
  have h3 : 0.68 * (u / 2 - 4 * (u / 10000)) ≤ 23 + 325 * R0 d + 12 * (0.0024 * u) := by
    have : 0.68 * N * (u / 2 - 4 * (u / 10000)) ≤ (23 + 325 * R0 d + 12 * (0.0024 * u)) * N := by linarith
    have e1 : 0.68 * N * (u / 2 - 4 * (u / 10000)) = (0.68 * (u / 2 - 4 * (u / 10000))) * N := by ring
    rw [e1] at this
    exact le_of_mul_le_mul_right this hNpos
  linarith

end ErasedChart

end X1362
