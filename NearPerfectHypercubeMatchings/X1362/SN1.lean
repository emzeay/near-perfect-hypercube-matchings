import X1362.SM3

/-!
# Survivor numerics: two obstructions in the hypotheses of `survReady_main`

The hypotheses of `survReady_main` (`X1362/SM3.lean`) are **not jointly satisfiable**.

* **`sm3_T1_inconsistent`** (any `d ≥ 1`, any parameters). The global LLL condition
  `h2 : pg ≤ xg * (1 - 2 * p * Dg)` with `pg > 0` (from `hT3`) forces `2 p Dg < 1`, and `hDg`
  has the factor `2 * 2 ^ d`, so `p < 2^{-d}/128`. But `hT1` bounds `p` below by
  `2 exp(-2 tw² / (gm² (8(L+1)+8)² d (4(L+1)+4)))` with `gm ≥ 8/(dβ²) ≥ 32/d`, which is
  at least `2 exp(-tw² d / 1048576)`; and the assignment chain `hdZa`, `hdemZ`, `hdem0`
  forces `tw ≤ 1 + 16 eT ≤ 3/2`. So `p ≥ 2 exp(-d/400000) > 2^{-d}`.

* **`sm3_T3_k_large`** (the global phase test). `hT3`, `h1`, `h2` force
  `tg² > 2048 · 2^d`, while `hbud` forces `tg < λ k ≤ k/200`; hence
  `81920000 · 2^d < k²`. So even the global test alone excludes `k ≲ 9000 · 2^{d/2}`,
  in particular the range `n/128 < k` near the lower end.

In the manuscript (`X1362-proof.md`, "The quantitative concentration estimates") the phase
test has `O(kq/δ)` seeds and a dependency neighbourhood of size `k n^{O(1)} q^{O(L)}`, and the
asymmetric local lemma is used with the product `∏ (1 - x_i)` (not the linearisation
`1 - 2 p Dg`), with `x_ph = √p_ph`. The interface of `run_tests` in Lean uses the crude seed
set `globN` of size `≤ 2 · 2^d` (`hng` in `survReady_main`) and the linearised condition.
-/

namespace X1362

open Real

set_option maxHeartbeats 1000000 in
/-- **Obstruction 1.** `hT1`, `hT3`, `hDg`, `h2` together with the assignment chain
`hdZa`, `hdemZ`, `hdem0`, `hℓ1` of `survReady_main` are contradictory for every `d ≥ 1`. -/
theorem sm3_T1_inconsistent {d : ℕ} (hd : 1 ≤ d) {β ξ cf : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (q : ℕ) (hq : 0 < q) {L : ℕ} {eT : ℝ} (heT1 : eT ≤ 1 / 32)
    {tw tg : ℝ} (htw : 0 < tw) {p pg xg : ℝ} {Dg : ℕ} (hp0 : 0 ≤ p) (hxg : 0 ≤ xg)
    (hT1 : 2 * exp (-2 * tw ^ 2 / ((max (8 / d / β ^ 2) (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β))) ^ 2 *
      (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 * ((d : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤ p)
    (hT3 : 2 * exp (-2 * tg ^ 2 / ((1 : ℝ) ^ 2 * (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      (((2 * 2 ^ d : ℕ) : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤ pg)
    (hDg : (2 * 2 ^ d) * (4 * (L + 1) + 4) * ((q + 1) ^ (4 * (L + 1) + 3) * (2 * d + (d + 1) + 1)) ≤ Dg)
    (h2 : pg ≤ xg * (1 - 2 * p * Dg))
    {D kt sF : ℕ} {ξr : ℝ} {dZ0 ℓ1 dem : ℝ}
    (hdZa : dZ0 ≤ 1 + 16 * eT - tw - 1 / q * (d * (8 / d / β ^ 2)))
    (hℓ1 : ((((d + 1 - D) + 2 * kt + ⌊ξr * ((d + 1 : ℕ) : ℝ)⌋₊ + (⌊3 * ξ * d⌋₊ + 1)) + ⌊3 * ξ * d⌋₊ +
      ((d + 1 - D) + sF) + 1 : ℕ) : ℝ) ≤ ℓ1)
    (hdem0 : 0 ≤ dem)
    (hdemZ : dem ≤ dZ0 - max (8 / d / β ^ 2) (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β)) * ℓ1) :
    False := by
  set gm := max (8 / d / β ^ 2) (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β)) with hgmdef
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hβ2 : β ^ 2 ≤ 1 / 4 := by nlinarith
  have hβ2p : 0 < β ^ 2 := by positivity
  -- `gm * d ≥ 32`
  have h8 : (32 : ℝ) ≤ 8 / β ^ 2 := by rw [le_div_iff₀ hβ2p]; linarith
  have hgmd : 32 ≤ gm * d := by
    have : 8 / (d : ℝ) / β ^ 2 * d = 8 / β ^ 2 := by field_simp
    have h := mul_le_mul_of_nonneg_right (le_max_left (8 / (d : ℝ) / β ^ 2)
      (cf / (((d - ⌊3 * ξ * d⌋₊ : ℕ) : ℝ) * β))) hd0.le
    rw [← hgmdef, this] at h
    linarith
  have hgm0 : 0 < gm := by
    by_contra h; rw [not_lt] at h; nlinarith
  -- `tw ≤ 3/2`
  have hℓ10 : 0 ≤ ℓ1 := le_trans (Nat.cast_nonneg _) hℓ1
  have hlast : 0 ≤ 1 / (q : ℝ) * (d * (8 / d / β ^ 2)) := by positivity
  have hgl : 0 ≤ gm * ℓ1 := mul_nonneg hgm0.le hℓ10
  have htw32 : tw ≤ 3 / 2 := by linarith
  -- the denominator of `hT1`
  set A : ℝ := 8 * ((L + 1 : ℕ) : ℝ) + 8 with hA
  set B : ℝ := 4 * ((L + 1 : ℕ) : ℝ) + 4 with hB
  have hA16 : 16 ≤ A := by rw [hA]; have : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_pos L); linarith
  have hB8 : 8 ≤ B := by rw [hB]; have : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_pos L); linarith
  set den : ℝ := gm ^ 2 * A ^ 2 * ((d : ℝ) * B) with hden
  have hden_d : 2097152 ≤ den * d := by
    have e : den * d = (gm * d) ^ 2 * A ^ 2 * B := by rw [hden]; ring
    rw [e]
    have h1 : (1024 : ℝ) ≤ (gm * d) ^ 2 := by nlinarith
    have h2' : (256 : ℝ) ≤ A ^ 2 := by nlinarith
    have h3 : (262144 : ℝ) ≤ (gm * d) ^ 2 * A ^ 2 := by nlinarith
    nlinarith
  have hdenp : 0 < den := by
    rw [hden]; have : 0 < A := by linarith
    have : 0 < B := by linarith
    positivity
  have hX : 2 * tw ^ 2 / den ≤ d / 400000 := by
    rw [div_le_iff₀ hdenp]
    have : (d : ℝ) / 400000 * den = den * d / 400000 := by ring
    rw [this]
    nlinarith
  have hexp1 : exp (-((d : ℝ) / 400000)) ≤ exp (-2 * tw ^ 2 / den) := by
    apply exp_le_exp.mpr
    have : -2 * tw ^ 2 / den = -(2 * tw ^ 2 / den) := by ring
    rw [this]; linarith
  have hpl : 2 * exp (-((d : ℝ) / 400000)) ≤ p := le_trans (by linarith) hT1
  -- `2 p Dg < 1`
  have hpg : 0 < pg := lt_of_lt_of_le (by positivity) hT3
  have hlt : 2 * p * Dg < 1 := by
    by_contra h; rw [not_lt] at h
    have : xg * (1 - 2 * p * Dg) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxg (by linarith)
    linarith
  -- `Dg ≥ 64 · 2^d`
  have hDgn : 64 * 2 ^ d ≤ Dg := by
    refine le_trans ?_ hDg
    have ha : 8 ≤ 4 * (L + 1) + 4 := by omega
    have hb : 1 ≤ (q + 1) ^ (4 * (L + 1) + 3) := Nat.one_le_pow _ _ (by omega)
    have hc : 4 ≤ 2 * d + (d + 1) + 1 := by omega
    calc 64 * 2 ^ d = (2 * 2 ^ d) * 8 * (1 * 4) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl ha) (Nat.mul_le_mul hb hc)
  have hDgr : (64 : ℝ) * 2 ^ d ≤ Dg := by exact_mod_cast hDgn
  have hprod : 256 * ((2 : ℝ) ^ d * exp (-((d : ℝ) / 400000))) < 1 := by
    have h2d : (0 : ℝ) ≤ 2 ^ d := by positivity
    have : 2 * (2 * exp (-((d : ℝ) / 400000))) * (64 * 2 ^ d) ≤ 2 * p * Dg := by
      apply mul_le_mul (by linarith) hDgr (by positivity) (by linarith)
    nlinarith
  have hpow : (2 : ℝ) ^ d = exp (log 2 * d) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  have hone : 1 ≤ (2 : ℝ) ^ d * exp (-((d : ℝ) / 400000)) := by
    rw [hpow, ← exp_add]
    apply one_le_exp
    have := Real.log_two_gt_d9
    nlinarith
  linarith

set_option maxHeartbeats 1000000 in
/-- **Obstruction 2.** `hT3`, `h1`, `h2` and `hbud` of `survReady_main` force
`81920000 · 2^d < k²`. -/
theorem sm3_T3_k_large {d k : ℕ} {lam Dw : ℝ} (hlam : 0 < lam) (hlam1 : 200 * lam ≤ 1) (hD0 : 0 < Dw)
    (q : ℕ) (hq : 0 < q) {L : ℕ} {tg : ℝ} (htg : 0 < tg) {p pg xg : ℝ} {Dl Dg : ℕ}
    (hp0 : 0 ≤ p) (hxg : 0 ≤ xg)
    (hT3 : 2 * exp (-2 * tg ^ 2 / ((1 : ℝ) ^ 2 * (8 * ((L + 1 : ℕ) : ℝ) + 8) ^ 2 *
      (((2 * 2 ^ d : ℕ) : ℝ) * (4 * ((L + 1 : ℕ) : ℝ) + 4)))) ≤ pg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p * Dg))
    {ρ : ℝ} (hρ0 : 0 < ρ)
    (hbud : tg + 2 / q + 4 * (3 * 2 * ρ * (2 * (q * smPb d k lam Dw + 1) + 4 * (100 * lam * k))) +
      3 * 2 * ρ * (3 * (100 * lam * k)) + 1 ≤ ⌈lam * k⌉₊) :
    81920000 * (2 : ℝ) ^ d < (k : ℝ) ^ 2 := by
  have hkr : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hS : 0 ≤ smPb d k lam Dw := by unfold smPb; positivity
  -- `tg < λ k ≤ k / 200`
  have hceil : (⌈lam * k⌉₊ : ℝ) < lam * k + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm : 0 ≤ 2 / (q : ℝ) + 4 * (3 * 2 * ρ * (2 * (q * smPb d k lam Dw + 1) + 4 * (100 * lam * k))) +
      3 * 2 * ρ * (3 * (100 * lam * k)) := by positivity
  have htgk : tg < k / 200 := by
    have : lam * k ≤ k / 200 := by nlinarith
    linarith
  -- `tg² > 2048 · 2^d`
  have hxg2 : xg ≤ 1 / 2 := by
    have : 0 ≤ 2 * p * Dl := by positivity
    linarith
  have hpg : pg ≤ 1 / 2 := by
    have : 0 ≤ 2 * p * Dg := by positivity
    have : xg * (1 - 2 * p * Dg) ≤ xg := by nlinarith
    linarith
  set A : ℝ := 8 * ((L + 1 : ℕ) : ℝ) + 8 with hA
  set B : ℝ := 4 * ((L + 1 : ℕ) : ℝ) + 4 with hB
  have hA16 : 16 ≤ A := by rw [hA]; have : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_pos L); linarith
  have hB8 : 8 ≤ B := by rw [hB]; have : (1 : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := (by exact_mod_cast Nat.succ_pos L); linarith
  have hN : (((2 * 2 ^ d : ℕ) : ℝ)) = 2 * 2 ^ d := by push_cast; ring
  rw [hN, one_pow, one_mul] at hT3
  set den : ℝ := A ^ 2 * (2 * 2 ^ d * B) with hden
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hden0 : 4096 * 2 ^ d ≤ den := by
    rw [hden]
    have : (256 : ℝ) ≤ A ^ 2 := by nlinarith
    have : (16 : ℝ) * 2 ^ d ≤ 2 * 2 ^ d * B := by nlinarith
    nlinarith
  have hdenp : 0 < den := by linarith
  have hexp : exp (-2 * tg ^ 2 / den) ≤ 1 / 4 := by linarith
  have hX : 1 < 2 * tg ^ 2 / den := by
    by_contra h; rw [not_lt] at h
    have : exp (-1) ≤ exp (-2 * tg ^ 2 / den) := by
      apply exp_le_exp.mpr
      have : -2 * tg ^ 2 / den = -(2 * tg ^ 2 / den) := by ring
      rw [this]; linarith
    have := Real.exp_one_lt_d9
    have h1e : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos 1, exp_pos (-1)]
  have htg2 : 2048 * (2 : ℝ) ^ d < tg ^ 2 := by
    rw [lt_div_iff₀ hdenp] at hX
    nlinarith
  have : tg ^ 2 < ((k : ℝ) / 200) ^ 2 := by nlinarith
  nlinarith

end X1362
