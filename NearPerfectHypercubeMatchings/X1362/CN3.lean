import X1362.CN1

/-!
# Numerics of the directed finish: the finite core

With `X = δ^{-K}` in the application, the choices
`γ = δ/4`, `sc = 2 d |U|`, `M = ⌊2^{(1-γ)d}⌋`, `K = ⌈8X⌉`, `Δ = ⌈1/a₀⌉ + 4`,
`ℓ = ρ = ⌊m/1000⌋`, `B = {0, …, ℓ-1}` satisfy all numerical hypotheses of the
directed finish (`finishReady_of_clock`, `r1`–`r25`), and a pairs bound
`32 p ≤ β 2^n` gives `hpairs` (**`finish_num_core`**), given explicit
inequalities in `n, m, δ, X`.
-/

namespace X1362

open Finset Real

/-- `√x ≤ 3/2 √m` for `0 ≤ x ≤ 2m`. -/
lemma sqrt_le_of_le_two_mul {x m : ℝ} (hx : 0 ≤ x) (h : x ≤ 2 * m) : √x ≤ 3 / 2 * √m := by
  have hm : 0 ≤ m := by linarith
  have : x ≤ (3 / 2 * √m) ^ 2 := by rw [mul_pow, Real.sq_sqrt hm]; linarith
  calc √x ≤ √((3 / 2 * √m) ^ 2) := Real.sqrt_le_sqrt this
    _ = 3 / 2 * √m := Real.sqrt_sq (by positivity)

/-- The auxiliary `t = 2^{m/8}` and the Hamming ball. -/
lemma tpow_facts {m ℓ : ℕ} {X : ℝ} (hX : 0 ≤ X) (Hm2 : 2 ^ 44 * m ^ 2 ≤ 2 ^ m)
    (HX4 : X ^ 4 ≤ (2 : ℝ) ^ m) (hℓ32 : 32 * ℓ ≤ m) :
    ∃ t : ℝ, 1 ≤ t ∧ t ^ 8 = (2 : ℝ) ^ m ∧ (2 : ℝ) ^ 22 * m ≤ t ^ 4 ∧ X ≤ t ^ 2 ∧
      ((hball (fun _ : Fin m => false) ℓ).card : ℝ) ≤ t ^ 2 ∧ (2 : ℝ) ^ ℓ ≤ t := by
  have hℓm : ℓ ≤ m := by omega
  set t : ℝ := (2 : ℝ) ^ ((m : ℝ) / 8) with htdef
  have ht0 : 0 < t := by positivity
  have ht1 : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
  have ht8 : t ^ 8 = (2 : ℝ) ^ m := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have ht4 : (2 : ℝ) ^ 22 * m ≤ t ^ 4 := by
    have h1 : ((2 : ℝ) ^ 22 * m) ^ 2 ≤ (t ^ 4) ^ 2 := by
      rw [← pow_mul, ht8]
      have : ((2 ^ 44 * m ^ 2 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Hm2
      push_cast at this
      calc ((2 : ℝ) ^ 22 * m) ^ 2 = 2 ^ 44 * (m : ℝ) ^ 2 := by ring
        _ ≤ 2 ^ m := by norm_num at this ⊢; exact this
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have hXt : X ≤ t ^ 2 := by
    have h1 : X ^ 4 ≤ (t ^ 2) ^ 4 := by rw [← pow_mul, ht8]; exact HX4
    exact (pow_le_pow_iff_left₀ hX (by positivity) (by norm_num)).mp h1
  have h17 : ((17 : ℝ) / 16) ^ m ≤ t := by
    have h1 : (((17 : ℝ) / 16) ^ m) ^ 8 ≤ t ^ 8 := by
      rw [ht8, ← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) m
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  have h16 : (16 : ℝ) ^ ℓ ≤ t := by
    have h1 : ((16 : ℝ) ^ ℓ) ^ 8 ≤ t ^ 8 := by
      rw [ht8, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h1
  refine ⟨t, ht1, ht8, ht4, hXt, ?_, le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) ℓ) h16⟩
  set Z : ℕ := (hball (fun _ : Fin m => false) ℓ).card with hZdef
  have h1 : ((Z * 16 ^ (m - ℓ) : ℕ) : ℝ) ≤ ((17 ^ m : ℕ) : ℝ) := by
    exact_mod_cast card_hball_mul_le m ℓ
  push_cast at h1
  have e : (17 : ℝ) ^ m = ((17 : ℝ) / 16) ^ m * 16 ^ ℓ * 16 ^ (m - ℓ) := by
    rw [div_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hℓm]
    field_simp
  have h2 : ((17 : ℝ) / 16) ^ m * 16 ^ ℓ ≤ t ^ 2 := by
    rw [sq]; exact mul_le_mul h17 h16 (by positivity) ht0.le
  have h3 : (0 : ℝ) < 16 ^ (m - ℓ) := by positivity
  have : (Z : ℝ) * 16 ^ (m - ℓ) ≤ t ^ 2 * 16 ^ (m - ℓ) := by
    rw [e] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 h3.le)
  exact le_of_mul_le_mul_right this h3

/-- The room inequalities `r17`, `r24`, `r25` in terms of `t`. -/
lemma room_num {t m X Z T' T₀ c tl : ℝ} (ht1 : 1 ≤ t) (hm : 1 ≤ m) (ht4 : 2 ^ 22 * m ≤ t ^ 4)
    (hXt : X ≤ t ^ 2) (hZ0 : 0 ≤ Z) (hZ : Z ≤ t ^ 2) (hT'0 : 0 ≤ T') (hT' : T' ≤ 2044 * m * X)
    (hT₀ : T₀ ≤ 4114 * m * X) (hc : c * tl = t ^ 8) (htl : tl ≤ t) (htl0 : 0 < tl) :
    64 * (16 * T' * Z + 4) ≤ t ^ 8 ∧ T₀ + 4 ≤ t ^ 8 ∧ 2 * T₀ < c := by
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < m := by linarith
  have hmt2 : 0 < m * t ^ 2 := by positivity
  have hXm : m * X ≤ m * t ^ 2 := mul_le_mul_of_nonneg_left hXt hm0.le
  have hT'2 : T' ≤ 2044 * (m * t ^ 2) := by nlinarith
  have hT₀2 : T₀ ≤ 4114 * (m * t ^ 2) := by nlinarith
  have h44 : t ^ 4 * t ^ 4 = t ^ 8 := by ring
  have h24 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
  have h4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
  have hmt4 : m * t ^ 2 ≤ m * t ^ 4 := mul_le_mul_of_nonneg_left h24 hm0.le
  have hA : (2 : ℝ) ^ 22 * (m * t ^ 4) ≤ t ^ 8 := by
    rw [← h44, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ht4 (by positivity)
  have hmt4' : 1 ≤ m * t ^ 4 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : T' * Z ≤ 2044 * (m * t ^ 2) * t ^ 2 := mul_le_mul hT'2 hZ hZ0 (by positivity)
    have h2 : 2044 * (m * t ^ 2) * t ^ 2 = 2044 * (m * t ^ 4) := by ring
    nlinarith
  · nlinarith
  · have hc0 : 0 < c := by
      by_contra h; push Not at h
      have : c * tl ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h htl0.le
      have : 0 < t ^ 8 := by positivity
      linarith
    -- `c ≥ t^7 ≥ 2^22 m t^2 > 2 T₀`
    have h7 : t ^ 7 ≤ c := by
      have : t ^ 7 * t ≤ c * t := by
        have e : t ^ 7 * t = t ^ 8 := by ring
        rw [e, ← hc]; exact mul_le_mul_of_nonneg_left htl hc0.le
      exact le_of_mul_le_mul_right this ht0
    have h32 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ ht1 (by norm_num)
    have h73 : (2 : ℝ) ^ 22 * m * t ^ 2 ≤ t ^ 7 := by
      have e : t ^ 7 = t ^ 4 * t ^ 3 := by ring
      rw [e]; exact mul_le_mul ht4 h32 (by positivity) (by positivity)
    have : 2 * T₀ < (2 : ℝ) ^ 22 * m * t ^ 2 := by nlinarith
    linarith

/-- The palette inequality `r23`. -/
lemma r23_num {C X : ℝ} {m ℓ T₀ : ℕ} (hC : 0 < C) (hX : 1 ≤ X) (hmr : (1 : ℝ) ≤ m)
    (Hm1 : (2000 * (17 * C + 1)) ^ 2 ≤ (m : ℝ)) (HCX : C * Real.log X ≤ m / 2000)
    (hℓr : (m : ℝ) / 1000 - 1 ≤ ℓ) (hT : (T₀ : ℝ) ≤ 4114 * m * X) :
    C * (3 * √(((m - ℓ : ℕ) : ℝ) + 1) + Real.log ((T₀ : ℝ) + 2)) ≤ ℓ := by
  have hsq : √(((m - ℓ : ℕ) : ℝ) + 1) ≤ 3 / 2 * √(m : ℝ) := by
    apply sqrt_le_of_le_two_mul (by positivity)
    have : ((m - ℓ : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m ℓ
    linarith
  have hsm1 : (1 : ℝ) ≤ √(m : ℝ) := by rw [Real.one_le_sqrt]; exact hmr
  have hlogm : Real.log m ≤ 2 * √(m : ℝ) := by
    have := Real.log_le_rpow_div (x := (m : ℝ)) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at this; linarith
  have hmX : 1 ≤ (m : ℝ) * X := one_le_mul_of_one_le_of_one_le hmr hX
  have hlogT : Real.log ((T₀ : ℝ) + 2) ≤ 10 + Real.log m + Real.log X := by
    have h1 : (T₀ : ℝ) + 2 ≤ 4116 * m * X := by
      have : (4116 : ℝ) * m * X = 4114 * m * X + 2 * (m * X) := by ring
      linarith
    have h2 : Real.log ((T₀ : ℝ) + 2) ≤ Real.log (4116 * m * X) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      at h2
    have h3 : Real.log 4116 ≤ 10 := by
      have : (4116 : ℝ) ≤ 2 ^ 13 := by norm_num
      have h4 := Real.log_le_log (by norm_num) this
      rw [Real.log_pow] at h4
      have := Real.log_two_lt_d9
      push_cast at h4; linarith
    linarith
  have hsqm : (2000 * (17 * C + 1)) ≤ √(m : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; exact Hm1
  have hmm : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt (by positivity)
  have hkey : 2000 * ((17 * C + 1) * √(m : ℝ)) ≤ m := by
    have := mul_le_mul_of_nonneg_right hsqm (Real.sqrt_nonneg (m : ℝ))
    rw [hmm] at this; linarith
  have hA : 3 * √(((m - ℓ : ℕ) : ℝ) + 1) + Real.log ((T₀ : ℝ) + 2) ≤
      6.5 * √(m : ℝ) + 10 + Real.log X := by linarith
  have hB := mul_le_mul_of_nonneg_left hA hC.le
  have hC10 : C * 10 ≤ C * (10 * √(m : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hC.le
  have e1 : C * (6.5 * √(m : ℝ) + 10 + Real.log X) = 6.5 * (C * √(m : ℝ)) + C * 10 + C * Real.log X := by
    ring
  have e2 : C * (10 * √(m : ℝ)) = 10 * (C * √(m : ℝ)) := by ring
  have e3 : (17 * C + 1) * √(m : ℝ) = 17 * (C * √(m : ℝ)) + √(m : ℝ) := by ring
  have hCs : 0 ≤ C * √(m : ℝ) := by positivity
  linarith

/-- The separator inequality `r13`. -/
lemma r13_num {m a u : ℕ} {D E F Y Mb Kc sd sn : ℝ} (hu : (u : ℝ) ≤ E) (har : (a : ℝ) ≤ u * D)
    (hD1 : 1 ≤ D) (hE0 : 0 < E) (hMbY' : Y - 1 ≤ Mb) (hY2 : 2 ≤ Y) (hYlow : E * F ≤ Y * D)
    (hF : 20 * π * sn * ((m : ℝ) + 1) * D ^ 2 ≤ F) (hsd : sd ≤ sn) (hsd0 : 0 < sd) (hK1 : 1 ≤ Kc) :
    8 * ((m : ℝ) + 1) * a ≤ 2 * Kc * (Mb / (2 * π * sd) - u) := by
  have hpi : 0 < π := Real.pi_pos
  have hD0 : 0 < D := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hMb2 : Y / 2 ≤ Mb := by linarith
  set G : ℝ := ((m : ℝ) + 1) * D * E with hG
  have hG0 : 0 ≤ G := by positivity
  have hstep : 5 * G ≤ Mb / (2 * π * sd) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 5 * G * (2 * π * sd) ≤ 5 * G * (2 * π * sn) := by gcongr
    have h2 : 5 * G * (2 * π * sn) * (2 * D) = E * (20 * π * sn * ((m : ℝ) + 1) * D ^ 2) := by
      rw [hG]; ring
    have h3 : E * (20 * π * sn * ((m : ℝ) + 1) * D ^ 2) ≤ E * F := mul_le_mul_of_nonneg_left hF hE0.le
    have h4 : 5 * G * (2 * π * sn) * (2 * D) ≤ Y / 2 * (2 * D) := by
      have : Y / 2 * (2 * D) = Y * D := by ring
      linarith
    have h5 : 5 * G * (2 * π * sn) ≤ Y / 2 := le_of_mul_le_mul_right h4 (by positivity)
    linarith
  have huG : (u : ℝ) ≤ G := by
    have h1 : 1 ≤ ((m : ℝ) + 1) * D := by nlinarith
    have : E ≤ ((m : ℝ) + 1) * D * E := by nlinarith
    linarith
  have haG : ((m : ℝ) + 1) * a ≤ G := by
    have h1 : (a : ℝ) ≤ D * E := le_trans har (by nlinarith)
    have : ((m : ℝ) + 1) * a ≤ ((m : ℝ) + 1) * (D * E) := mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [hG]; linarith
  have hpos : 4 * (((m : ℝ) + 1) * a) ≤ Mb / (2 * π * sd) - u := by linarith
  have h0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * a := by positivity
  have : 2 * (4 * (((m : ℝ) + 1) * a)) ≤ 2 * Kc * (4 * (((m : ℝ) + 1) * a)) := by nlinarith
  have h6 : 2 * Kc * (4 * (((m : ℝ) + 1) * a)) ≤ 2 * Kc * (Mb / (2 * π * sd) - u) :=
    mul_le_mul_of_nonneg_left hpos (by linarith)
  nlinarith

/-- The pairs bound. -/
lemma pairs_num {β D E N : ℝ} {m a u p n' : ℕ} (hu : (u : ℝ) ≤ E) (har : (a : ℝ) ≤ u * D)
    (hD0 : 0 < D) (hE0 : 0 < E) (hβ' : 256 * ((m : ℝ) + 1) * D ≤ β * N) (hN : E * N = 2 ^ n')
    (hp : 32 * (p : ℝ) ≤ β * 2 ^ n') :
    ((16 * (p + 8 * (m + 1) * a) : ℕ) : ℝ) ≤ β * 2 ^ n' := by
  push_cast
  have h1 : (a : ℝ) ≤ D * E := le_trans har (by nlinarith)
  have h2 : 128 * ((m : ℝ) + 1) * a ≤ 128 * ((m : ℝ) + 1) * (D * E) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 2 * (128 * ((m : ℝ) + 1) * (D * E)) ≤ β * N * E := by
    have := mul_le_mul_of_nonneg_right hβ' hE0.le; linarith
  have h4 : β * N * E = β * 2 ^ n' := by rw [← hN]; ring
  have e : (16 : ℝ) * (p + 8 * (m + 1) * a) = 16 * p + 128 * ((m : ℝ) + 1) * a := by ring
  rw [e]; linarith

set_option maxHeartbeats 2000000 in
/-- **The directed-finish numerics, finite form.** -/
theorem finish_num_core {C β : ℝ} (hC : 0 < C) (hβ : 0 < β) {n d m u a : ℕ} {a₀ δ X : ℝ}
    (hdm : d + m = n) (h2m : 2 * m ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : 1 ≤ X) (hXδ : 1 ≤ X * δ)
    (ha₀ : 1 ≤ a₀ * X) (ha₀1 : a₀ ≤ 1)
    (hu : (u : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) - δ * n / 2)) (ha : a ≤ u * 2 ^ m)
    (Hm1 : (2000 * (17 * C + 1)) ^ 2 ≤ (m : ℝ)) (Hm2 : 2 ^ 44 * m ^ 2 ≤ 2 ^ m)
    (HX4 : X ^ 4 ≤ (2 : ℝ) ^ m) (HCX : C * Real.log X ≤ m / 2000)
    (Hδd : 116 ≤ δ * d) (HnX : 56 * X ≤ n) (Hr3 : (m : ℝ) + 1 ≤ δ * n / 2)
    (H13 : 20 * π * √(n : ℝ) * ((m : ℝ) + 1) * ((2 : ℝ) ^ m) ^ 2 ≤ (2 : ℝ) ^ (δ * n / 4))
    (Hβ' : 256 * ((m : ℝ) + 1) * 2 ^ m ≤ β * (2 : ℝ) ^ (δ * n / 2)) :
    ∃ (γ : ℝ) (sc Mb Kc ρ Δ Lf Rep T₀ : ℕ) (B : Finset (Fin m)),
      sc = 2 * d * u ∧
      (∀ p : ℕ, 32 * (p : ℝ) ≤ β * 2 ^ d * 2 ^ m →
        ((16 * (p + 8 * (m + 1) * a) : ℕ) : ℝ) ≤ β * 2 ^ d * 2 ^ m) ∧
      1 ≤ d ∧ 4 ≤ m ∧ u + 2 ≤ 2 ^ d ∧
      28 ≤ a₀ * d ∧ 28 ≤ γ * d ∧ 0 < γ ∧ 0 < a₀ ∧ a₀ ≤ 1 ∧
      Real.logb 2 Mb ≤ (1 - γ) * d ∧ 28 * sc + 2 * d * u ≤ γ * d * sc ∧
      2 ≤ Kc * a₀ ∧ 2 ≤ Kc * γ ∧
      ((8 * (m + 1) * a : ℕ) : ℝ) ≤ 2 * Kc * (Mb / (2 * Real.pi * √(d : ℝ)) - u) ∧
      Lf = 2 * (Kc * 2 + 2) + 8 * (Kc * 8 + 8) ∧ Rep = Lf + 2 ∧
      T₀ = 2 + 2 * (Lf + 2 * m * Rep) + 4 * Δ ∧
      64 * (16 * (Lf + 2 * m * Rep) * (hball (fun _ : Fin m => false) ρ).card + 4) ≤ 2 ^ m ∧
      2 * d * u ≤ sc ∧ 3 ≤ Δ ∧ 2 + 1 / a₀ ≤ (Δ : ℝ) - 2 ∧
      B.card ≤ ρ ∧ 16 < B.card ∧ C * (3 * √((Bᶜ).card + 1) + Real.log (T₀ + 2)) ≤ B.card ∧
      T₀ + 4 ≤ 2 ^ m ∧ 2 * T₀ < 2 ^ (Bᶜ).card := by
  classical
  -- basic sizes
  have hCC : (1 : ℝ) ≤ 2000 * (17 * C + 1) := by linarith
  have hm4e6r : (4000000 : ℝ) ≤ m := by
    have : (2000 : ℝ) ^ 2 ≤ (2000 * (17 * C + 1)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith
  have hm4e6 : 4000000 ≤ m := by exact_mod_cast hm4e6r
  have hd2 : 2 ≤ d := by omega
  have e_dm : (d : ℝ) + m = n := by exact_mod_cast hdm
  have hdr : (n : ℝ) / 2 ≤ d := by
    have : ((2 * m : ℕ) : ℝ) ≤ n := by exact_mod_cast h2m
    push_cast at this; linarith
  have hdn : (d : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmr : (1 : ℝ) ≤ m := by linarith
  have hX0 : 0 < X := by linarith
  have ha₀0 : 0 < a₀ := by
    by_contra h; push Not at h
    have : a₀ * X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hX0.le
    linarith
  have hinva : 1 / a₀ ≤ X := by rw [div_le_iff₀ ha₀0]; linarith
  have hD1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hE0 : 0 < (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) := by positivity
  have h2n : (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) * (2 : ℝ) ^ (δ * n / 2) = (2 : ℝ) ^ n := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
  have h2dm : (2 : ℝ) ^ d * (2 : ℝ) ^ m = (2 : ℝ) ^ n := by rw [← pow_add, hdm]
  -- the constants
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℕ, Kc = ⌈8 * X⌉₊ := ⟨_, rfl⟩
  have hKc1 : 8 * X ≤ Kc := by rw [hKc]; exact Nat.le_ceil _
  have hKc2 : (Kc : ℝ) ≤ 9 * X := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * X by linarith); rw [← hKc] at this; linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ, Δ = ⌈1 / a₀⌉₊ + 4 := ⟨_, rfl⟩
  have hΔ1 : 1 / a₀ + 4 ≤ Δ := by rw [hΔ]; push_cast; linarith [Nat.le_ceil (1 / a₀)]
  have hΔ2 : (Δ : ℝ) ≤ X + 5 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / a₀ by positivity)
    rw [hΔ]; push_cast; linarith
  obtain ⟨Lf, hLf⟩ : ∃ Lf : ℕ, Lf = 2 * (Kc * 2 + 2) + 8 * (Kc * 8 + 8) := ⟨_, rfl⟩
  obtain ⟨Rep, hRep⟩ : ∃ Rep : ℕ, Rep = Lf + 2 := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, T₀ = 2 + 2 * (Lf + 2 * m * Rep) + 4 * Δ := ⟨_, rfl⟩
  have hmX : X ≤ m * X := by nlinarith
  have hT' : ((Lf + 2 * m * Rep : ℕ) : ℝ) ≤ 2044 * m * X := by
    have e1 : (Lf : ℝ) = 68 * Kc + 68 := by rw [hLf]; push_cast; ring
    have e2 : (Rep : ℝ) = Lf + 2 := by rw [hRep]; push_cast; ring
    push_cast; rw [e2, e1]
    have h1 : (m : ℝ) * (Kc : ℝ) ≤ m * (9 * X) := mul_le_mul_of_nonneg_left hKc2 (by positivity)
    have e3 : (68 : ℝ) * Kc + 68 + 2 * m * (68 * Kc + 68 + 2) = 68 * Kc + 68 + 136 * (m * Kc) + 140 * m :=
      by ring
    have h2 : (m : ℝ) ≤ m * X := by nlinarith
    rw [e3]; nlinarith
  have hT0r : (T₀ : ℝ) ≤ 4114 * m * X := by
    have : (T₀ : ℝ) = 2 + 2 * ((Lf + 2 * m * Rep : ℕ) : ℝ) + 4 * Δ := by rw [hT₀]; push_cast; ring
    rw [this]
    have e : (4114 : ℝ) * m * X = 2 * (2044 * m * X) + 26 * (m * X) := by ring
    nlinarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = m / 1000 := ⟨_, rfl⟩
  have hℓm : ℓ ≤ m := by rw [hℓ]; exact Nat.div_le_self _ _
  have hℓ32 : 32 * ℓ ≤ m := by rw [hℓ]; omega
  have hℓ16 : 16 < ℓ := by rw [hℓ]; omega
  have hℓr : (m : ℝ) / 1000 - 1 ≤ ℓ := by
    have : m < ℓ * 1000 + 1000 := by rw [hℓ]; omega
    have : (m : ℝ) < ℓ * 1000 + 1000 := by exact_mod_cast this
    linarith
  set B : Finset (Fin m) := (range ℓ).attachFin (fun k hk => lt_of_lt_of_le (mem_range.mp hk) hℓm)
    with hBdef
  have hB : B.card = ℓ := by rw [hBdef, card_attachFin, card_range]
  have hBc : (Bᶜ).card = m - ℓ := by rw [card_compl, hB, Fintype.card_fin]
  obtain ⟨t, ht1, ht8, ht4, hXt, hZ, htl⟩ := tpow_facts (ℓ := ℓ) hX0.le Hm2 HX4 hℓ32
  have hsplit : (2 : ℝ) ^ (m - ℓ) * 2 ^ ℓ = t ^ 8 := by rw [← pow_add, Nat.sub_add_cancel hℓm, ht8]
  obtain ⟨hr17, hr24, hr25⟩ := room_num ht1 hmr ht4 hXt (Nat.cast_nonneg _) hZ (Nat.cast_nonneg _) hT'
    hT0r hsplit htl (by positivity)
  -- the γ, `Mb`
  set γ : ℝ := δ / 4 with hγdef
  have hγ0 : 0 < γ := by positivity
  have hγd : 29 ≤ γ * d := by rw [hγdef]; linarith
  have hγ4 : γ ≤ 1 / 4 := by rw [hγdef]; linarith
  set Y : ℝ := (2 : ℝ) ^ ((1 - γ) * d) with hYdef
  obtain ⟨Mb, hMb⟩ : ∃ Mb : ℕ, Mb = ⌊Y⌋₊ := ⟨_, rfl⟩
  have hY0 : 0 < Y := by positivity
  have hMbY : (Mb : ℝ) ≤ Y := by rw [hMb]; exact Nat.floor_le hY0.le
  have hMbY' : Y - 1 ≤ Mb := by
    have := Nat.lt_floor_add_one Y; rw [← hMb] at this; linarith
  have hd2r : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hexp : 1 ≤ (1 - γ) * d := by
    have : (3 / 4 : ℝ) * 2 ≤ (1 - γ) * d := mul_le_mul (by linarith) hd2r (by norm_num) (by linarith)
    linarith
  have hY2 : 2 ≤ Y := by
    rw [hYdef]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ 2 ^ ((1 - γ) * d) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hYlow : (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) * (2 : ℝ) ^ (δ * n / 4) ≤ Y * 2 ^ m := by
    rw [← Real.rpow_add (by norm_num), hYdef, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : δ * d ≤ δ * n := mul_le_mul_of_nonneg_left hdn hδ0.le
    rw [hγdef]; nlinarith
  have hsqrtd : √(d : ℝ) ≤ √(n : ℝ) := Real.sqrt_le_sqrt hdn
  have hsqd0 : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have har : (a : ℝ) ≤ u * 2 ^ m := by
    have : ((a : ℕ) : ℝ) ≤ ((u * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast ha
    push_cast at this; exact this
  refine ⟨γ, 2 * d * u, Mb, Kc, ℓ, Δ, Lf, Rep, T₀, B, rfl, ?_, by omega, by omega, ?_, ?_, by linarith,
    hγ0, ha₀0, ha₀1, ?_, ?_, ?_, ?_, ?_, hLf, hRep, hT₀, ?_, le_rfl, by rw [hΔ]; omega, by linarith,
    by rw [hB], by rw [hB]; exact hℓ16, ?_, ?_, ?_⟩
  · -- the pairs bound
    intro p hp
    rw [mul_assoc β, h2dm] at hp ⊢
    exact pairs_num hu har (by positivity) hE0 Hβ' h2n hp
  · -- `|U| + 2 ≤ 2^d`
    have h1 : (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) ≤ (2 : ℝ) ^ ((d : ℝ) - 1) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num); linarith
    have h2 : (2 : ℝ) ^ ((d : ℝ) - 1) = 2 ^ d / 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
    have h3 : (4 : ℝ) ≤ 2 ^ d := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd2
    have : (u : ℝ) + 2 ≤ 2 ^ d := by linarith
    exact_mod_cast this
  · -- `28 ≤ a₀ d`
    have h1 : 28 * X ≤ d := by linarith
    have h2 : a₀ * (28 * X) ≤ a₀ * d := mul_le_mul_of_nonneg_left h1 ha₀0.le
    linarith
  · -- `log₂ Mb ≤ (1-γ) d`
    rcases Nat.eq_zero_or_pos Mb with h0 | hpos
    · rw [h0]; simp; linarith
    · calc Real.logb 2 Mb ≤ Real.logb 2 Y :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) hMbY
        _ = (1 - γ) * d := by rw [hYdef, Real.logb_rpow (by norm_num) (by norm_num)]
  · -- `28 sc + 2 d |U| ≤ γ d sc`
    push_cast
    have h0 : (0 : ℝ) ≤ d * u := by positivity
    have : 29 * (2 * ((d : ℝ) * u)) ≤ γ * d * (2 * (d * u)) := mul_le_mul_of_nonneg_right hγd (by positivity)
    have e : γ * d * (2 * d * u) = γ * d * (2 * ((d : ℝ) * u)) := by ring
    rw [e]; linarith
  · -- `2 ≤ Kc a₀`
    have : 8 * X * a₀ ≤ Kc * a₀ := mul_le_mul_of_nonneg_right hKc1 ha₀0.le
    linarith
  · -- `2 ≤ Kc γ`
    have : 8 * X * γ ≤ Kc * γ := mul_le_mul_of_nonneg_right hKc1 hγ0.le
    have e : 8 * X * γ = 2 * (X * δ) := by rw [hγdef]; ring
    linarith
  · -- `r13`
    push_cast
    exact r13_num hu har hD1 hE0 hMbY' hY2 hYlow H13 hsqrtd hsqd0 (by linarith)
  · -- `r17`
    have : ((64 * (16 * (Lf + 2 * m * Rep) * (hball (fun _ : Fin m => false) ℓ).card + 4) : ℕ) : ℝ) ≤
        ((2 ^ m : ℕ) : ℝ) := by
      push_cast; push_cast at hr17; rw [ht8] at hr17; linarith
    exact_mod_cast this
  · -- `r23`
    rw [hBc, hB]
    exact r23_num hC hX hmr Hm1 HCX hℓr hT0r
  · -- `r24`
    have : ((T₀ + 4 : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by push_cast; rw [← ht8]; exact hr24
    exact_mod_cast this
  · -- `r25`
    rw [hBc]
    have : ((2 * T₀ : ℕ) : ℝ) < ((2 ^ (m - ℓ) : ℕ) : ℝ) := by push_cast; exact hr25
    exact_mod_cast this

end X1362
