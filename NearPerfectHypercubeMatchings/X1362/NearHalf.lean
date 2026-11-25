import X1362.ExtendChart

/-!
# Near-minimal cuts are near coordinate halves

`X1362-proof.md` l. 3268–3297. If a cut `S` of `Q_N` has at most
`(1 + κ) min(|S|, 2^N - |S|)` boundary edges, then by the cube edge bound
it is nearly half the cube, and by FKN it differs from a coordinate half
`{x_i = c}` on at most `25 κ^{1/4} 2^N` labels.
-/

namespace X1362

open Finset Real

variable {N : ℕ}

open Classical in
lemma outDeg_eq_sum (S : Finset (Cube N)) :
    (outDeg S : ℝ) = ∑ x, ∑ i ∈ univ.filter (fun i : Fin N => x ∈ S ∧ flip i x ∉ S), (1 : ℝ) := by
  unfold outDeg
  push_cast
  rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
  rw [sum_eq_zero (s := univ.filter fun x => ¬ x ∈ S) (fun x hx => by
    rw [sum_eq_zero]; intro i hi; exact absurd (mem_filter.mp hi).2.1 (mem_filter.mp hx).2)]
  rw [add_zero, filter_mem_eq_inter, univ_inter]
  apply sum_congr rfl; intro x hx
  rw [sum_const, nsmul_eq_mul, mul_one]
  congr 2; ext i; simp [hx]

open Classical in
lemma outDeg_compl (S : Finset (Cube N)) : outDeg Sᶜ = outDeg S := by
  have h1 := outDeg_eq_sum Sᶜ
  have h2 := outDeg_eq_sum S
  have h3 := sum_flip_reindex (fun x i => x ∈ S ∧ flip i x ∉ S) (fun _ _ => (1 : ℝ))
  have : (outDeg Sᶜ : ℝ) = outDeg S := by
    rw [h1, h2, h3]
    apply sum_congr rfl; intro x _
    apply sum_congr _ (fun _ _ => rfl)
    ext i; simp [flip_flip, and_comm]
  exact_mod_cast this

open Classical in
/-- The `±1` indicator of a cut. -/
noncomputable def sgnS (S : Finset (Cube N)) (x : Cube N) : ℝ := if x ∈ S then 1 else -1

lemma noise_one (f : Cube N → ℝ) : noise 1 f = f :=
  eq_of_fhat_eq fun I => by rw [fhat_noise, one_pow, one_mul]

open Classical in
/-- **Total influence of a cut.** -/
lemma infl_sgnS (S : Finset (Cube N)) :
    ∑ I : Finset (Fin N), (I.card : ℝ) * fhat (sgnS S) I ^ 2 = 2 * outDeg S / 2 ^ N := by
  have h := sum_cderiv_noise 1 (sgnS S)
  rw [noise_one] at h
  simp only [one_pow, mul_one] at h
  rw [← h]
  have hpt : ∀ (i : Fin N) (x : Cube N), cderiv i (sgnS S) x * cderiv i (sgnS S) x =
      (if x ∈ S ∧ flip i x ∉ S then 1 else 0) + (if x ∉ S ∧ flip i x ∈ S then 1 else 0) := by
    intro i x
    unfold cderiv sgnS
    by_cases h1 : x ∈ S <;> by_cases h2 : flip i x ∈ S <;> simp [h1, h2] <;> norm_num
  simp_rw [hpt]
  unfold expect
  rw [← sum_div]
  congr 1
  rw [sum_comm]
  simp_rw [sum_add_distrib]
  rw [show (2 : ℝ) * outDeg S = outDeg S + outDeg Sᶜ by rw [outDeg_compl]; ring]
  rw [outDeg_eq_sum, outDeg_eq_sum]
  simp only [sum_boole, mul_one, mem_compl, sum_const, nsmul_eq_mul]
  congr 1
  apply sum_congr rfl; intro x _
  congr 2; ext i; simp

lemma card_univ_cube : (univ : Finset (Cube N)).card = 2 ^ N := by
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- A set with near-minimal boundary for its size is nearly half the cube. -/
lemma half_of_bdry {S : Finset (Cube N)} (hS1 : 1 ≤ S.card) {κ : ℝ}
    (hB : (outDeg S : ℝ) ≤ (1 + κ) * S.card) : (2 : ℝ) ^ ((N : ℝ) - 1 - κ) ≤ S.card := by
  have h := outDeg_ge S
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hS1
  have h1 : (N : ℝ) - logb 2 S.card ≤ 1 + κ := by
    have : (S.card : ℝ) * (N - logb 2 S.card) ≤ S.card * (1 + κ) := by linarith
    exact le_of_mul_le_mul_left this hpos
  have h2 : (N : ℝ) - 1 - κ ≤ logb 2 S.card := by linarith
  calc (2 : ℝ) ^ ((N : ℝ) - 1 - κ) ≤ 2 ^ (logb 2 S.card) := rpow_le_rpow_of_exponent_le (by norm_num) h2
    _ = S.card := rpow_logb (by norm_num) (by norm_num) hpos

open Classical in
/-- **Near-minimal cuts are near coordinate halves.** -/
theorem near_half (hBB : BonamiBeckner) (S : Finset (Cube N)) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ1 : κ ≤ 1 / 10) (hu1 : 1 ≤ min S.card (2 ^ N - S.card))
    (hB : (outDeg S : ℝ) ≤ (1 + κ) * (min S.card (2 ^ N - S.card) : ℕ)) :
    ∃ i : Fin N, ∃ c : Bool,
      ((univ.filter fun x : Cube N => (x ∈ S) ≠ (x i = c)).card : ℝ) ≤ 25 * κ ^ ((1 : ℝ) / 4) * 2 ^ N := by
  set u := min S.card (2 ^ N - S.card)
  have hSle : S.card ≤ 2 ^ N := by rw [← card_univ_cube]; exact card_le_univ S
  have hcS : (Sᶜ).card = 2 ^ N - S.card := by rw [card_compl, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  -- the smaller side is nearly half
  have hu : (2 : ℝ) ^ ((N : ℝ) - 1 - κ) ≤ u := by
    rcases le_total S.card (2 ^ N - S.card) with h | h
    · have hu' : u = S.card := min_eq_left h
      rw [hu'] at hB hu1 ⊢
      exact half_of_bdry hu1 hB
    · have hu' : u = 2 ^ N - S.card := min_eq_right h
      rw [hu'] at hB hu1 ⊢
      rw [← hcS] at hB hu1 ⊢
      rw [← outDeg_compl] at hB
      exact half_of_bdry hu1 hB
  have hu2 : (2 * u : ℝ) ≤ 2 ^ N := by
    have : 2 * u ≤ 2 ^ N := by
      rcases le_total S.card (2 ^ N - S.card) with h | h
      · have : u = S.card := min_eq_left h
        omega
      · have : u = 2 ^ N - S.card := min_eq_right h
        omega
    exact_mod_cast this
  -- the mean
  have hκpow : 1 - (2 : ℝ) ^ (-κ) ≤ κ := by
    have h1 : (2 : ℝ) ^ (-κ) = exp (-κ * log 2) := by
      rw [rpow_def_of_pos (by norm_num)]; ring_nf
    have h2 := add_one_le_exp (-κ * log 2)
    have h3 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h4 : 0 ≤ log 2 := log_nonneg (by norm_num)
    rw [h1]; nlinarith
  have hmean : |expect (sgnS S)| ≤ κ := by
    have he : expect (sgnS S) = (2 * S.card - 2 ^ N) / 2 ^ N := by
      unfold expect sgnS
      rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have : (univ.filter fun x : Cube N => ¬ x ∈ S).card = 2 ^ N - S.card := by
        rw [filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ_cube, filter_mem_eq_inter,
          univ_inter]
      rw [this, filter_mem_eq_inter, univ_inter, Nat.cast_sub hSle]; push_cast; ring
    rw [he, abs_div, abs_of_pos h2N, div_le_iff₀ h2N]
    have hu3 : (2 : ℝ) ^ (N : ℝ) * 2 ^ (-κ) ≤ 2 * u := by
      have : (2 : ℝ) ^ ((N : ℝ) - 1 - κ) * 2 = 2 ^ (N : ℝ) * 2 ^ (-κ) := by
        rw [show (N : ℝ) - 1 - κ = (N : ℝ) + -κ + -1 by ring, rpow_add (by norm_num),
          rpow_add (by norm_num), rpow_neg_one]
        field_simp
      linarith
    rw [rpow_natCast] at hu3
    have hSu : |2 * (S.card : ℝ) - 2 ^ N| = 2 ^ N - 2 * u := by
      rcases le_total S.card (2 ^ N - S.card) with h | h
      · have : (u : ℝ) = S.card := by simp only [u, min_eq_left h]
        rw [this, abs_of_nonpos (by
          have : 2 * S.card ≤ 2 ^ N := by omega
          have : (2 * S.card : ℝ) ≤ 2 ^ N := by exact_mod_cast this
          linarith)]; ring
      · have : (u : ℝ) = 2 ^ N - S.card := by
          simp only [u, min_eq_right h]; rw [Nat.cast_sub hSle]; push_cast; ring
        rw [this, abs_of_nonneg (by
          have : 2 ^ N ≤ 2 * S.card := by omega
          have : (2 ^ N : ℝ) ≤ 2 * S.card := by exact_mod_cast this
          linarith)]; ring
    rw [hSu]
    nlinarith
  -- the influence
  have hinf : ∑ I : Finset (Fin N), (I.card : ℝ) * fhat (sgnS S) I ^ 2 ≤ 1 + κ := by
    rw [infl_sgnS, div_le_iff₀ h2N]
    have : (outDeg S : ℝ) ≤ (1 + κ) * u := hB
    nlinarith
  have hf : ∀ x, sgnS S x = 1 ∨ sgnS S x = -1 := fun x => by unfold sgnS; split_ifs <;> simp
  obtain ⟨i, s', hs', hE⟩ := fkn hBB (sgnS S) hf hκ0 hκ1 hmean hinf
  refine ⟨i, decide (s' = -1), ?_⟩
  have hcount : (univ.filter fun x : Cube N => (x ∈ S) ≠ (x i = decide (s' = -1))) =
      univ.filter fun x : Cube N => ¬ sgnS S x = s' * sgn (x i) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, sgnS, sgn]
    rcases hs' with rfl | rfl <;> by_cases hx : x ∈ S <;> cases hxi : x i <;> simp [hx, hxi] <;> norm_num
  rw [hcount]
  have hexp : expect (fun x => if sgnS S x = s' * sgn (x i) then (0 : ℝ) else 1) =
      ((univ.filter fun x : Cube N => ¬ sgnS S x = s' * sgn (x i)).card : ℝ) / 2 ^ N := by
    unfold expect
    rw [sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul, mul_one]
  rw [hexp, div_le_iff₀ h2N] at hE
  exact hE

end X1362
