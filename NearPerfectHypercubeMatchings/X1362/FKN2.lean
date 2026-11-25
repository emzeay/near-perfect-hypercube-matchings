import X1362.FKN1

/-!
# Near-minimal cuts are near coordinate halves (FKN type), part 2

The sixth moment of the degree-one part from Bonami–Beckner
(`E g⁶ ≤ 125 (E g²)³`), and the stability statement: a `±1` function with
mean at most `ε` and total influence at most `1 + ε` agrees with a signed
coordinate character outside a fraction `25 ε^{1/4}` of the labels.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

lemma fhat_const_mul (c : ℝ) (f : Cube d → ℝ) (I : Finset (Fin d)) :
    fhat (fun x => c * f x) I = c * fhat f I := by
  unfold fhat
  rw [show (fun x => c * f x * walsh I x) = fun x => c * (f x * walsh I x) by funext x; ring,
    expect_const_mul]

lemma noise_deg1 (ρ : ℝ) (f : Cube d → ℝ) : noise ρ (deg1 f) = fun x => ρ * deg1 f x := by
  apply eq_of_fhat_eq; intro I
  rw [fhat_noise, fhat_const_mul, fhat_deg1']
  split_ifs with h
  · rw [h, pow_one]
  · ring

lemma lpn_const_mul {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) (h : Cube d → ℝ) :
    lpn p (fun x => c * h x) = c * lpn p h := by
  unfold lpn
  have : (fun x => |c * h x| ^ p) = fun x => c ^ p * |h x| ^ p := by
    funext x; rw [abs_mul, abs_of_nonneg hc, mul_rpow hc (abs_nonneg _)]
  rw [this, expect_const_mul, mul_rpow (by positivity) (expect_nonneg fun x => by positivity),
    ← rpow_mul hc, mul_one_div_cancel hp.ne', rpow_one]

/-- **The sixth moment of a linear form.** -/
theorem expect_deg1_six (hBB : BonamiBeckner) (f : Cube d → ℝ) :
    expect (fun x => deg1 f x ^ 6) ≤ 125 * (∑ i, fhat f {i} ^ 2) ^ 3 := by
  set ρ : ℝ := 1 / √5
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ5 : ρ ^ 2 = 1 / 5 := by simp only [ρ]; rw [div_pow, sq_sqrt (by norm_num)]; norm_num
  have hbb := hBB d 2 6 ρ (by norm_num) (by norm_num) hρ0 (by rw [hρ5]; norm_num) (deg1 f)
  rw [noise_deg1, lpn_const_mul (by norm_num) hρ0, lpn_two, expect_deg1_sq] at hbb
  set W := ∑ i, fhat f {i} ^ 2
  have hW : 0 ≤ W := sum_nonneg fun i _ => sq_nonneg _
  set E6 := expect (fun x => |deg1 f x| ^ (6 : ℝ))
  have hE6 : 0 ≤ E6 := expect_nonneg fun x => by positivity
  have heq : expect (fun x => deg1 f x ^ 6) = E6 := by
    congr 1; funext x
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  rw [heq]
  -- `ρ E6^{1/6} ≤ √W`
  have h1 : E6 ^ (1 / (6 : ℝ)) ≤ √5 * √W := by
    have : ρ * √5 = 1 := by simp only [ρ]; field_simp
    calc E6 ^ (1 / (6 : ℝ)) = √5 * (ρ * E6 ^ (1 / (6 : ℝ))) := by
          rw [← mul_assoc, mul_comm √5 ρ, this, one_mul]
      _ ≤ √5 * √W := mul_le_mul_of_nonneg_left hbb (by positivity)
  have h2 : E6 = (E6 ^ (1 / (6 : ℝ))) ^ 6 := by
    rw [show (1 / (6 : ℝ)) = ((6 : ℕ) : ℝ)⁻¹ by norm_num, rpow_inv_natCast_pow hE6 (by norm_num)]
  rw [h2]
  calc (E6 ^ (1 / (6 : ℝ))) ^ 6 ≤ (√5 * √W) ^ 6 :=
        pow_le_pow_left₀ (by positivity) h1 6
    _ = 125 * W ^ 3 := by
        rw [mul_pow]
        have a : (√5) ^ 6 = 125 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt (by norm_num)]; norm_num
        have b : (√W) ^ 6 = W ^ 3 := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt hW]
        rw [a, b]

/-- Cauchy–Schwarz for `expect`. -/
lemma expect_mul_le (u v : Cube d → ℝ) :
    expect (fun x => u x * v x) ≤ √(expect fun x => u x * u x) * √(expect fun x => v x * v x) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ u v
  have key : (expect fun x => u x * v x) ^ 2 ≤
      (expect fun x => u x * u x) * (expect fun x => v x * v x) := by
    unfold expect
    rw [div_pow, div_mul_div_comm, show ((2 : ℝ) ^ d) ^ 2 = 2 ^ d * 2 ^ d by ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [pow_two] using hcs
  rw [← sqrt_mul (expect_nonneg fun x => mul_self_nonneg _)]
  by_cases h : expect (fun x => u x * v x) ≤ 0
  · exact h.trans (sqrt_nonneg _)
  · exact (Real.le_sqrt' (lt_of_not_ge h)).mpr key

lemma sum_sq_fhat_eq_one (f : Cube d → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) :
    ∑ I, fhat f I ^ 2 = 1 := by
  have h := parseval f f
  have : (fun x => f x * f x) = fun _ => (1 : ℝ) := by
    funext x; rcases hf x with h | h <;> rw [h] <;> norm_num
  rw [this, expect_const'] at h
  rw [h]; apply sum_congr rfl; intro I _; ring

lemma sum_card_one_fhat (f : Cube d → ℝ) :
    ∑ J ∈ univ.filter (fun J : Finset (Fin d) => J.card = 1), fhat f J ^ 2 = ∑ i, fhat f {i} ^ 2 := by
  symm
  apply sum_bij (fun i _ => ({i} : Finset (Fin d)))
  · intro i _; exact mem_filter.mpr ⟨mem_univ _, card_singleton i⟩
  · intro i _ j _ h; exact singleton_injective h
  · intro J hJ; obtain ⟨i, rfl⟩ := card_eq_one.mp (mem_filter.mp hJ).2; exact ⟨i, mem_univ _, rfl⟩
  · intro i _; rfl

set_option maxHeartbeats 1000000 in
/-- **FKN-type stability.** -/
theorem fkn (hBB : BonamiBeckner) (f : Cube d → ℝ) (hf : ∀ x, f x = 1 ∨ f x = -1) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 10) (hmean : |expect f| ≤ ε)
    (hinf : ∑ I, (I.card : ℝ) * fhat f I ^ 2 ≤ 1 + ε) :
    ∃ i : Fin d, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      expect (fun x => if f x = s * sgn (x i) then (0 : ℝ) else 1) ≤ 25 * ε ^ ((1 : ℝ) / 4) := by
  classical
  set a : Fin d → ℝ := fun i => fhat f {i}
  set W1 := ∑ i, a i ^ 2
  have hW1c : W1 = ∑ J ∈ univ.filter (fun J : Finset (Fin d) => J.card = 1), fhat f J ^ 2 :=
    (sum_card_one_fhat f).symm
  have hpars := sum_sq_fhat_eq_one f hf
  have hW0 : fhat f ∅ ^ 2 ≤ ε ^ 2 := by
    rw [fhat_empty, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmean 2
  -- level split
  have hW0' : ∑ I ∈ univ.filter (fun I : Finset (Fin d) => I.card = 0), fhat f I ^ 2 = fhat f ∅ ^ 2 := by
    rw [show univ.filter (fun I : Finset (Fin d) => I.card = 0) = {∅} by ext I; simp]
    simp
  have hpt : ∀ I : Finset (Fin d), 2 * fhat f I ^ 2 - (if I.card = 1 then fhat f I ^ 2 else 0) -
      2 * (if I.card = 0 then fhat f I ^ 2 else 0) ≤ (I.card : ℝ) * fhat f I ^ 2 := by
    intro I
    have hc := sq_nonneg (fhat f I)
    by_cases h0 : I.card = 0
    · rw [if_neg (by omega), if_pos h0, h0]; simp
    · by_cases h1 : I.card = 1
      · rw [if_pos h1, if_neg h0, h1]; simp; linarith
      · rw [if_neg h1, if_neg h0]
        have : (2 : ℝ) ≤ I.card := by exact_mod_cast (show 2 ≤ I.card by omega)
        nlinarith
  have hinf' : 2 - W1 - 2 * fhat f ∅ ^ 2 ≤ 1 + ε := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum fun I _ => hpt I).trans hinf)
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hpars, ← sum_filter, ← sum_filter,
      hW0', ← hW1c]
    ring
  have hW1hi : W1 ≤ 1 := by
    rw [hW1c, ← hpars]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun I _ _ => sq_nonneg _
  have hW1lo : 1 - 3 * ε ≤ W1 := by nlinarith
  -- the degree-one part
  set g := deg1 f
  have hEg2 : expect (fun x => g x * g x) = W1 := expect_deg1_sq f
  have hEfg : expect (fun x => (f x - g x) * (f x - g x)) ≤ 3 * ε := by
    rw [expect_sub_deg1_sq]
    have : ∑ J ∈ univ.filter (fun J : Finset (Fin d) => J.card ≠ 1), fhat f J ^ 2 = 1 - W1 := by
      have h := sum_filter_add_sum_filter_not univ (fun J : Finset (Fin d) => J.card ≠ 1)
        (fun J => fhat f J ^ 2)
      simp only [not_not] at h
      rw [hpars, ← hW1c] at h
      linarith
    rw [this]; linarith
  have hf2 : ∀ x, f x * f x = 1 := fun x => by rcases hf x with h | h <;> rw [h] <;> norm_num
  -- `Y = |g² - 1|`
  set Y : Cube d → ℝ := fun x => |g x * g x - 1|
  have hY0 : ∀ x, 0 ≤ Y x := fun x => abs_nonneg _
  have hEY : expect Y ≤ 2 * √(3 * ε) := by
    have hYe : Y = fun x => |f x - g x| * |f x + g x| := by
      funext x; simp only [Y]; rw [← abs_mul]
      have := hf2 x
      rw [show g x * g x - 1 = -((f x - g x) * (f x + g x)) by linear_combination this, abs_neg]
    rw [hYe]
    refine (expect_mul_le _ _).trans ?_
    have e1 : (fun x => |f x - g x| * |f x - g x|) = fun x => (f x - g x) * (f x - g x) := by
      funext x; rw [← abs_mul, abs_mul_self]
    have e2 : expect (fun x => |f x + g x| * |f x + g x|) ≤ 4 := by
      have : ∀ x, |f x + g x| * |f x + g x| ≤ 2 * (f x * f x) + 2 * (g x * g x) := by
        intro x; rw [← abs_mul, abs_mul_self]; nlinarith [sq_nonneg (f x - g x)]
      refine (expect_mono' this).trans ?_
      rw [expect_add', expect_const_mul, expect_const_mul, hEg2]
      simp_rw [hf2]; rw [expect_const']; linarith
    rw [e1]
    calc √(expect fun x => (f x - g x) * (f x - g x)) * √(expect fun x => |f x + g x| * |f x + g x|)
        ≤ √(3 * ε) * √4 := mul_le_mul (sqrt_le_sqrt hEfg) (sqrt_le_sqrt e2) (sqrt_nonneg _)
          (sqrt_nonneg _)
      _ = 2 * √(3 * ε) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]; ring
  have hEY3 : expect (fun x => Y x * Y x * Y x) ≤ 504 := by
    have h6 := expect_deg1_six hBB f
    have hW3 : W1 ^ 3 ≤ 1 := pow_le_one₀ (sum_nonneg fun i _ => sq_nonneg _) hW1hi
    have hpt : ∀ x, Y x * Y x * Y x ≤ 4 * deg1 f x ^ 6 + 4 := by
      intro x
      have hy : Y x ≤ g x * g x + 1 := by
        simp only [Y]; rw [abs_le]; constructor <;> nlinarith [mul_self_nonneg (g x)]
      have hg0 : 0 ≤ g x * g x := mul_self_nonneg _
      calc Y x * Y x * Y x ≤ (g x * g x + 1) * (g x * g x + 1) * (g x * g x + 1) := by
            have := hY0 x
            apply mul_le_mul (mul_le_mul hy hy this (by positivity)) hy this (by positivity)
        _ ≤ 4 * deg1 f x ^ 6 + 4 := by
            show _ ≤ 4 * g x ^ 6 + 4
            nlinarith [mul_nonneg hg0 (sq_nonneg (g x * g x - 1))]
    refine (expect_mono' hpt).trans ?_
    rw [expect_add', expect_const_mul, expect_const']
    have : 125 * W1 ^ 3 ≤ 125 := by linarith
    linarith
  have hEY2 : expect (fun x => Y x * Y x) ≤ √(expect Y) * √504 := by
    have hcs := expect_mul_le (fun x => √(Y x)) (fun x => √(Y x) * Y x)
    have e1 : (fun x => √(Y x) * (√(Y x) * Y x)) = fun x => Y x * Y x := by
      funext x; rw [← mul_assoc, mul_self_sqrt (hY0 x)]
    have e2 : (fun x => √(Y x) * √(Y x)) = Y := by funext x; rw [mul_self_sqrt (hY0 x)]
    have e3 : (fun x => √(Y x) * Y x * (√(Y x) * Y x)) = fun x => Y x * Y x * Y x := by
      funext x
      rw [show √(Y x) * Y x * (√(Y x) * Y x) = (√(Y x) * √(Y x)) * Y x * Y x by ring,
        mul_self_sqrt (hY0 x)]
    rw [e1, e2, e3] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hEY3) (sqrt_nonneg _))
  -- the fourth moment
  have hY2 : expect (fun x => Y x * Y x) = 3 * W1 ^ 2 - 2 * ∑ i, a i ^ 4 - 2 * W1 + 1 := by
    have : (fun x => Y x * Y x) = fun x => (g x * g x) * (g x * g x) + (-2) * (g x * g x) + 1 := by
      funext x; simp only [Y]; rw [abs_mul_abs_self]; ring
    rw [this, expect_add', expect_add', expect_const_mul, expect_const', hEg2]
    show expect (fun x => (deg1 f x * deg1 f x) * (deg1 f x * deg1 f x)) + -2 * W1 + 1 = _
    rw [expect_deg1_four]; ring
  -- a large coefficient
  have hne : (univ : Finset (Fin d)).Nonempty := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; exfalso
      have : W1 = 0 := by simp [W1]
      linarith
    · exact ⟨⟨0, h⟩, mem_univ _⟩
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => a i ^ 2) hne
  have h4 : ∑ j, a j ^ 4 ≤ a i ^ 2 := by
    calc ∑ j, a j ^ 4 ≤ ∑ j, a i ^ 2 * a j ^ 2 := by
          apply sum_le_sum; intro j _
          rw [show a j ^ 4 = a j ^ 2 * a j ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (hi j (mem_univ j)) (sq_nonneg _)
      _ = a i ^ 2 * W1 := by rw [← mul_sum]
      _ ≤ a i ^ 2 := by nlinarith [sq_nonneg (a i)]
  have hai1 : a i ^ 2 ≤ 1 := (single_le_sum (fun j _ => sq_nonneg (a j)) (mem_univ i)).trans hW1hi
  have habs : a i ^ 2 ≤ |a i| := by
    have h0 := abs_nonneg (a i)
    have : |a i| ≤ 1 := by nlinarith [sq_abs (a i)]
    rw [← sq_abs]; nlinarith
  -- the sign
  set s : ℝ := if 0 ≤ a i then 1 else -1
  have hs : s = 1 ∨ s = -1 := by simp only [s]; split_ifs <;> simp
  have hsa : s * a i = |a i| := by
    simp only [s]; split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  refine ⟨i, s, hs, ?_⟩
  have hind : (fun x => if f x = s * sgn (x i) then (0 : ℝ) else 1) =
      fun x => (1 / 4) * (f x * f x) + (-(1 / 2) * s) * (f x * walsh {i} x) + (1 / 4) * (s * s) := by
    funext x
    rw [walsh_singleton]
    rcases hf x with h1 | h1 <;> rcases hs with h2 | h2 <;> cases hx : x i <;>
      simp [h1, h2, hx, sgn] <;> norm_num
  rw [hind, expect_add', expect_add', expect_const_mul, expect_const_mul, expect_const']
  simp_rw [hf2]
  rw [expect_const']
  have hfa : expect (fun x => f x * walsh {i} x) = a i := rfl
  rw [hfa]
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  -- numerics
  set t : ℝ := ε ^ ((1 : ℝ) / 4)
  have ht0 : 0 ≤ t := rpow_nonneg hε0 _
  have ht4 : t ^ 4 = ε := by
    simp only [t]; rw [← rpow_natCast, ← rpow_mul hε0]; norm_num
  have ht1 : t ≤ 1 := rpow_le_one hε0 (by linarith) (by norm_num)
  have hεt : ε ≤ t := by
    rw [← ht4]
    have := pow_le_one₀ ht0 ht1 (n := 3)
    calc t ^ 4 = t * t ^ 3 := by ring
      _ ≤ t * 1 := mul_le_mul_of_nonneg_left this ht0
      _ = t := mul_one t
  have hsq : √(3 * ε) = √3 * t ^ 2 := by
    rw [sqrt_mul (by norm_num), ← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring, sqrt_sq (by positivity)]
  have hEYt : √(expect Y) ≤ t * √(2 * √3) := by
    have : expect Y ≤ (t * √(2 * √3)) ^ 2 := by
      rw [mul_pow, sq_sqrt (by positivity)]
      calc expect Y ≤ 2 * √(3 * ε) := hEY
        _ = t ^ 2 * (2 * √3) := by rw [hsq]; ring
    rw [show t * √(2 * √3) = √((t * √(2 * √3)) ^ 2) by rw [sqrt_sq (by positivity)]]
    exact sqrt_le_sqrt this
  have hnum : √(2 * √3) * √504 ≤ 42 := by
    rw [← sqrt_mul (by positivity)]
    rw [show (42 : ℝ) = √(42 ^ 2) by rw [sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    have : √3 ≤ 7 / 4 := by
      rw [show (7 / 4 : ℝ) = √((7 / 4) ^ 2) by rw [sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by norm_num)
    nlinarith
  have hYt : expect (fun x => Y x * Y x) ≤ 42 * t := by
    refine hEY2.trans ?_
    calc √(expect Y) * √504 ≤ t * √(2 * √3) * √504 :=
          mul_le_mul_of_nonneg_right hEYt (sqrt_nonneg _)
      _ = t * (√(2 * √3) * √504) := by ring
      _ ≤ t * 42 := mul_le_mul_of_nonneg_left hnum ht0
      _ = 42 * t := by ring
  have hW : 3 * W1 ^ 2 - 2 * W1 + 1 ≥ 2 - 12 * ε := by
    have h1 : (3 * W1 + 1) * (W1 - 1) ≥ 4 * (W1 - 1) :=
      mul_le_mul_of_nonpos_right (by linarith) (by linarith)
    nlinarith
  have hsum4 : 2 * ∑ j, a j ^ 4 = 3 * W1 ^ 2 - 2 * W1 + 1 - expect (fun x => Y x * Y x) := by
    linarith [hY2]
  have hai : 1 - 6 * ε - 21 * t ≤ |a i| := by linarith
  have hgoal : 1 / 4 * 1 + -(1 / 2) * s * a i + 1 / 4 * (s * s) = 1 / 2 - |a i| / 2 := by
    rw [hss, ← hsa]; ring
  rw [hgoal]
  linarith

end X1362
