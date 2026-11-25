import X1362.PacketChoice3

/-!
# A common tag

`packet-transport.md` l. 155–176. Correlations are `ρ_j = 1 - 2j/5`,
`j = 1, …, 4`, so `|ρ_j| ≤ 3/5`. Bonami–Beckner from `L^{34/25}` to `L²`
gives `‖T_{ρ_j} f‖₂² ≤ ν^{25/17}` for `0 ≤ f ≤ 1` with mean `ν`. Squaring the
four-term sum, Markov, and the union bound over the outer axes give a tag at
which every axis has a small blocked fraction.
-/

namespace X1362

open Finset Real

variable {m : ℕ}

/-- The four packet correlations. -/
noncomputable def rhoJ (j : Fin 4) : ℝ := 1 - 2 * ((j : ℕ) + 1) / 5

lemma abs_rhoJ_le (j : Fin 4) : |rhoJ j| ≤ 3 / 5 := by
  fin_cases j <;> norm_num [rhoJ, abs_le]

/-- The noise sum `Σ_j T_{ρ_j} f`. -/
noncomputable def noiseSum (f : Cube m → ℝ) (z : Cube m) : ℝ := ∑ j : Fin 4, noise (rhoJ j) f z

/-- `‖T_ρ f‖₂² = Σ_I ρ^{2|I|} f̂(I)²`. -/
lemma expect_sq_noise (ρ : ℝ) (f : Cube m → ℝ) :
    expect (fun x => noise ρ f x * noise ρ f x) = ∑ I, (ρ ^ I.card) ^ 2 * fhat f I ^ 2 := by
  rw [parseval]; simp_rw [fhat_noise]; apply sum_congr rfl; intro I _; ring

/-- The `L²` norm of the noise depends only on `|ρ|`. -/
lemma expect_sq_noise_abs (ρ : ℝ) (f : Cube m → ℝ) :
    expect (fun x => noise ρ f x * noise ρ f x) =
      expect (fun x => noise |ρ| f x * noise |ρ| f x) := by
  rw [expect_sq_noise, expect_sq_noise]
  apply sum_congr rfl; intro I _
  rw [← pow_mul, ← pow_mul, mul_comm I.card 2, pow_mul, pow_mul, sq_abs]

lemma expect_nonneg {f : Cube m → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ expect f :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

/-- **The `L²` bound** (l. 166–168): for `0 ≤ f ≤ 1` with mean `ν` and
`|ρ| ≤ 3/5`, `‖T_ρ f‖₂² ≤ ν^{25/17}`. -/
theorem noise_sq_le (hBB : BonamiBeckner) {ρ : ℝ} (hρ : |ρ| ≤ 3 / 5) {f : Cube m → ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    expect (fun x => noise ρ f x * noise ρ f x) ≤ expect f ^ ((25 : ℝ) / 17) := by
  rw [expect_sq_noise_abs]
  set p : ℝ := 34 / 25
  have hbb := hBB m p 2 |ρ| (by norm_num [p]) (by norm_num [p]) (abs_nonneg _) (by
    have : |ρ| ^ 2 ≤ (3 / 5) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hρ 2
    norm_num [p] at this ⊢; linarith) f
  rw [lpn_two] at hbb
  -- `‖f‖_p ≤ ν^{1/p}`
  have hlp : lpn p f ≤ expect f ^ (1 / p) := by
    unfold lpn
    apply rpow_le_rpow (expect_nonneg fun x => by positivity) _ (by norm_num [p])
    unfold expect
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum; intro x _
    rw [abs_of_nonneg (h0 x)]
    exact rpow_le_self_of_le_one (h0 x) (h1 x) (by norm_num [p])
  have hE0 : 0 ≤ expect fun x => noise |ρ| f x * noise |ρ| f x :=
    expect_nonneg fun x => mul_self_nonneg _
  have hsq := Real.sq_sqrt hE0
  have hle : √(expect fun x => noise |ρ| f x * noise |ρ| f x) ≤ expect f ^ (1 / p) :=
    hbb.trans hlp
  have hν : 0 ≤ expect f := expect_nonneg h0
  calc expect (fun x => noise |ρ| f x * noise |ρ| f x)
      = √(expect fun x => noise |ρ| f x * noise |ρ| f x) ^ 2 := hsq.symm
    _ ≤ (expect f ^ (1 / p)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
    _ = expect f ^ ((25 : ℝ) / 17) := by
        rw [← rpow_natCast, ← rpow_mul hν]; norm_num [p]

/-- `E[(Σ_j T_{ρ_j} f)²] ≤ 16 ν^{25/17}`. -/
lemma expect_noiseSum_sq (hBB : BonamiBeckner) {f : Cube m → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) :
    expect (fun x => noiseSum f x ^ 2) ≤ 16 * expect f ^ ((25 : ℝ) / 17) := by
  have hpt : ∀ x, noiseSum f x ^ 2 ≤ 4 * ∑ j : Fin 4, noise (rhoJ j) f x * noise (rhoJ j) f x := by
    intro x
    have := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 4 => (1 : ℝ)) (fun j => noise (rhoJ j) f x)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    unfold noiseSum; simp_rw [← sq]; push_cast at this; linarith
  calc expect (fun x => noiseSum f x ^ 2)
      ≤ expect (fun x => 4 * ∑ j : Fin 4, noise (rhoJ j) f x * noise (rhoJ j) f x) := by
        unfold expect; apply div_le_div_of_nonneg_right _ (by positivity)
        exact sum_le_sum fun x _ => hpt x
    _ = 4 * ∑ j : Fin 4, expect (fun x => noise (rhoJ j) f x * noise (rhoJ j) f x) := by
        unfold expect; rw [← mul_sum, sum_comm, ← sum_div, mul_div_assoc]
    _ ≤ 4 * ∑ _j : Fin 4, expect f ^ ((25 : ℝ) / 17) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum fun j _ => noise_sq_le hBB (abs_rhoJ_le j) h0 h1
    _ = 16 * expect f ^ ((25 : ℝ) / 17) := by simp; ring

/-- **A common tag** (l. 155–176): if `Σ_i E f_i ≤ 1`, every `E f_i ≤ η`, and
`16 η^{8/17} < c²`, some tag `z` has `Σ_j T_{ρ_j} f_i(z) ≤ c` for every `i`. -/
theorem exists_common_tag (hBB : BonamiBeckner) {κ : Type*} (I : Finset κ)
    (f : κ → Cube m → ℝ) (h0 : ∀ i x, 0 ≤ f i x) (h1 : ∀ i x, f i x ≤ 1)
    (hsum : ∑ i ∈ I, expect (f i) ≤ 1) {η c : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ i ∈ I, expect (f i) ≤ η) (hc : 0 < c) (hkey : 16 * η ^ ((8 : ℝ) / 17) < c ^ 2) :
    ∃ z, ∀ i ∈ I, noiseSum (f i) z ≤ c := by
  classical
  set W : ℝ := (2 : ℝ) ^ m
  have hW : 0 < W := by positivity
  set bad : κ → Finset (Cube m) := fun i => univ.filter fun z => c < noiseSum (f i) z
  -- Markov on squares
  have hbad : ∀ i ∈ I, ((bad i).card : ℝ) ≤ W * (16 * η ^ ((8 : ℝ) / 17) / c ^ 2) *
      expect (f i) := by
    intro i hi
    have hν := expect_nonneg (h0 i)
    have hE := expect_noiseSum_sq hBB (h0 i) (h1 i)
    have hmono : expect (f i) ^ ((25 : ℝ) / 17) ≤ expect (f i) * η ^ ((8 : ℝ) / 17) := by
      rw [show (25 : ℝ) / 17 = 1 + 8 / 17 by norm_num, rpow_add' hν (by norm_num), rpow_one]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow hν (hη i hi) (by norm_num)) hν
    have hcount : c ^ 2 * (bad i).card ≤ ∑ z, noiseSum (f i) z ^ 2 := by
      calc c ^ 2 * ((bad i).card : ℝ) = ∑ _z ∈ bad i, c ^ 2 := by rw [sum_const]; ring
        _ ≤ ∑ z ∈ bad i, noiseSum (f i) z ^ 2 := by
            apply sum_le_sum; intro z hz
            have := (mem_filter.mp hz).2
            nlinarith
        _ ≤ ∑ z, noiseSum (f i) z ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have hsq : ∑ z, noiseSum (f i) z ^ 2 = W * expect (fun x => noiseSum (f i) x ^ 2) := by
      unfold expect; simp only [W]; field_simp
    rw [hsq] at hcount
    have hc2 : 0 < c ^ 2 := by positivity
    calc ((bad i).card : ℝ) ≤ W * expect (fun x => noiseSum (f i) x ^ 2) / c ^ 2 := by
          rw [le_div_iff₀ hc2]; linarith
      _ ≤ W * (16 * (expect (f i) * η ^ ((8 : ℝ) / 17))) / c ^ 2 := by
          apply div_le_div_of_nonneg_right _ hc2.le
          exact mul_le_mul_of_nonneg_left (hE.trans (by linarith)) hW.le
      _ = W * (16 * η ^ ((8 : ℝ) / 17) / c ^ 2) * expect (f i) := by ring
  -- union bound
  have hunion : ((I.biUnion bad).card : ℝ) < W := by
    have hk : 16 * η ^ ((8 : ℝ) / 17) / c ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]; exact hkey
    have hk0 : 0 ≤ 16 * η ^ ((8 : ℝ) / 17) / c ^ 2 := by positivity
    calc ((I.biUnion bad).card : ℝ) ≤ ∑ i ∈ I, ((bad i).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ i ∈ I, W * (16 * η ^ ((8 : ℝ) / 17) / c ^ 2) * expect (f i) := sum_le_sum hbad
      _ = W * (16 * η ^ ((8 : ℝ) / 17) / c ^ 2) * ∑ i ∈ I, expect (f i) := by rw [mul_sum]
      _ ≤ W * (16 * η ^ ((8 : ℝ) / 17) / c ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hsum (mul_nonneg hW.le hk0)
      _ < W := by rw [mul_one]; exact mul_lt_of_lt_one_right hW hk
  obtain ⟨z, hz⟩ : ∃ z, z ∉ I.biUnion bad := by
    by_contra h; push Not at h
    have : I.biUnion bad = univ := eq_univ_of_forall h
    rw [this, card_cube m] at hunion
    simp [W] at hunion
  refine ⟨z, fun i hi => ?_⟩
  by_contra hlt; push Not at hlt
  exact hz (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩)

end X1362
