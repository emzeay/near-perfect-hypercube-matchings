import X1362.ConnectStep

/-!
# Blocking at a common tag

`packet-transport.md` l. 148–162. For a base interface `e`, `F_e` is its set
of prescribed rung columns and `L_e(z) = Σ_j T_{ρ_j} 1_{F_e}(z)`. At a row,
the functions `1_{F_e}` over incident interfaces sum to at most `1`, since
a label lies on at most one prescribed incident rung. Hence
`Σ_{e∋x} L_e(z) ≤ 4`, and at most `4/α` incident interfaces are blocked.
-/

namespace X1362

open Finset

variable {m : ℕ}

lemma noise_nonneg {ρ : ℝ} (hρ : |ρ| < 1) {f : Cube m → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Cube m) :
    0 ≤ noise ρ f x := by
  rw [noise_eq_kernel]
  exact sum_nonneg fun y _ => mul_nonneg (nkernel_nonneg ρ hρ x y) (hf y)

lemma noise_le_of_le {ρ : ℝ} (hρ : |ρ| < 1) {f : Cube m → ℝ} {c : ℝ} (hf : ∀ y, f y ≤ c)
    (x : Cube m) : noise ρ f x ≤ c := by
  rw [noise_eq_kernel]
  calc ∑ y, nkernel ρ x y * f y ≤ ∑ y, nkernel ρ x y * c :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hf y) (nkernel_nonneg ρ hρ x y)
    _ = c := by rw [← sum_mul, sum_nkernel ρ hρ x, one_mul]

lemma noise_sum {κ : Type*} (S : Finset κ) (ρ : ℝ) (g : κ → Cube m → ℝ) (x : Cube m) :
    noise ρ (fun y => ∑ k ∈ S, g k y) x = ∑ k ∈ S, noise ρ (g k) x := by
  simp_rw [noise_eq_kernel, mul_sum]
  rw [sum_comm]

lemma abs_rhoJ_lt (j : Fin 4) : |rhoJ j| < 1 := lt_of_le_of_lt (abs_rhoJ_le j) (by norm_num)

lemma noiseSum_sum {κ : Type*} (S : Finset κ) (g : κ → Cube m → ℝ) (x : Cube m) :
    noiseSum (fun y => ∑ k ∈ S, g k y) x = ∑ k ∈ S, noiseSum (g k) x := by
  unfold noiseSum
  simp_rw [noise_sum]
  rw [sum_comm]

lemma noiseSum_nonneg {f : Cube m → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Cube m) : 0 ≤ noiseSum f x :=
  sum_nonneg fun j _ => noise_nonneg (abs_rhoJ_lt j) hf x

/-- **The incident blocking load** (l. 159–161): if the functions `g_k`
are nonnegative and sum to at most `1` pointwise, their noise sums total at
most `4`. -/
theorem sum_noiseSum_le_four {κ : Type*} (S : Finset κ) (g : κ → Cube m → ℝ)
    (h0 : ∀ k y, 0 ≤ g k y) (h1 : ∀ y, ∑ k ∈ S, g k y ≤ 1) (z : Cube m) :
    ∑ k ∈ S, noiseSum (g k) z ≤ 4 := by
  rw [← noiseSum_sum]
  unfold noiseSum
  calc ∑ j : Fin 4, noise (rhoJ j) (fun y => ∑ k ∈ S, g k y) z ≤ ∑ _j : Fin 4, (1 : ℝ) :=
        sum_le_sum fun j _ => noise_le_of_le (abs_rhoJ_lt j) h1 z
    _ = 4 := by simp

/-- **Few blocked interfaces at a row**: with incident load at most `4`, at
most `4/α` incident interfaces have `L_e(z) ≥ α`. -/
theorem card_blocked_le {κ : Type*} (S : Finset κ) (L : κ → ℝ) (hL0 : ∀ k, 0 ≤ L k)
    (hL : ∑ k ∈ S, L k ≤ 4) {α : ℝ} (hα : 0 < α) :
    ((S.filter fun k => α ≤ L k).card : ℝ) * α ≤ 4 := by
  classical
  calc ((S.filter fun k => α ≤ L k).card : ℝ) * α = ∑ _k ∈ S.filter (fun k => α ≤ L k), α := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ k ∈ S.filter (fun k => α ≤ L k), L k := sum_le_sum fun k hk => (mem_filter.mp hk).2
    _ ≤ ∑ k ∈ S, L k := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun k _ _ => hL0 k
    _ ≤ 4 := hL

/-- **The blocked count in one direction** (l. 162–166): for interfaces `S`
with prescribed columns `F e`, the number with `L_e(z) ≥ α`, times `α`, is
at most the noise sum of `Σ_e 1_{F_e}` at `z`. -/
theorem card_blocked_dir {κ : Type*} (S : Finset κ) (F : κ → Finset (Cube m)) {α : ℝ}
    (hα : 0 < α) (z : Cube m) :
    ((S.filter fun e => α ≤ noiseSum (ind (F e)) z).card : ℝ) * α ≤
      noiseSum (fun y => ∑ e ∈ S, ind (F e) y) z := by
  classical
  rw [noiseSum_sum]
  have h0 : ∀ e, 0 ≤ noiseSum (ind (F e)) z := fun e =>
    noiseSum_nonneg (fun y => by unfold ind; split_ifs <;> norm_num) z
  calc ((S.filter fun e => α ≤ noiseSum (ind (F e)) z).card : ℝ) * α
      = ∑ _e ∈ S.filter (fun e => α ≤ noiseSum (ind (F e)) z), α := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ S.filter (fun e => α ≤ noiseSum (ind (F e)) z), noiseSum (ind (F e)) z :=
        sum_le_sum fun e he => (mem_filter.mp he).2
    _ ≤ ∑ e ∈ S, noiseSum (ind (F e)) z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ => h0 e

lemma noiseSum_smul (c : ℝ) (f : Cube m → ℝ) (z : Cube m) :
    noiseSum (fun y => c * f y) z = c * noiseSum f z := by
  unfold noiseSum
  simp_rw [noise_eq_kernel, mul_sum]
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro y _; ring

end X1362
