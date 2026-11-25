import X1362.CubeTools
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# The cube edge bound

`finite-tools.md` l. 92–101 (`X1362-proof.md` l. 206–218). For
`U ⊆ V(Q_d)`, twice the induced edge count, `S(U) = Σ_{x∈U} #{i : x^i ∈ U}`,
is at most `|U| log₂ |U|`. Hence the edge boundary is at least
`|U|(d - log₂|U|)`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- Twice the number of edges induced by `U`: the sum over `U` of the
number of neighbours inside `U`. -/
noncomputable def inDeg (U : Finset (Cube d)) : ℕ := by
  classical exact ∑ x ∈ U, (univ.filter fun i : Fin d => flip i x ∈ U).card

/-- The edge boundary of `U`, counted at its vertices in `U`. -/
noncomputable def outDeg (U : Finset (Cube d)) : ℕ := by
  classical exact ∑ x ∈ U, (univ.filter fun i : Fin d => flip i x ∉ U).card

lemma inDeg_add_outDeg (U : Finset (Cube d)) : inDeg U + outDeg U = d * U.card := by
  classical
  unfold inDeg outDeg
  rw [← sum_add_distrib]
  rw [show d * U.card = ∑ _x ∈ U, d by simp [mul_comm]]
  apply sum_congr rfl; intro x _
  rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

/-- **The entropy inequality** (l. 97–99): for `0 ≤ u ≤ v`,
`u log u + v log v + 2u log 2 ≤ (u+v) log (u+v)`. -/
lemma entropy_ineq {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u * log u + v * log v + 2 * u * log 2 ≤ (u + v) * log (u + v) := by
  rcases hu.eq_or_lt with rfl | hu'
  · simp
  set s := u + v with hs
  have hs0 : 0 < s := by linarith
  set p := u / s with hp
  have hp0 : 0 ≤ p := div_nonneg hu hs0.le
  have hp2 : p ≤ 1 / 2 := by rw [hp, div_le_iff₀ hs0]; linarith
  have hu_eq : u = p * s := by rw [hp]; field_simp
  have hv_eq : v = (1 - p) * s := by rw [hp]; field_simp; linarith
  -- the chord bound for the binary entropy
  have hconc := strictConcave_binEntropy.concaveOn
  have hchord : 2 * p * log 2 ≤ binEntropy p := by
    have h := hconc.2 (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
      (show (2⁻¹:ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      (show 0 ≤ 1 - 2 * p by linarith) (show 0 ≤ 2 * p by linarith) (by ring)
    have harg : (1 - 2 * p) • (0:ℝ) + (2 * p) • (2⁻¹:ℝ) = p := by simp [smul_eq_mul]; ring
    rw [harg] at h
    simp only [smul_eq_mul, binEntropy_zero, binEntropy_two_inv, mul_zero, zero_add] at h
    linarith
  have hp1 : p < 1 := by linarith
  have hpos : 0 < p := div_pos hu' hs0
  have hq : 0 < 1 - p := by linarith
  -- expand
  have e1 : u * log u = u * log p + u * log s := by rw [hu_eq, log_mul hpos.ne' hs0.ne']; ring
  have e2 : v * log v = v * log (1 - p) + v * log s := by
    have hv0 : v = (1 - p) * s := hv_eq
    rw [hv0, log_mul hq.ne' hs0.ne']; ring
  have hbin : binEntropy p = -p * log p - (1 - p) * log (1 - p) := by
    simp [binEntropy]; ring
  rw [e1, e2]
  have : s * binEntropy p = -(u * log p) - v * log (1 - p) := by
    rw [hbin, hu_eq, hv_eq]; ring
  have h1 := mul_le_mul_of_nonneg_left hchord hs0.le
  have h2 : s * (2 * p * log 2) = 2 * u * log 2 := by rw [hu_eq]; ring
  have h3 : s * log s = u * log s + v * log s := by rw [hs]; ring
  linarith

/-- Splitting a sum along coordinate `0`. -/
lemma sum_split {β : Type*} [AddCommMonoid β] (s : Finset (Cube (d + 1))) (g : Cube (d + 1) → β) :
    ∑ x ∈ s, g x = ∑ y ∈ child s false, g (Fin.cons false y) +
      ∑ y ∈ child s true, g (Fin.cons true y) := by
  classical
  have key : ∀ b : Bool, ∑ x ∈ s.filter (fun x => x 0 = b), g x =
      ∑ y ∈ child s b, g (Fin.cons b y) := by
    intro b
    apply sum_nbij' Fin.tail (Fin.cons b)
    · intro x hx
      simp only [mem_coe, mem_filter] at hx
      simp only [mem_coe, mem_child]
      rw [← hx.2, cons_tail_eq]; exact hx.1
    · intro y hy
      simp only [mem_coe, mem_child] at hy
      simp only [mem_coe, mem_filter]
      exact ⟨hy, rfl⟩
    · intro x hx
      simp only [mem_coe, mem_filter] at hx
      rw [← hx.2, cons_tail_eq]
    · intro y _; simp
    · intro x hx
      simp only [mem_filter] at hx
      rw [← hx.2, cons_tail_eq]
  rw [← sum_filter_add_sum_filter_not s (fun x => x 0 = false)]
  have : s.filter (fun x => ¬ x 0 = false) = s.filter fun x => x 0 = true := by
    ext x; simp
  rw [this, key, key]

/-- The induced degree splits across coordinate `0`. -/
lemma inDeg_succ (U : Finset (Cube (d + 1))) :
    inDeg U = inDeg (child U false) + inDeg (child U true) +
      2 * (child U false ∩ child U true).card := by
  classical
  have hcount : ∀ (b : Bool) (y : Cube d),
      (univ.filter fun i : Fin (d + 1) => flip i (Fin.cons b y : Cube (d + 1)) ∈ U).card =
        (if y ∈ child U (!b) then 1 else 0) +
          (univ.filter fun i : Fin d => flip i y ∈ child U b).card := by
    intro b y
    rw [card_filter, card_filter, Fin.sum_univ_succ]
    congr 1
    · simp only [flip_zero_cons, mem_child]
    · apply sum_congr rfl; intro i _
      simp only [flip_succ_cons, mem_child]
  unfold inDeg
  rw [sum_split U]
  simp only [hcount, sum_add_distrib]
  simp only [Bool.not_false, Bool.not_true, sum_boole]
  have h1 : ((child U false).filter fun y => y ∈ child U true).card =
      (child U false ∩ child U true).card := by rw [filter_mem_eq_inter]
  have h2 : ((child U true).filter fun y => y ∈ child U false).card =
      (child U false ∩ child U true).card := by rw [filter_mem_eq_inter, inter_comm]
  simp only [Nat.cast_id] at *
  rw [h1, h2]
  ring

/-- **The cube edge bound** (l. 92–99): `S(U) log 2 ≤ |U| log |U|`. -/
theorem inDeg_log_le : ∀ (d : ℕ) (U : Finset (Cube d)),
    (inDeg U : ℝ) * log 2 ≤ U.card * log U.card := by
  intro d
  induction d with
  | zero =>
    intro U
    have hU : U.card ≤ 1 := by
      calc U.card ≤ (univ : Finset (Cube 0)).card := card_le_univ U
        _ = 1 := by rw [card_cube]; rfl
    have h0 : inDeg U = 0 := by
      classical
      unfold inDeg
      apply sum_eq_zero; intro x _
      simp
    rw [h0]
    interval_cases U.card <;> simp
  | succ d ih =>
    intro U
    have hsplit := inDeg_succ U
    have hcard := card_split U
    set u₀ := (child U false).card
    set u₁ := (child U true).card
    set c := (child U false ∩ child U true).card
    have hc0 : c ≤ u₀ := card_le_card inter_subset_left
    have hc1 : c ≤ u₁ := card_le_card inter_subset_right
    have i0 := ih (child U false)
    have i1 := ih (child U true)
    have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
    rw [hsplit, hcard]
    push_cast
    rcases le_total u₀ u₁ with h | h
    · have he := entropy_ineq (u := (u₀ : ℝ)) (v := u₁) (Nat.cast_nonneg _) (by exact_mod_cast h)
      have : (c : ℝ) ≤ u₀ := by exact_mod_cast hc0
      nlinarith
    · have he := entropy_ineq (u := (u₁ : ℝ)) (v := u₀) (Nat.cast_nonneg _) (by exact_mod_cast h)
      have : (c : ℝ) ≤ u₁ := by exact_mod_cast hc1
      rw [add_comm (u₁ : ℝ) u₀] at he
      nlinarith

/-- **The edge boundary bound** (l. 100–101): for nonempty `U`,
`e(U, Uᶜ) ≥ |U| (d - log₂ |U|)`. -/
theorem outDeg_ge (U : Finset (Cube d)) :
    (U.card : ℝ) * (d - logb 2 U.card) ≤ outDeg U := by
  have h := inDeg_log_le d U
  have hsum := inDeg_add_outDeg U
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have : (outDeg U : ℝ) = d * U.card - inDeg U := by
    have : ((inDeg U + outDeg U : ℕ) : ℝ) = (d * U.card : ℕ) := by rw [hsum]
    push_cast at this; linarith
  rw [this, logb]
  have : (U.card : ℝ) * (log U.card / log 2) ≥ inDeg U := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ hlog2]; linarith
  nlinarith

end X1362
