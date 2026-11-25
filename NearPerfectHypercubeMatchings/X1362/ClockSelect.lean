import X1362.ClockFilter4
import X1362.InjFlow
import X1362.AltMatching

/-!
# Selection of the saturating matching

`clock-opening.md` l. 70–86. After the filter, normalize the surviving
weight out of each source to one. Incoming weight at a label is then below
one and at an exterior row below two, so `inj_of_frac` gives an injection on
eligible arcs with capacity two on exterior rows. Its digraph alternates in
parity, and `alt_matching` selects a matching saturating the sources.
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Fintype R] [DecidableEq R] {L : ℕ}
  [NeZero L] {P : SimpleGraph V} {Asrc : Finset V} {Rext : Finset R} {row : V → R}
  {w : V → V → ℝ} {η κ : ℝ}

open Classical in
lemma sRow_eq (ω : V → Fin L × Bool) (y : R) :
    sRow P w row ω y = ∑ b, if row b = y then ∑ a, w a b * (if Elig P ω a b then (1 : ℝ) else 0) else 0 := by
  classical
  unfold sRow arcsTo
  rw [sum_filter, Fintype.sum_prod_type, sum_comm]
  apply sum_congr rfl; intro b _
  split_ifs with hb
  · apply sum_congr rfl; intro a _
    by_cases hw : w a b = 0
    · simp [hw]
    · simp [hb, hw]
  · apply sum_eq_zero; intro a _; simp [hb]

open Classical in
/-- **Selection.** -/
theorem clock_select (h : FilterHyp P Asrc Rext row w η κ) (hη : 0 < η) {τ ε₀ : ℝ} (hκ0 : 0 ≤ κ)
    (hτκ : κ < τ) {Δo Δi Rs : ℕ}
    (hdo : ∀ a, (univ.filter fun b => w a b ≠ 0).card ≤ Δo)
    (hdi : ∀ b, (univ.filter fun a => w a b ≠ 0).card ≤ Δi)
    (hrs : ∀ y, (univ.filter fun b => row b = y).card ≤ Rs)
    (hL : Real.exp 1 * Real.exp (-(τ - κ) ^ 2 / η) *
      ((((1 + Δo + Δi + Rs + Rs * Δi) * (6 + 2 * Δi + 4 * Δo) : ℕ) : ℝ) + 2) ≤ 1)
    (hsrc : ∀ a b, w a b ≠ 0 → a ∈ Asrc) (hcap : ∀ b, ∑ a, w a b ≤ 1 - ε₀)
    (h2τ : 2 * τ ≤ 1 / (2 * L) * ε₀) (h3τ : 3 * τ ≤ 1 / (2 * L))
    (col : V → Bool) (hcol : ∀ a b, w a b ≠ 0 → col b ≠ col a) :
    ∃ (ω : V → Fin L × Bool) (σ : V → V) (N : Finset (V × V)),
      (∀ a ∈ Asrc, w a (σ a) ≠ 0 ∧ Elig P ω a (σ a)) ∧ Set.InjOn σ Asrc ∧
      (∀ y ∈ Rext, (Asrc.filter fun a => row (σ a) = y).card ≤ 2) ∧
      (∀ e ∈ N, e.1 ∈ Asrc ∧ e.2 = σ e.1) ∧
      (∀ e ∈ N, ∀ e' ∈ N, e ≠ e' → e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2) ∧
      (∀ a ∈ Asrc, ∃ e ∈ N, a = e.1 ∨ a = e.2) := by
  obtain ⟨ω, hS1, hS2, hS3⟩ := clock_filter (L := L) h hη hκ0 hτκ hdo hdi hrs hL
  set c : ℝ := 1 / (2 * L)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hcpos : 0 < c := by positivity
  have hτ : 0 < τ := lt_of_le_of_lt hκ0 hτκ
  have hcτ : 0 < c - τ := by linarith
  set ind : V → V → ℝ := fun a b => if Elig P ω a b then 1 else 0
  have hind0 : ∀ a b, 0 ≤ ind a b := fun a b => by simp only [ind]; split_ifs <;> norm_num
  have hind1 : ∀ a b, ind a b ≤ 1 := fun a b => by simp only [ind]; split_ifs <;> norm_num
  have hout_pos : ∀ a ∈ Asrc, c - τ ≤ sOut P w ω a := hS1
  set g : V → V → ℝ := fun a b => if a ∈ Asrc then w a b * ind a b / sOut P w ω a else 0
  have hg0 : ∀ a b, 0 ≤ g a b := by
    intro a b; simp only [g]; split_ifs with ha
    · exact div_nonneg (mul_nonneg (h.w0 a b) (hind0 a b)) (by linarith [hout_pos a ha])
    · exact le_refl 0
  have hgle : ∀ a b, g a b ≤ w a b * ind a b / (c - τ) := by
    intro a b; simp only [g]; split_ifs with ha
    · exact div_le_div_of_nonneg_left (mul_nonneg (h.w0 a b) (hind0 a b)) hcτ (hout_pos a ha)
    · exact div_nonneg (mul_nonneg (h.w0 a b) (hind0 a b)) hcτ.le
  have hout : ∀ a ∈ Asrc, ∑ b, g a b = 1 := by
    intro a ha
    simp only [g, if_pos ha]
    rw [← sum_div]
    have e : sOut P w ω a = ∑ b, w a b * ind a b := rfl
    rw [← e]
    exact div_self (by have := hout_pos a ha; linarith)
  have hoff : ∀ a ∉ Asrc, ∀ b, g a b = 0 := fun a ha b => by simp [g, ha]
  have hin : ∀ b, ∑ a, g a b ≤ 1 := by
    intro b
    calc ∑ a, g a b ≤ ∑ a, w a b * ind a b / (c - τ) := sum_le_sum fun a _ => hgle a b
      _ = sIn P w ω b / (c - τ) := by rw [← sum_div]; rfl
      _ ≤ (c * (1 - ε₀) + τ) / (c - τ) := by
          apply div_le_div_of_nonneg_right _ hcτ.le
          have := hS2 b
          have := hcap b
          nlinarith
      _ ≤ 1 := by rw [div_le_one hcτ]; linarith
  set Kcap : R → ℕ := fun y => if y ∈ Rext then 2 else (univ.filter fun b => row b = y).card
  have hrow : ∀ y, ∑ b, (if row b = y then ∑ a, g a b else 0) ≤ Kcap y := by
    intro y
    by_cases hy : y ∈ Rext
    · simp only [Kcap, if_pos hy]
      calc ∑ b, (if row b = y then ∑ a, g a b else 0)
          ≤ ∑ b, (if row b = y then ∑ a, w a b * ind a b / (c - τ) else 0) := by
            apply sum_le_sum; intro b _; split_ifs
            · exact sum_le_sum fun a _ => hgle a b
            · exact le_refl 0
        _ = sRow P w row ω y / (c - τ) := by
            rw [sRow_eq, sum_div]; apply sum_congr rfl; intro b _
            split_ifs
            · rw [sum_div]
            · simp
        _ ≤ (c * 1 + τ) / (c - τ) := by
            apply div_le_div_of_nonneg_right _ hcτ.le
            have := hS3 y hy
            have := h.row1 y hy
            nlinarith
        _ ≤ 2 := by rw [div_le_iff₀ hcτ]; push_cast; linarith
    · simp only [Kcap, if_neg hy]
      calc ∑ b, (if row b = y then ∑ a, g a b else 0) ≤ ∑ b, (if row b = y then (1 : ℝ) else 0) := by
            apply sum_le_sum; intro b _; split_ifs
            · exact hin b
            · exact le_refl 0
        _ = (univ.filter fun b => row b = y).card := by rw [← sum_filter]; simp
  obtain ⟨σ, hσ, hinj, hσrow⟩ := inj_of_frac Asrc g row Kcap hg0 hout hoff hin hrow
  have hσw : ∀ a ∈ Asrc, w a (σ a) ≠ 0 ∧ Elig P ω a (σ a) := by
    intro a ha
    have := hσ a ha
    simp only [g, if_pos ha, ind] at this
    by_cases hw : w a (σ a) = 0
    · simp [hw] at this
    · refine ⟨hw, ?_⟩
      by_contra he
      simp [he] at this
  obtain ⟨N, hN1, hN2, hN3⟩ := alt_matching col σ Asrc hinj (fun a ha => hcol a (σ a) (hσw a ha).1)
  refine ⟨ω, σ, N, hσw, hinj, fun y hy => ?_, hN1, hN2, hN3⟩
  have := hσrow y
  simp only [Kcap, if_pos hy] at this
  exact this

end X1362
