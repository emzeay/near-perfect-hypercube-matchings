import X1362.GR2
import X1362.GR3

/-!
# Grid rounding, part 4: the rounding theorem

Survivor-capacity section, paragraph "Round the concentrated edge weights to
the grid of denominator `q`": weights on the grid `(1/q)ℕ`, inside the old
support, every vertex degree, every phase-group sum on each shore and the
total mass rounded to its floor or ceiling on the grid (exactly preserved
when already on the grid, e.g. at holes), and support a rooted forest.

Route: cancel cycles on the real weights first (`forest_reduce`, which keeps
all degrees and hence all group sums and the total), then round by integral
circulation (`round_net`). Rounding only shrinks the support, so the rank
certificate survives and gives the rooting (`rooted_of_rank`).
-/

namespace X1362.GR

open Finset

set_option linter.unusedSectionVars false

variable {A B GA GB : Type*} [Fintype A] [Fintype B] [Fintype GA] [Fintype GB]
  [DecidableEq A] [DecidableEq B] [DecidableEq GA] [DecidableEq GB]

/-- Adjacency in the support graph of `w` on `A ⊕ B`. -/
def SuppAdj (w : A → B → ℝ) : A ⊕ B → A ⊕ B → Prop
  | Sum.inl a, Sum.inr b => 0 < w a b
  | Sum.inr b, Sum.inl a => 0 < w a b
  | _, _ => False

/-- A value between the floor and the ceiling of a natural number equals it. -/
lemma eq_of_floor_ceil {y z : ℝ} {k : ℕ} (hy : y = k) (h1 : (⌊y⌋₊ : ℝ) ≤ z)
    (h2 : z ≤ ⌈y⌉₊) : z = y := by
  subst hy; simp only [Nat.floor_natCast, Nat.ceil_natCast] at h1 h2; linarith

/-- **Grid rounding.** -/
theorem grid_round (w : A → B → ℝ) (hw : ∀ a b, 0 ≤ w a b) (q : ℕ) (hq : 0 < q)
    (gA : A → GA) (gB : B → GB) :
    ∃ w' : A → B → ℝ,
      -- grid `(1/q)ℕ`, nonnegative, inside the old support
      (∀ a b, ∃ k : ℕ, (q : ℝ) * w' a b = k) ∧ (∀ a b, 0 ≤ w' a b) ∧
      (∀ a b, 0 < w' a b → 0 < w a b) ∧
      -- vertex degrees on both shores
      (∀ a, (⌊(q : ℝ) * ∑ b, w a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
        (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, w a b⌉₊) ∧
      (∀ b, (⌊(q : ℝ) * ∑ a, w a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
        (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, w a b⌉₊) ∧
      -- exact vertices (holes): degrees already on the grid are preserved
      (∀ a (k : ℕ), (q : ℝ) * ∑ b, w a b = k → ∑ b, w' a b = ∑ b, w a b) ∧
      (∀ b (k : ℕ), (q : ℝ) * ∑ a, w a b = k → ∑ a, w' a b = ∑ a, w a b) ∧
      -- phase-group sums on each shore
      (∀ g, (⌊(q : ℝ) * ∑ a ∈ univ.filter (fun a => gA a = g), ∑ b, w a b⌋₊ : ℝ) ≤
          q * ∑ a ∈ univ.filter (fun a => gA a = g), ∑ b, w' a b ∧
        (q : ℝ) * ∑ a ∈ univ.filter (fun a => gA a = g), ∑ b, w' a b ≤
          ⌈(q : ℝ) * ∑ a ∈ univ.filter (fun a => gA a = g), ∑ b, w a b⌉₊) ∧
      (∀ h, (⌊(q : ℝ) * ∑ b ∈ univ.filter (fun b => gB b = h), ∑ a, w a b⌋₊ : ℝ) ≤
          q * ∑ b ∈ univ.filter (fun b => gB b = h), ∑ a, w' a b ∧
        (q : ℝ) * ∑ b ∈ univ.filter (fun b => gB b = h), ∑ a, w' a b ≤
          ⌈(q : ℝ) * ∑ b ∈ univ.filter (fun b => gB b = h), ∑ a, w a b⌉₊) ∧
      -- total mass
      ((⌊(q : ℝ) * ∑ a, ∑ b, w a b⌋₊ : ℝ) ≤ q * ∑ a, ∑ b, w' a b ∧
        (q : ℝ) * ∑ a, ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ a, ∑ b, w a b⌉₊) ∧
      -- the support is a rooted forest
      ∃ par : A ⊕ B → Option (A ⊕ B), ∃ depth : A ⊕ B → ℕ,
        (∀ v u, par v = some u → depth u < depth v ∧ SuppAdj w' u v) ∧
        ∀ a b, 0 < w' a b →
          par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨w1, hw1, hs1, hr1, hc1, r, hr⟩ := forest_reduce w hw
  obtain ⟨n, hn, hrow, hcol, hgrA, hgrB, htot⟩ :=
    round_net (fun a b => (q : ℝ) * w1 a b) (fun a b => mul_nonneg hqpos.le (hw1 a b)) gA gB
  set w' : A → B → ℝ := fun a b => (n a b : ℝ) / q with hw'
  have hqw : ∀ a b, (q : ℝ) * w' a b = n a b := fun a b => by
    simp only [w']; field_simp
  -- sums of the scaled data
  have eR : ∀ a, ∑ b, (q : ℝ) * w1 a b = q * ∑ b, w a b := fun a => by rw [← mul_sum, hr1]
  have eC : ∀ b, ∑ a, (q : ℝ) * w1 a b = q * ∑ a, w a b := fun b => by rw [← mul_sum, hc1]
  have eR' : ∀ a, (q : ℝ) * ∑ b, w' a b = ((∑ b, n a b : ℕ) : ℝ) := fun a => by
    rw [mul_sum]; push_cast; exact sum_congr rfl fun b _ => hqw a b
  have eC' : ∀ b, (q : ℝ) * ∑ a, w' a b = ((∑ a, n a b : ℕ) : ℝ) := fun b => by
    rw [mul_sum]; push_cast; exact sum_congr rfl fun a _ => hqw a b
  have eGA : ∀ g, ∑ a, (if gA a = g then ∑ b, (q : ℝ) * w1 a b else 0) =
      q * ∑ a ∈ univ.filter (fun a => gA a = g), ∑ b, w a b := fun g => by
    rw [sum_filter, mul_sum]; refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp [eR]
  have eGA' : ∀ g, (q : ℝ) * ∑ a ∈ univ.filter (fun a => gA a = g), ∑ b, w' a b =
      ((∑ a, (if gA a = g then ∑ b, n a b else 0) : ℕ) : ℝ) := fun g => by
    rw [sum_filter, mul_sum]; push_cast; refine sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [eR' a]; push_cast; rfl
    · simp
  have eGB : ∀ h, ∑ b, (if gB b = h then ∑ a, (q : ℝ) * w1 a b else 0) =
      q * ∑ b ∈ univ.filter (fun b => gB b = h), ∑ a, w a b := fun h => by
    rw [sum_filter, mul_sum]; refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp [eC]
  have eGB' : ∀ h, (q : ℝ) * ∑ b ∈ univ.filter (fun b => gB b = h), ∑ a, w' a b =
      ((∑ b, (if gB b = h then ∑ a, n a b else 0) : ℕ) : ℝ) := fun h => by
    rw [sum_filter, mul_sum]; push_cast; refine sum_congr rfl fun b _ => ?_
    split_ifs
    · rw [eC' b]; push_cast; rfl
    · simp
  have eT : ∑ a, ∑ b, (q : ℝ) * w1 a b = q * ∑ a, ∑ b, w a b := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => eR a
  have eT' : (q : ℝ) * ∑ a, ∑ b, w' a b = ((∑ a, ∑ b, n a b : ℕ) : ℝ) := by
    rw [mul_sum]; push_cast; exact sum_congr rfl fun a _ => by rw [eR' a]; push_cast; rfl
  -- support
  have hsupp : ∀ a b, w' a b ≠ 0 → 0 < w1 a b := by
    intro a b h
    have hn0 : n a b ≠ 0 := by
      intro h0; apply h; simp [w', h0]
    have hc : ⌈(q : ℝ) * w1 a b⌉₊ ≠ 0 := by have := hn a b; omega
    rw [Ne, Nat.ceil_eq_zero, not_le] at hc
    exact pos_of_mul_pos_right hc hqpos.le
  have hw'0 : ∀ a b, 0 ≤ w' a b := fun a b => by simp only [w']; positivity
  have hsub : supp w' ⊆ supp w1 := by
    intro x hx
    exact mem_supp.mpr (hsupp x.1 x.2 (mem_supp.mp hx)).ne'
  obtain ⟨par, hpar1, hpar2⟩ := rooted_of_rank (hr.mono hsub)
  have hrowR : ∀ a, (⌊(q : ℝ) * ∑ b, w a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, w a b⌉₊ := fun a => by
    rw [eR', ← eR]; exact ⟨by exact_mod_cast (hrow a).1, by exact_mod_cast (hrow a).2⟩
  have hcolR : ∀ b, (⌊(q : ℝ) * ∑ a, w a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, w a b⌉₊ := fun b => by
    rw [eC', ← eC]; exact ⟨by exact_mod_cast (hcol b).1, by exact_mod_cast (hcol b).2⟩
  refine ⟨w', fun a b => ⟨n a b, hqw a b⟩, hw'0, fun a b h => ?_, hrowR, hcolR,
    fun a k hk => ?_, fun b k hk => ?_, fun g => ?_, fun h => ?_, ?_, par, r, ?_, ?_⟩
  · have h1 := hsupp a b h.ne'
    have h2 : (a, b) ∈ supp w := hs1 (mem_supp.mpr h1.ne')
    exact lt_of_le_of_ne (hw a b) (Ne.symm (mem_supp.mp h2))
  · have := eq_of_floor_ceil hk (hrowR a).1 (hrowR a).2
    exact mul_left_cancel₀ hq0 this
  · have := eq_of_floor_ceil hk (hcolR b).1 (hcolR b).2
    exact mul_left_cancel₀ hq0 this
  · rw [eGA', ← eGA]; exact ⟨by exact_mod_cast (hgrA g).1, by exact_mod_cast (hgrA g).2⟩
  · rw [eGB', ← eGB]; exact ⟨by exact_mod_cast (hgrB h).1, by exact_mod_cast (hgrB h).2⟩
  · rw [eT', ← eT]; exact ⟨by exact_mod_cast htot.1, by exact_mod_cast htot.2⟩
  · intro v u hvu
    obtain ⟨h1, h2⟩ := hpar1 v u hvu
    refine ⟨h1, ?_⟩
    rcases u with a | b <;> rcases v with a' | b' <;> simp only [EAdj, SuppAdj] at h2 ⊢
    · exact lt_of_le_of_ne (hw'0 _ _) (Ne.symm (mem_supp.mp h2))
    · exact lt_of_le_of_ne (hw'0 _ _) (Ne.symm (mem_supp.mp h2))
  · intro a b hab
    exact hpar2 a b (mem_supp.mpr hab.ne')

end X1362.GR
