import X1362.EdgeBound
import X1362.SurvCap

/-!
# The intact chart pays capped capacities

`X1362-proof.md` l. 3045–3051. For a set `S` of even tags of `Q_d`, the
capped capacity `Σ_y min(u, κ·deg_S y)` equals `u|Y*| + κ e(S, Ȳ*)` with
`Y* = {y : u ≤ κ deg_S y}` (`capT_eq`). Either the caps pay `dem·|S|`, or
`|Y*| < dem|S|/u`, and then the cube edge bound on `S ∪ Y*` gives many forward
escapes (**`intact_pays`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

open Classical in
/-- The degree of a tag into a set. -/
noncomputable def degS (S : Finset (Cube d)) (y : Cube d) : ℕ := (univ.filter fun i : Fin d => flip i y ∈ S).card

open Classical in
/-- The capped capacity of a set of tags. -/
noncomputable def capT (κ u : ℝ) (S : Finset (Cube d)) : ℝ := ∑ y, min u (κ * degS S y)

lemma sum_degS (S : Finset (Cube d)) : ∑ y, (degS S y : ℝ) = d * S.card := by
  classical
  unfold degS
  have : ∀ y : Cube d, ((univ.filter fun i : Fin d => flip i y ∈ S).card : ℝ) =
      ∑ i : Fin d, if flip i y ∈ S then (1 : ℝ) else 0 := fun y => by
    rw [← sum_filter]; simp
  simp only [this]
  rw [sum_comm]
  have : ∀ i : Fin d, ∑ y : Cube d, (if flip i y ∈ S then (1 : ℝ) else 0) = S.card := by
    intro i
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    apply card_bij (fun y _ => flip i y)
    · intro y hy; exact (mem_filter.mp hy).2
    · intro a _ b _ h; rw [← flip_flip i a, h, flip_flip]
    · intro x hx; exact ⟨flip i x, mem_filter.mpr ⟨mem_univ _, by rw [flip_flip]; exact hx⟩, flip_flip i x⟩
  simp only [this, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

open Classical in
/-- Edges between `S` and `Y` are at most half the inner degree of `S ∪ Y`. -/
lemma two_edges_le (S Y : Finset (Cube d)) (hd : Disjoint S Y) :
    2 * ∑ y ∈ Y, (degS S y : ℝ) ≤ inDeg (S ∪ Y) := by
  have e1 : ∑ y ∈ Y, (degS S y : ℝ) = ∑ x ∈ S, ((univ.filter fun i : Fin d => flip i x ∈ Y).card : ℝ) := by
    unfold degS
    have h : ∀ (T R : Finset (Cube d)), ∑ y ∈ T, ((univ.filter fun i : Fin d => flip i y ∈ R).card : ℝ) =
        ((T ×ˢ (univ : Finset (Fin d))).filter fun p => flip p.2 p.1 ∈ R).card := by
      intro T R
      rw [card_filter, sum_product]; push_cast
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter]; simp
    rw [h, h]
    congr 1
    apply card_bij (fun (p : Cube d × Fin d) _ => (flip p.2 p.1, p.2))
    · intro p hp
      simp only [mem_filter, mem_product, mem_univ, and_true] at hp ⊢
      exact ⟨hp.2, by rw [flip_flip]; exact hp.1⟩
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact Prod.ext (by rw [← flip_flip b.2 a.1, h1, flip_flip]) h2
    · intro q hq
      simp only [mem_filter, mem_product, mem_univ, and_true] at hq
      exact ⟨(flip q.2 q.1, q.2), by simp [flip_flip, hq.1, hq.2], by simp [flip_flip]⟩
  unfold inDeg
  rw [sum_union hd]
  push_cast
  have h1 : ∑ x ∈ S, ((univ.filter fun i : Fin d => flip i x ∈ Y).card : ℝ) ≤
      ∑ x ∈ S, ((univ.filter fun i : Fin d => flip i x ∈ S ∪ Y).card : ℝ) := by
    refine sum_le_sum fun x _ => ?_
    have : (univ.filter fun i : Fin d => flip i x ∈ Y) ⊆ (univ.filter fun i : Fin d => flip i x ∈ S ∪ Y) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
      exact Or.inr hi
    exact_mod_cast card_le_card this
  have h2 : ∑ y ∈ Y, (degS S y : ℝ) ≤ ∑ y ∈ Y, ((univ.filter fun i : Fin d => flip i y ∈ S ∪ Y).card : ℝ) := by
    refine sum_le_sum fun y _ => ?_
    unfold degS
    have : (univ.filter fun i : Fin d => flip i y ∈ S) ⊆ (univ.filter fun i : Fin d => flip i y ∈ S ∪ Y) := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢
      exact Or.inl hi
    exact_mod_cast card_le_card this
  linarith

open Classical in
/-- **The intact chart pays.** -/
theorem intact_pays {S : Finset (Cube d)} (hS : ∀ x ∈ S, IsEven x) {κ u dem γ : ℝ} (hκ : 0 < κ) (hu : 0 < u)
    (hdem : 0 ≤ dem) (hlog : logb 2 (S.card * (1 + dem / u)) ≤ d - γ)
    (hnum : dem ≤ κ * (d - (1 + dem / u) * (d - γ) / 2)) :
    dem * S.card ≤ capT κ u S := by
  set Ys := univ.filter fun y : Cube d => u ≤ κ * degS S y
  have hsplit : capT κ u S = u * Ys.card + κ * ∑ y ∈ Ysᶜ, (degS S y : ℝ) := by
    unfold capT
    rw [← sum_add_sum_compl Ys]
    congr 1
    · rw [sum_congr rfl fun y hy => min_eq_left (mem_filter.mp hy).2, sum_const, nsmul_eq_mul, mul_comm]
    · rw [mul_sum]; exact sum_congr rfl fun y hy => min_eq_right (by
        have := mem_compl.mp hy; simp only [Ys, mem_filter, mem_univ, true_and, not_le] at this; linarith)
  have hdeg0 : ∀ y, (0 : ℝ) ≤ degS S y := fun y => Nat.cast_nonneg _
  have htot := sum_degS S
  have hYc : ∑ y ∈ Ysᶜ, (degS S y : ℝ) = d * S.card - ∑ y ∈ Ys, (degS S y : ℝ) := by
    rw [← htot, ← sum_add_sum_compl Ys]; ring
  by_cases hbig : dem * S.card ≤ u * Ys.card
  · rw [hsplit]
    have : 0 ≤ κ * ∑ y ∈ Ysᶜ, (degS S y : ℝ) := mul_nonneg hκ.le (sum_nonneg fun y _ => hdeg0 y)
    linarith
  · rw [not_le] at hbig
    rcases Nat.eq_zero_or_pos S.card with hS0 | hS0
    · rw [hS0, Nat.cast_zero, mul_zero]
      exact sum_nonneg fun y _ => le_min hu.le (mul_nonneg hκ.le (hdeg0 y))
    -- `Ys` consists of odd tags
    have hdisj : Disjoint S Ys := by
      rw [Finset.disjoint_left]; intro x hx hxY
      have hpos : 0 < degS S x := by
        have h := (mem_filter.mp hxY).2
        by_contra h0; push Not at h0; have : degS S x = 0 := by omega
        rw [this] at h; simp at h; linarith
      obtain ⟨i, hi⟩ := card_pos.mp hpos
      have hfi := (mem_filter.mp hi).2
      have h1 := hS x hx
      have h2 := hS _ hfi
      rw [isEven_flip] at h2; exact h2 h1
    have hYcard : (Ys.card : ℝ) < dem * S.card / u := by rw [lt_div_iff₀ hu]; linarith
    have hU : ((S ∪ Ys).card : ℝ) ≤ S.card * (1 + dem / u) := by
      rw [card_union_of_disjoint hdisj]; push_cast
      have : dem * S.card / u = S.card * (dem / u) := by ring
      linarith
    have hedge := two_edges_le S Ys hdisj
    have hlogU := inDeg_log_le d (S ∪ Ys)
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    -- `inDeg U ≤ |U| (d - γ)`
    have hin : (inDeg (S ∪ Ys) : ℝ) ≤ (S ∪ Ys).card * (d - γ) := by
      rcases Nat.eq_zero_or_pos (S ∪ Ys).card with h0 | h0
      · rw [h0, card_eq_zero.mp h0]; simp [inDeg]
      · have hpos : (0 : ℝ) < (S ∪ Ys).card := by exact_mod_cast h0
        have hlb : logb 2 (S ∪ Ys).card ≤ d - γ :=
          (logb_le_logb_of_le (by norm_num) hpos hU).trans hlog
        rw [logb, div_le_iff₀ hl2] at hlb
        have : (inDeg (S ∪ Ys) : ℝ) * log 2 ≤ (S ∪ Ys).card * ((d - γ) * log 2) := by
          calc _ ≤ _ := hlogU
            _ ≤ _ := mul_le_mul_of_nonneg_left hlb hpos.le
        nlinarith
    have hγd : 0 ≤ d - γ := by
      have h1 : (1 : ℝ) ≤ S.card * (1 + dem / u) := by
        have : (1 : ℝ) ≤ S.card := by exact_mod_cast hS0
        have : 0 ≤ dem / u := div_nonneg hdem hu.le
        nlinarith
      exact (logb_nonneg (by norm_num) h1).trans hlog
    rw [hsplit, hYc]
    have hu0 : 0 ≤ u * Ys.card := by positivity
    have hkey : ∑ y ∈ Ys, (degS S y : ℝ) ≤ S.card * (1 + dem / u) * (d - γ) / 2 := by
      have := mul_le_mul_of_nonneg_right hU hγd
      linarith
    have : dem * S.card ≤ κ * (d * S.card - S.card * (1 + dem / u) * (d - γ) / 2) := by
      have h1 := mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
      nlinarith
    have : κ * (d * S.card - S.card * (1 + dem / u) * (d - γ) / 2) ≤
        κ * (d * S.card - ∑ y ∈ Ys, (degS S y : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hκ.le
    linarith

end X1362
