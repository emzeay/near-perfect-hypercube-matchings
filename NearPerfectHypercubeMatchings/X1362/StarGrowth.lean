import X1362.EdgeBound

/-!
# Growth of a star-closed set

`X1362-proof.md` l. 2226–2236, estimate `(*)`. If `S, T` are disjoint sets
of the cube `Q_d`, all but `b` of the `d|S|` incidences from `S` enter `T`,
and `log₂ |S ∪ T| ≤ d - D/2` with `0 ≤ D ≤ d`, then
`|T| ≥ (1 + D/(2d)) |S| - 4b/d` (**`star_growth`**), by the cube edge bound
`2 e(S, T) ≤ inDeg(S ∪ T) ≤ |S ∪ T| log₂ |S ∪ T|`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

open Classical in
/-- Incidences from `S` into `T`. -/
noncomputable def eST (S T : Finset (Cube d)) : ℕ :=
  ∑ x ∈ S, (univ.filter fun i : Fin d => flip i x ∈ T).card

open Classical in
lemma eST_eq (S T : Finset (Cube d)) :
    eST S T = ((S ×ˢ (univ : Finset (Fin d))).filter fun p => flip p.2 p.1 ∈ T).card := by
  unfold eST
  rw [card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl; intro x _; rw [card_eq_sum_ones, sum_filter]

open Classical in
lemma eST_comm (S T : Finset (Cube d)) : eST S T = eST T S := by
  rw [eST_eq, eST_eq]
  apply card_bij (fun p _ => (flip p.2 p.1, p.2))
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, and_true] at hp ⊢
    exact ⟨hp.2, by rw [flip_flip]; exact hp.1⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    refine Prod.ext ?_ h.2
    rw [← flip_flip p.2 p.1, h.1, h.2, flip_flip]
  · intro q hq
    simp only [mem_filter, mem_product, mem_univ, and_true] at hq
    exact ⟨(flip q.2 q.1, q.2), by simp only [mem_filter, mem_product, mem_univ, and_true, flip_flip]; exact ⟨hq.2, hq.1⟩,
      by simp [flip_flip]⟩

open Classical in
lemma two_eST_le (S T : Finset (Cube d)) (hST : Disjoint S T) : 2 * eST S T ≤ inDeg (S ∪ T) := by
  have h1 : eST S T + eST T S ≤ inDeg (S ∪ T) := by
    unfold eST inDeg
    rw [sum_union hST]
    apply add_le_add <;> apply sum_le_sum <;> intro x _ <;> apply card_le_card <;> intro i hi <;>
      simp only [mem_filter, mem_univ, true_and, mem_union] at hi ⊢ <;> tauto
  rw [eST_comm T S] at h1; omega

/-- **Star growth** (estimate `(*)`). -/
theorem star_growth (S T : Finset (Cube d)) (hST : Disjoint S T) {b D : ℝ} (hb0 : 0 ≤ b)
    (hd : 0 < d) (hD0 : 0 ≤ D) (hDd : D ≤ d)
    (hb : (d : ℝ) * S.card - b ≤ eST S T)
    (hlog : logb 2 ((S.card : ℝ) + T.card) ≤ d - D / 2) :
    (1 + D / (2 * d)) * S.card - 4 * b / d ≤ T.card := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hcu : ((S ∪ T).card : ℝ) = S.card + T.card := by
    rw [card_union_of_disjoint hST]; push_cast; ring
  have h2 := two_eST_le S T hST
  have hin := inDeg_log_le d (S ∪ T)
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  -- `inDeg (S ∪ T) ≤ |S ∪ T| log₂ |S ∪ T|`
  have hin' : (inDeg (S ∪ T) : ℝ) ≤ (S.card + T.card) * (d - D / 2) := by
    rcases (show (0 : ℝ) ≤ S.card + T.card by positivity).eq_or_lt with h0 | hpos
    · have : (S ∪ T).card = 0 := by exact_mod_cast (hcu.trans h0.symm)
      rw [card_eq_zero] at this
      have : inDeg (S ∪ T) = 0 := by rw [this]; simp [inDeg]
      rw [this, ← h0]; simp
    · have : log ((S ∪ T).card : ℝ) ≤ (d - D / 2) * log 2 := by
        rw [hcu]; rw [logb, div_le_iff₀ hlog2] at hlog; exact hlog
      have e := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ (S ∪ T).card by positivity)
      rw [hcu] at e hin
      have : (inDeg (S ∪ T) : ℝ) * log 2 ≤ (S.card + T.card) * (d - D / 2) * log 2 := by nlinarith
      exact le_of_mul_le_mul_right this hlog2
  have h2r : 2 * (eST S T : ℝ) ≤ inDeg (S ∪ T) := by exact_mod_cast h2
  -- `2 d |S| - 2b ≤ (d - D/2)(|S| + |T|)`
  have key : 2 * (d * S.card - b) ≤ (S.card + T.card) * (d - D / 2) := by linarith
  have hdD : 0 < (d : ℝ) - D / 2 := by linarith
  have hS0 : (0 : ℝ) ≤ S.card := by positivity
  set k := (d : ℝ) - D / 2
  set sS : ℝ := (S.card : ℝ)
  set tT : ℝ := (T.card : ℝ)
  have hk : (d : ℝ) / 2 ≤ k := by simp only [k]; linarith
  -- `s (d + D/2) ≥ (1 + D/(2d)) s k`
  have hc : (1 + D / (2 * d)) * k ≤ d + D / 2 := by
    have e : (1 + D / (2 * d)) * k = d - D ^ 2 / (4 * d) := by simp only [k]; field_simp; ring
    rw [e]; have : 0 ≤ D ^ 2 / (4 * d) := by positivity
    linarith
  have h3 : tT * k ≥ (1 + D / (2 * d)) * sS * k - 2 * b := by
    have m1 := mul_le_mul_of_nonneg_left hc hS0
    have e1 : (sS + tT) * k = sS * k + tT * k := by ring
    have e2 : sS * (d + D / 2) = 2 * d * sS - sS * k := by simp only [k]; ring
    have e3 : sS * ((1 + D / (2 * d)) * k) = (1 + D / (2 * d)) * sS * k := by ring
    linarith
  have h4 : tT ≥ (1 + D / (2 * d)) * sS - 2 * b / k := by
    have e : ((1 + D / (2 * d)) * sS - 2 * b / k) * k = (1 + D / (2 * d)) * sS * k - 2 * b := by
      field_simp
    exact le_of_mul_le_mul_right (by rw [e]; linarith) hdD
  have h5 : 2 * b / k ≤ 4 * b / d := by
    rw [div_le_div_iff₀ hdD hdr]; nlinarith
  linarith

end X1362
