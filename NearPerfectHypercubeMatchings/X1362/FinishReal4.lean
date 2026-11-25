import X1362.FinishReal3

/-!
# Directed finish: repair bookkeeping

For each surviving row `x` and unmarked axis `i`, let `μ` be the moment of
the original faults and the crossing labels on `i`. The repairs used there
are the first `|μ|/2` repair requests of the phase whose rung moment has the
sign opposite to `μ`. Their total moment on `i` is `-μ`, and they add
nothing elsewhere.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ} {U : Finset (Cube d)} {c : ReqCntG (SurvRow U) m} {mk : Cube d → Option (Fin m)}
  {Rep : ℕ}

lemma card_fin_lt {R n : ℕ} (h : n ≤ R) : ((univ : Finset (Fin R)).filter fun k => k.val < n).card = n := by
  have : ((univ : Finset (Fin R)).filter fun k => k.val < n).map Fin.valEmbedding = range n := by
    ext a; simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact hk
    · intro ha; exact ⟨⟨a, by omega⟩, ha, rfl⟩
  rw [← card_map, this, card_range]

/-- The phase giving repair moments of sign opposite to `μ`. -/
def needPhase (x : Cube d) (μ : ℤ) : Bool := decide ((psgn x = 1) ↔ μ < 0)

lemma needPhase_eff (x : Cube d) {μ : ℤ} (hμ : Even μ) :
    ((μ.natAbs / 2 : ℕ) : ℤ) * (2 * (psgn x * (if needPhase x μ then 1 else -1))) = -μ := by
  obtain ⟨a, rfl⟩ := hμ
  have h2 : ((a + a).natAbs / 2 : ℕ) = a.natAbs := by omega
  rw [h2]
  unfold needPhase
  rcases psgn_cases x with hx | hx <;> rw [hx]
  · by_cases ha : a + a < 0
    · simp only [ha, iff_true, decide_true, if_true]
      have : (a.natAbs : ℤ) = -a := by omega
      rw [this]; ring
    · have : (a.natAbs : ℤ) = a := by omega
      rw [this]; simp [ha]; ring
  · by_cases ha : a + a < 0
    · have hne : ¬ ((-1 : ℤ) = 1) := by norm_num
      simp only [hne, ha, false_iff, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      have : (a.natAbs : ℤ) = -a := by omega
      rw [this]; ring
    · have hne : ¬ ((-1 : ℤ) = 1) := by norm_num
      simp only [hne, ha, false_iff, not_false_eq_true, decide_true, if_true]
      have : (a.natAbs : ℤ) = a := by omega
      rw [this]; ring

end X1362
