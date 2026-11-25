import X1362.T14Net

/-!
# The slab balance identity

`X1362-proof.md` l. 3115–3122. For a graph `G ≤ labG d`, the parity-signed
sum of degrees over one slab counts only the column edges leaving the slab:
transverse edges join labels of opposite parity in the same slab and cancel
(**`slab_signed_deg`**). The signed number of labels of a slab is zero
(`slab_signed_card`).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

open Classical in
/-- **Signed degrees in a slab.** -/
theorem slab_signed_deg (G : SimpleGraph (Lab d)) (hG : G ≤ labG d) (s : Bool) :
    ∑ v ∈ univ.filter (fun v : Lab d => v.1 = s), sig v * ((univ.filter fun w => G.Adj v w).card : ℝ) =
      ∑ v ∈ univ.filter (fun v : Lab d => v.1 = s), sig v * ((univ.filter fun w => G.Adj v w ∧ w.1 ≠ s).card : ℝ) := by
  set S := univ.filter fun v : Lab d => v.1 = s
  have hsplit : ∀ v, ((univ.filter fun w => G.Adj v w).card : ℝ) =
      ((univ.filter fun w => G.Adj v w ∧ w.1 = s).card : ℝ) + ((univ.filter fun w => G.Adj v w ∧ w.1 ≠ s).card : ℝ) := by
    intro v
    have := card_filter_add_card_filter_not (s := univ.filter fun w => G.Adj v w) (fun w => w.1 = s)
    rw [filter_filter, filter_filter] at this
    exact_mod_cast this.symm
  simp only [hsplit, mul_add, sum_add_distrib]
  -- the inner part cancels
  have hzero : ∑ v ∈ S, sig v * ((univ.filter fun w => G.Adj v w ∧ w.1 = s).card : ℝ) = 0 := by
    have : ∑ v ∈ S, sig v * ((univ.filter fun w => G.Adj v w ∧ w.1 = s).card : ℝ) =
        ∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then sig v else 0) := by
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      have : S.filter (fun w => G.Adj v w) = univ.filter fun w => G.Adj v w ∧ w.1 = s := by
        ext w; simp [S, and_comm]
      rw [this]
    rw [this]
    have hswap : ∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then sig v else 0) =
        ∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then sig w else 0) := by
      rw [sum_comm]; exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by
        by_cases h : G.Adj w v
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    have hneg : ∀ v w, G.Adj v w → sig w = - sig v := by
      intro v w h
      have hl := lpar_adj (hG h)
      unfold sig
      have h2 : (1 : ZMod 2) + 1 = 0 := by decide
      rcases lpar_cases v with h0 | h0 <;> rw [hl, h0] <;> simp [h2]
    have : ∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then sig w else 0) =
        -∑ v ∈ S, ∑ w ∈ S, (if G.Adj v w then sig v else 0) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun v _ => by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun w _ => by
          by_cases h : G.Adj v w
          · rw [if_pos h, if_pos h, hneg v w h]
          · rw [if_neg h, if_neg h, neg_zero]
    linarith
  rw [hzero, zero_add]

end ErasedChart

end X1362
