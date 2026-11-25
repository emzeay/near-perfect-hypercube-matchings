import X1362.Entropy2

/-!
# Net weights of a law

`X1362-proof.md` l. 1972–1983. Under the predictor of a law `ν`, the
outward weight of a tag `x` in direction `i` is `wt (pred ν i x) (x i)`; its
inward weight is the outward weight of `flip i x`, which has the same prefix
and the complementary bit. The net weight is their difference. With its own
predictor a law has expected net weight `1 - H₂(pred)` in each direction, so
the total expected net weight is `d - H(μ)` (`own_net`).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- The net weight of tag `x` in direction `i` under the predictor of `ν`. -/
noncomputable def netW (ν : Cube d → ℝ) (i : Fin d) (x : Cube d) : ℝ :=
  wt (pred ν i x) (x i) - wt (pred ν i x) (!x i)

lemma pre_flip (i : Fin d) (x : Cube d) : Pre i x (flip i x) := by
  intro j hj
  have : j ≠ i := fun h => by rw [h] at hj; exact lt_irrefl _ hj
  unfold flip; simp [this]

/-- The inward weight at `x` is the outward weight of `flip i x`. -/
lemma inward_eq (ν : Cube d → ℝ) (i : Fin d) (x : Cube d) :
    wt (pred ν i (flip i x)) (flip i x i) = wt (pred ν i x) (!x i) := by
  rw [← pred_congr (pre_flip i x)]; unfold flip; simp

lemma abs_netW_le {ν : Cube d → ℝ} (hν : ∀ x, 0 ≤ ν x) (i : Fin d) (x : Cube d) : |netW ν i x| ≤ 1 := by
  unfold netW
  have h0 := pred_nonneg hν i x
  have h1 := pred_le_one hν i x
  have a := wt_nonneg h0 h1 (x i); have b := wt_le_one h0 h1 (x i)
  have c := wt_nonneg h0 h1 (!x i); have e := wt_le_one h0 h1 (!x i)
  rw [abs_le]; constructor <;> linarith

open Classical in
/-- **The own-law net weight.** -/
theorem own_net {μ : Cube d → ℝ} (hμ : IsLaw μ) :
    ∑ x, μ x * ∑ i : Fin d, netW μ i x = d - ent μ := by
  rw [chain_rule hμ]
  simp only [mul_sum]
  rw [sum_comm]
  have hd : (d : ℝ) = ∑ _i : Fin d, ∑ x, μ x := by simp [hμ.sum_one]
  rw [hd, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  rw [tower μ hμ.nonneg i, ← sum_sub_distrib]
  apply sum_congr rfl; intro x _
  rw [show μ x - μ x * H2 (pred μ i x) = μ x * (1 - H2 (pred μ i x)) by ring]
  rcases (pmass_nonneg hμ.nonneg i x).eq_or_lt with hm | hm
  · -- a class of mass zero: `μ x = 0`
    have : μ x = 0 := le_antisymm (hm ▸ le_pmass hμ.nonneg i x) (hμ.nonneg x)
    rw [this, zero_mul, zero_mul]
  · congr 1
    set p := pred μ i x
    have hS1 : ∑ y ∈ (preCls i x).filter (fun y => y i = true), μ y = p * pmass μ i x := by
      simp only [p, pred]; rw [div_mul_cancel₀ _ hm.ne']
    have hS0 : ∑ y ∈ (preCls i x).filter (fun y => ¬ y i = true), μ y = (1 - p) * pmass μ i x := by
      have := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true) μ
      rw [sub_mul, one_mul, ← hS1]; unfold pmass; linarith
    have hsplit := sum_filter_add_sum_filter_not (preCls i x) (fun y => y i = true)
      (fun y => μ y * netW μ i y)
    have hT : ∑ y ∈ (preCls i x).filter (fun y => y i = true), μ y * netW μ i y =
        p * pmass μ i x * (wt p true - wt p false) := by
      rw [← hS1, sum_mul]; apply sum_congr rfl; intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      have : pred μ i y = p := pred_congr (pre_symm (mem_filter.mp hy1).2)
      unfold netW; rw [this, hy2]; rfl
    have hF : ∑ y ∈ (preCls i x).filter (fun y => ¬ y i = true), μ y * netW μ i y =
        (1 - p) * pmass μ i x * (wt p false - wt p true) := by
      rw [← hS0, sum_mul]; apply sum_congr rfl; intro y hy
      obtain ⟨hy1, hy2⟩ := mem_filter.mp hy
      have : pred μ i y = p := pred_congr (pre_symm (mem_filter.mp hy1).2)
      have hb : y i = false := by simpa using hy2
      unfold netW; rw [this, hb]; rfl
    rw [← hsplit, hT, hF]
    have hnet := wt_net (pred_nonneg hμ.nonneg i x) (pred_le_one hμ.nonneg i x)
    field_simp
    linarith

end X1362
