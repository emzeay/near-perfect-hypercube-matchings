import X1362.PlanTools

/-!
# Planning the requests: the base flow and the case without a majority axis

`guarded-pure-deletions.md` l. 30–96.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- The requirements on a request plan. -/
def PlanOK (G : SimpleGraph (Cube d)) (mo : Cube d → Option (Fin m) → ℤ) (n : Cube d → ℕ)
    (mk : Cube d → Option (Fin m)) (z : Cube m) (L : ℕ) (c : ReqCnt d m) (X : Finset (Cube d)) :
    Prop :=
  (∀ x y t, 0 < c x y t → G.Adj x y ∧ (t = z ∨ ∃ i, t = flip i z)) ∧
  (∀ x, mo x none + netMom c x none = 0) ∧
  (∀ x j, mk x = some j → mo x (some j) + netMom c x (some j) = 0) ∧
  (∀ x, x ∉ X → ∀ k, mo x k + netMom c x k = 0) ∧
  X.card ≤ 2 * ∑ x, n x ∧
  (∀ x, load c x ≤ L)

/-- **The base flow** (l. 37–44): demands `b_x = -μ_x(∅)` at tag `z`. -/
theorem base_plan {G : SimpleGraph (Cube d)} {K : ℕ → ℕ} (hO : FlowOracle G K) {r : ℕ}
    (mo : Cube d → Option (Fin m) → ℤ) (n : Cube d → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hsum : ∀ k, ∑ x, mo x k = 0) (z : Cube m) :
    ∃ c₀ : ReqCnt d m, (∀ x y t, 0 < c₀ x y t → G.Adj x y ∧ t = z) ∧
      (∀ x k, netMom c₀ x k = - mo x none * unitMom z k) ∧ (∀ x, load c₀ x ≤ 2 * K (2 * r)) := by
  obtain ⟨g, hgG, hgd, hgK⟩ := hO (2 * r) (fun x => - mo x none)
    (by rw [sum_neg_distrib, hsum, neg_zero])
    (fun x => by rw [abs_neg]; have := hmo x none; have := hn x; push_cast; omega)
  refine ⟨flowCnt g z, ?_, ?_, ?_⟩
  · intro x y t h
    unfold flowCnt at h
    split_ifs at h with ht
    · exact ⟨hgG x y h, ht⟩
    · exact absurd h (lt_irrefl 0)
  · intro x k; rw [netMom_flowCnt, hgd x]
  · intro x; rw [load_flowCnt]; have := hgK x; omega

lemma unitMom_none (t : Cube m) : unitMom t none = 1 := rfl
lemma unitMom_some (t : Cube m) (i : Fin m) : unitMom t (some i) = zsgn (t i) := rfl

/-- The moments after the base flow. -/
lemma base_moments {mo : Cube d → Option (Fin m) → ℤ} {z : Cube m} {c₀ : ReqCnt d m}
    (hc : ∀ x k, netMom c₀ x k = - mo x none * unitMom z k) (x : Cube d) :
    mo x none + netMom c₀ x none = 0 ∧ ∀ i, mo x (some i) + netMom c₀ x (some i) = resid mo z x i := by
  refine ⟨by rw [hc, unitMom_none]; ring, fun i => ?_⟩
  rw [hc, unitMom_some]; unfold resid; ring

lemma mo_zero {mo : Cube d → Option (Fin m) → ℤ} {n : Cube d → ℕ} (hmo : ∀ x k, |mo x k| ≤ n x)
    {x : Cube d} (hx : n x = 0) (k : Option (Fin m)) : mo x k = 0 := by
  have := hmo x k; rw [hx] at this; simpa using this

lemma sum_natAbs_deficit_le {mo : Cube d → Option (Fin m) → ℤ} {n : Cube d → ℕ}
    (hmo : ∀ x k, |mo x k| ≤ n x) (z : Cube m) (mk : Cube d → Option (Fin m)) (S : Finset (Cube d)) :
    ∑ x ∈ S, (deficit mo z mk x).natAbs ≤ ∑ x ∈ S, n x :=
  sum_le_sum fun x _ => by
    have h1 := deficit_abs hmo z mk x
    have h2 : ((deficit mo z mk x).natAbs : ℤ) = |deficit mo z mk x| := Int.natCast_natAbs _
    omega

/-- A one-sided correction flow: sources `src` with their deficits, receivers
`¬ src` with capacity `8r`. -/
theorem side_flow {G : SimpleGraph (Cube d)} {K : ℕ → ℕ} (hO : FlowOracle G K) {r : ℕ}
    (mo : Cube d → Option (Fin m) → ℤ) (n : Cube d → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (z : Cube m) (mk : Cube d → Option (Fin m))
    (src : Cube d → Prop) [DecidablePred src]
    (hroom : ∑ x ∈ univ.filter src, (deficit mo z mk x).natAbs ≤
      8 * r * (univ.filter fun x => ¬ src x).card) :
    ∃ (c : ReqCnt d m) (dist : Cube d → ℕ),
      (∀ x y t, 0 < c x y t → G.Adj x y ∧ (t = z ∨ ∃ i, t = flip i z)) ∧
      (∀ x, load c x ≤ 4 * K (8 * r)) ∧
      (∀ x, src x → dist x = 0) ∧
      ∑ x, dist x = ∑ x ∈ univ.filter src, (deficit mo z mk x).natAbs ∧
      (∀ x k, src x → netMom c x k = ((deficit mo z mk x).natAbs : ℤ) * selEff z mk (deficit mo z mk) x k) ∧
      (∀ x k, ¬ src x → (∀ s, src s → deficit mo z mk s ≠ 0 → selEff z mk (deficit mo z mk) s k = 0) →
        netMom c x k = 0) ∧
      (∀ x k, ¬ src x → dist x = 0 → netMom c x k = 0) := by
  classical
  set δ := deficit mo z mk
  obtain ⟨dist, hd0, hdC, hdS⟩ := exists_dist (univ.filter fun x => ¬ src x) (8 * r) _ hroom
  set b : Cube d → ℤ := fun x => if src x then ((δ x).natAbs : ℤ) else - (dist x : ℤ) with hb
  have hbx : ∀ x, b x = (if src x then ((δ x).natAbs : ℤ) else 0) - dist x := by
    intro x
    by_cases h : src x
    · simp only [hb, if_pos h, hd0 x (by simp [h]), Nat.cast_zero, sub_zero]
    · simp only [hb, if_neg h, zero_sub]
  have hb0 : ∑ x, b x = 0 := by
    simp_rw [hbx]
    rw [sum_sub_distrib, ← sum_filter]
    have e : (∑ x, (dist x : ℤ)) = ((∑ x ∈ univ.filter src, (δ x).natAbs : ℕ) : ℤ) := by
      rw [← hdS]; push_cast; rfl
    rw [e]; push_cast; ring
  have hB : ∀ x, |b x| ≤ (8 * r : ℕ) := by
    intro x
    by_cases h : src x
    · simp only [hb, if_pos h]
      have h1 : |δ x| ≤ n x := deficit_abs hmo z mk x
      have := hn x
      have h2 : ((δ x).natAbs : ℤ) = |δ x| := Int.natCast_natAbs _
      rw [abs_of_nonneg (by positivity)]; push_cast; omega
    · simp only [hb, if_neg h, abs_neg, Nat.abs_cast]; exact_mod_cast hdC x
  obtain ⟨c, hcG, hcL, paths, hsrc, hlast, hmom⟩ := correction_flow hO (8 * r) b hb0 hB
    (fun s => (selTags z mk δ s).1) (fun s => (selTags z mk δ s).2)
  refine ⟨c, dist, ?_, hcL, fun x hx => hd0 x (by simp [hx]), hdS, ?_, ?_, ?_⟩
  · intro x y t h
    obtain ⟨hG, s, -, ht⟩ := hcG x y t h
    refine ⟨hG, ?_⟩
    obtain ⟨h1, h2⟩ := selTags_mem z mk δ s
    rcases ht with rfl | rfl
    · exact h1
    · exact h2
  · intro x k hx
    rw [hmom, correction_eff_of_nonneg (hlast x) (by simp only [hb, if_pos hx]; positivity)]
    simp only [hb, if_pos hx, Int.toNat_natCast, sub_zero]
  · intro x k hx hk
    rw [hmom, correction_eff_of_src hsrc ?_ x]
    · have : (b x).toNat = 0 := by simp only [hb, if_neg hx]; omega
      rw [this]; simp
    · intro s hs
      by_cases h : src s
      · apply hk s h
        intro h0
        simp only [hb, if_pos h, h0] at hs; simp at hs
      · simp only [hb, if_neg h] at hs; omega
  · intro x k hx h0
    rw [hmom, correction_eff_of_nonneg (hlast x) (by simp only [hb, if_neg hx, h0]; simp)]
    simp only [hb, if_neg hx, h0]; simp

end X1362
