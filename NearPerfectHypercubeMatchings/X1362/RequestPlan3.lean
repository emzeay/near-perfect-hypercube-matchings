import X1362.RequestPlan2

/-!
# Planning the requests with a majority axis, and the full plan

`guarded-pure-deletions.md` l. 73–78. If the axis `j₀` marks a majority of
the rows, first send the deficits of the other marked axes to rows marked
`j₀`. Then balance the `j₀` residual over all rows with one flow at fixed
tags. Each unit of this flow moves `-2` on axis `j₀`.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- **The plan with a majority axis.** -/
theorem plan_majority {G : SimpleGraph (Cube d)} {K : ℕ → ℕ} (hO : FlowOracle G K)
    {r : ℕ} (mo : Cube d → Option (Fin m) → ℤ) (n : Cube d → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hev : ∀ x k, Even (mo x k + n x))
    (hsum : ∀ k, ∑ x, mo x k = 0) (mk : Cube d → Option (Fin m)) (z : Cube m) (j₀ : Fin m)
    (hmaj : 2 ^ d < 2 * (univ.filter fun x => mk x = some j₀).card) :
    ∃ c X, PlanOK G mo n mk z (2 * K (2 * r) + 8 * K (8 * r)) c X := by
  classical
  obtain ⟨c₀, hc₀G, hc₀M, hc₀L⟩ := base_plan hO mo n hn hmo hsum z
  have hA : ∑ x, (deficit mo z mk x).natAbs ≤ 2 * r * 2 ^ d := by
    calc ∑ x, (deficit mo z mk x).natAbs ≤ ∑ x, n x := sum_natAbs_deficit_le hmo z mk univ
      _ ≤ ∑ _x : Cube d, 2 * r := sum_le_sum fun x _ => hn x
      _ = 2 * r * 2 ^ d := by rw [sum_const, card_cube]; ring
  -- flow 1: other axes to the majority
  obtain ⟨c₁, dist₁, hc₁G, hc₁L, hd₁0, hd₁S, hc₁src, hc₁rcv, hc₁zero⟩ :=
    side_flow hO mo n hn hmo z mk (fun x => mk x ≠ some j₀) (by
      have e : (univ.filter fun x => ¬ mk x ≠ some j₀) = univ.filter fun x => mk x = some j₀ := by
        ext x; simp
      rw [e]
      have h1 : ∑ x ∈ univ.filter (fun x => mk x ≠ some j₀), (deficit mo z mk x).natAbs ≤
          ∑ x, (deficit mo z mk x).natAbs := sum_le_sum_of_subset (filter_subset _ _)
      have : 2 * r * 2 ^ d ≤ 8 * r * (univ.filter fun x => mk x = some j₀).card := by nlinarith
      omega)
  -- flow 2: balance the axis `j₀`
  set T : Cube m × Cube m := pairTags z j₀ (z j₀)
  have hT : ∀ k, unitMom T.1 k - unitMom T.2 k = if k = some j₀ then -2 else 0 := by
    intro k
    rw [pairTags_eff]
    by_cases hk : k = some j₀
    · rw [if_pos hk, if_pos hk]; cases hz : z j₀ <;> simp [zsgn]
    · rw [if_neg hk, if_neg hk]
  set b₂ : Cube d → ℤ := fun x => resid mo z x j₀ / 2
  have hb₂ : ∀ x, 2 * b₂ x = resid mo z x j₀ := by
    intro x; obtain ⟨a, ha⟩ := resid_even hev z x j₀; simp only [b₂]; rw [ha]; omega
  have hb₂0 : ∑ x, b₂ x = 0 := by
    have : ∑ x, 2 * b₂ x = 0 := by simp_rw [hb₂]; exact resid_sum hsum z j₀
    rw [← mul_sum] at this; omega
  have hb₂B : ∀ x, |b₂ x| ≤ (8 * r : ℕ) := by
    intro x
    have h1 := resid_abs hmo z x j₀; have := hn x
    have h2 := hb₂ x
    rw [abs_le] at h1 ⊢; push_cast; constructor <;> omega
  obtain ⟨c₂, hc₂G, hc₂L, paths, hsrc, hlast, hmom⟩ :=
    correction_flow hO (8 * r) b₂ hb₂0 hb₂B (fun _ => T.1) (fun _ => T.2)
  have hc₂M : ∀ x k, netMom c₂ x k = b₂ x * (if k = some j₀ then -2 else 0) := by
    intro x k
    rw [hmom, correction_eff_const (hlast x) (e := if k = some j₀ then -2 else 0)
      (fun s => by unfold unitEff; exact hT k)]
    unfold unitEff; rw [hT k]
    have := Int.toNat_sub_toNat_neg (b₂ x)
    rw [← sub_mul]; push_cast [this]; rfl
  set X := univ.filter fun x => n x ≠ 0 ∨ dist₁ x ≠ 0
  refine ⟨c₀ + c₁ + c₂, X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y t h
    simp only [Pi.add_apply] at h
    rcases Nat.eq_zero_or_pos (c₀ x y t) with h0 | h0
    · rcases Nat.eq_zero_or_pos (c₁ x y t) with h1 | h1
      · obtain ⟨hG, s, -, ht⟩ := hc₂G x y t (by omega)
        refine ⟨hG, ?_⟩
        obtain ⟨m1, m2⟩ := pairTags_mem z j₀ (z j₀)
        rcases ht with rfl | rfl
        · exact m1
        · exact m2
      · exact hc₁G x y t h1
    · obtain ⟨hG, ht⟩ := hc₀G x y t h0; exact ⟨hG, Or.inl ht⟩
  · intro x
    rw [sum_moment_resid hc₀M, (base_moments hc₀M x).1, hc₂M]
    have h1 : netMom c₁ x none = 0 := by
      by_cases hs : mk x ≠ some j₀
      · rw [hc₁src x none hs, selEff_none]; ring
      · exact hc₁rcv x none hs fun s _ _ => selEff_none z mk (deficit mo z mk) s
    rw [h1]; simp
  · intro x j hj
    rw [sum_moment_resid hc₀M, (base_moments hc₀M x).2 j, hc₂M]
    by_cases hjj : j = j₀
    · subst hjj
      have h1 : netMom c₁ x (some j) = 0 := by
        apply hc₁rcv x _ (by simpa using hj)
        intro s hs _; exact selEff_other z mk _ s hs
      rw [h1, if_pos rfl, ← hb₂ x]; ring
    · have hs : mk x ≠ some j₀ := by rw [hj]; exact fun h => hjj (Option.some.inj h)
      rw [hc₁src x _ hs, selEff_axis z mk _ x hj, ← deficit_two hev z mk hj,
        if_neg (fun h => hjj (Option.some.inj h))]
      ring
  · intro x hx k
    simp only [X, mem_filter, mem_univ, true_and, not_or, not_not] at hx
    obtain ⟨hn0, h1⟩ := hx
    have hδ0 : deficit mo z mk x = 0 := by
      have := deficit_abs hmo z mk x; rw [hn0] at this; simpa using this
    have hb0 : b₂ x = 0 := by
      have := hb₂ x; rw [resid_zero hmo hn0] at this; omega
    rw [sum_moment_resid hc₀M, hc₀M, mo_zero hmo hn0, mo_zero hmo hn0, hc₂M, hb0]
    have e1 : netMom c₁ x k = 0 := by
      by_cases hs : mk x ≠ some j₀
      · rw [hc₁src x k hs, hδ0]; simp
      · exact hc₁zero x k hs h1
    rw [e1]; ring
  · have hX : X ⊆ (univ.filter fun x => n x ≠ 0) ∪ (univ.filter fun x => dist₁ x ≠ 0) := by
      intro x hx
      simp only [X, mem_filter, mem_univ, true_and] at hx
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have u1 := card_le_card hX
    have u2 := card_union_le (univ.filter fun x => n x ≠ 0) (univ.filter fun x => dist₁ x ≠ 0)
    have c1 := card_pos_le_sum n
    have c2 := card_pos_le_sum dist₁
    have e1 : ∑ x, dist₁ x = ∑ x ∈ univ.filter (fun x => mk x ≠ some j₀),
        (deficit mo z mk x).natAbs := hd₁S
    have h1 : ∑ x ∈ univ.filter (fun x => mk x ≠ some j₀), (deficit mo z mk x).natAbs ≤
        ∑ x, (deficit mo z mk x).natAbs := sum_le_sum_of_subset (filter_subset _ _)
    have ht := sum_natAbs_deficit_le hmo z mk univ
    omega
  · intro x
    rw [load_add, load_add]
    have := hc₀L x; have := hc₁L x; have := hc₂L x
    omega

/-- **The request plan** (l. 30–96). -/
theorem request_plan {G : SimpleGraph (Cube d)} {K : ℕ → ℕ} (hO : FlowOracle G K) (hd : 1 ≤ d)
    {r : ℕ} (mo : Cube d → Option (Fin m) → ℤ) (n : Cube d → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hev : ∀ x k, Even (mo x k + n x))
    (hsum : ∀ k, ∑ x, mo x k = 0) (mk : Cube d → Option (Fin m)) (z : Cube m) :
    ∃ c X, PlanOK G mo n mk z (2 * K (2 * r) + 8 * K (8 * r)) c X := by
  classical
  by_cases h : ∃ j₀, 2 ^ d < 2 * (univ.filter fun x => mk x = some j₀).card
  · obtain ⟨j₀, hj⟩ := h
    exact plan_majority hO mo n hn hmo hev hsum mk z j₀ hj
  · push Not at h
    exact plan_noMajority hO hd mo n hn hmo hev hsum mk z h

end X1362
