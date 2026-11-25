import X1362.RequestPlan1

/-!
# Planning the requests without a majority axis

`guarded-pure-deletions.md` l. 66–72 and `packet-transport.md` l. 94–101.
Group the rows by marked axis, with unmarked rows as singletons. Split the
groups into two sides, each with at least a quarter of the rows
(`quarter_split`). Each side sends its marked deficits to receivers on the
other side, so every receiver has a different marked axis.
-/

namespace X1362

open Finset

variable {d m : ℕ}

/-- The group key of a row: its marked axis, or the row itself. -/
def groupKey (mk : Cube d → Option (Fin m)) (x : Cube d) : Fin m ⊕ Cube d :=
  match mk x with
  | some j => Sum.inl j
  | none => Sum.inr x

lemma groupKey_eq_inl {mk : Cube d → Option (Fin m)} {x : Cube d} {j : Fin m} :
    groupKey mk x = Sum.inl j ↔ mk x = some j := by
  unfold groupKey
  rcases h : mk x with _ | j' <;> simp

lemma sum_moment_resid {mo : Cube d → Option (Fin m) → ℤ} {z : Cube m} {c₀ : ReqCnt d m}
    (hc : ∀ x k, netMom c₀ x k = - mo x none * unitMom z k) (c₁ c₂ : ReqCnt d m) (x : Cube d)
    (k : Option (Fin m)) :
    mo x k + netMom (c₀ + c₁ + c₂) x k = (mo x k + netMom c₀ x k) + netMom c₁ x k + netMom c₂ x k := by
  rw [netMom_add, netMom_add]; ring

/-- **The plan without a majority axis.** -/
theorem plan_noMajority {G : SimpleGraph (Cube d)} {K : ℕ → ℕ} (hO : FlowOracle G K) (hd : 1 ≤ d)
    {r : ℕ} (mo : Cube d → Option (Fin m) → ℤ) (n : Cube d → ℕ) (hn : ∀ x, n x ≤ 2 * r)
    (hmo : ∀ x k, |mo x k| ≤ n x) (hev : ∀ x k, Even (mo x k + n x))
    (hsum : ∀ k, ∑ x, mo x k = 0) (mk : Cube d → Option (Fin m)) (z : Cube m)
    (hnomaj : ∀ j, 2 * (univ.filter fun x => mk x = some j).card ≤ 2 ^ d) :
    ∃ c X, PlanOK G mo n mk z (2 * K (2 * r) + 8 * K (8 * r)) c X := by
  classical
  obtain ⟨c₀, hc₀G, hc₀M, hc₀L⟩ := base_plan hO mo n hn hmo hsum z
  -- the two sides
  set sz : Fin m ⊕ Cube d → ℕ := fun k => (univ.filter fun x => groupKey mk x = k).card
  have hsz : ∑ k, sz k = 2 ^ d := by
    rw [← card_cube d]
    exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (groupKey mk x))).symm
  have hhalf : ∀ k ∈ (univ : Finset (Fin m ⊕ Cube d)), 2 * sz k ≤ ∑ j ∈ univ, sz j := by
    intro k _
    rw [hsz]
    rcases k with j | x
    · have : sz (Sum.inl j) = (univ.filter fun x => mk x = some j).card := by
        simp only [sz, groupKey_eq_inl]
      rw [this]; exact hnomaj j
    · have : sz (Sum.inr x) ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        simp only [mem_filter, mem_univ, true_and] at ha hb
        unfold groupKey at ha hb
        rcases h1 : mk a with _ | j <;> rcases h2 : mk b with _ | j' <;> simp_all
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
  obtain ⟨T, -, hT1, hT2⟩ := quarter_split univ sz hhalf
  rw [hsz] at hT1 hT2
  set side : Cube d → Prop := fun x => groupKey mk x ∈ T with hside
  have hcardT : (univ.filter side).card = ∑ k ∈ T, sz k := by
    exact card_eq_sum_card_fiberwise (fun x hx => (mem_filter.mp hx).2) |>.trans
      (sum_congr rfl fun k hk => by
        congr 1; ext x; simp only [mem_filter, mem_univ, true_and, side]
        constructor
        · rintro ⟨-, h⟩; exact h
        · intro h; exact ⟨h ▸ hk, h⟩)
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Cube d))) side
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsplit
  have hA : ∑ x, (deficit mo z mk x).natAbs ≤ 2 * r * 2 ^ d := by
    calc ∑ x, (deficit mo z mk x).natAbs ≤ ∑ x, n x := sum_natAbs_deficit_le hmo z mk univ
      _ ≤ ∑ _x : Cube d, 2 * r := sum_le_sum fun x _ => hn x
      _ = 2 * r * 2 ^ d := by rw [sum_const, card_cube]; ring
  have hsub1 : ∑ x ∈ univ.filter side, (deficit mo z mk x).natAbs ≤ ∑ x, (deficit mo z mk x).natAbs :=
    sum_le_sum_of_subset (filter_subset _ _)
  have hsub2 : ∑ x ∈ univ.filter (fun x => ¬ side x), (deficit mo z mk x).natAbs ≤ ∑ x, (deficit mo z mk x).natAbs :=
    sum_le_sum_of_subset (filter_subset _ _)
  -- flow from side to the other side
  obtain ⟨c₁, dist₁, hc₁G, hc₁L, hd₁0, hd₁S, hc₁src, hc₁rcv, hc₁zero⟩ :=
    side_flow hO mo n hn hmo z mk side (by
      have : 4 * (univ.filter fun x => ¬ side x).card ≥ 2 ^ d := by omega
      have : 2 * r * 2 ^ d ≤ 8 * r * (univ.filter fun x => ¬ side x).card := by nlinarith
      omega)
  obtain ⟨c₂, dist₂, hc₂G, hc₂L, hd₂0, hd₂S, hc₂src, hc₂rcv, hc₂zero⟩ :=
    side_flow hO mo n hn hmo z mk (fun x => ¬ side x) (by
      have e : (univ.filter fun x => ¬ ¬ side x) = univ.filter side := by
        ext x; simp
      rw [e]
      have : 4 * (univ.filter side).card ≥ 2 ^ d := by omega
      have : 2 * r * 2 ^ d ≤ 8 * r * (univ.filter side).card := by nlinarith
      omega)
  set X := univ.filter fun x => n x ≠ 0 ∨ dist₁ x ≠ 0 ∨ dist₂ x ≠ 0
  refine ⟨c₀ + c₁ + c₂, X, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y t h
    simp only [Pi.add_apply] at h
    rcases Nat.eq_zero_or_pos (c₀ x y t) with h0 | h0
    · rcases Nat.eq_zero_or_pos (c₁ x y t) with h1 | h1
      · exact hc₂G x y t (by omega)
      · exact hc₁G x y t h1
    · obtain ⟨hG, ht⟩ := hc₀G x y t h0; exact ⟨hG, Or.inl ht⟩
  · intro x
    rw [sum_moment_resid hc₀M, (base_moments hc₀M x).1]
    have h1 : netMom c₁ x none = 0 := by
      by_cases hs : side x
      · rw [hc₁src x none hs, selEff_none]; ring
      · exact hc₁rcv x none hs fun s _ _ => selEff_none z mk (deficit mo z mk) s
    have h2 : netMom c₂ x none = 0 := by
      by_cases hs : ¬ side x
      · rw [hc₂src x none hs, selEff_none]; ring
      · exact hc₂rcv x none hs fun s _ _ => selEff_none z mk (deficit mo z mk) s
    rw [h1, h2]; ring
  · intro x j hj
    rw [sum_moment_resid hc₀M, (base_moments hc₀M x).2 j, ← deficit_two hev z mk hj]
    have hax := selEff_axis z mk (deficit mo z mk) x hj
    by_cases hs : side x
    · rw [hc₁src x _ hs, hax]
      have : netMom c₂ x (some j) = 0 := by
        apply hc₂rcv x _ (by simpa using hs)
        intro s hs' _
        apply selEff_other
        intro hsj
        apply hs'
        simp only [side] at hs ⊢
        rw [groupKey_eq_inl.mpr hsj]; rw [groupKey_eq_inl.mpr hj] at hs; exact hs
      rw [this]; ring
    · rw [hc₂src x _ hs, hax]
      have : netMom c₁ x (some j) = 0 := by
        apply hc₁rcv x _ hs
        intro s hs' _
        apply selEff_other
        intro hsj
        apply hs
        simp only [side] at hs' ⊢
        rw [groupKey_eq_inl.mpr hj]; rw [groupKey_eq_inl.mpr hsj] at hs'; exact hs'
      rw [this]; ring
  · intro x hx k
    simp only [X, mem_filter, mem_univ, true_and, not_or, not_not] at hx
    obtain ⟨hn0, h1, h2⟩ := hx
    have hδ0 : deficit mo z mk x = 0 := by
      have := deficit_abs hmo z mk x; rw [hn0] at this; simpa using this
    rw [sum_moment_resid hc₀M, hc₀M, mo_zero hmo hn0, mo_zero hmo hn0]
    have e1 : netMom c₁ x k = 0 := by
      by_cases hs : side x
      · rw [hc₁src x k hs, hδ0]; simp
      · exact hc₁zero x k hs h1
    have e2 : netMom c₂ x k = 0 := by
      by_cases hs : ¬ side x
      · rw [hc₂src x k hs, hδ0]; simp
      · exact hc₂zero x k hs h2
    rw [e1, e2]; ring
  · -- the exceptional rows
    have hX : X ⊆ (univ.filter fun x => n x ≠ 0) ∪ (univ.filter fun x => dist₁ x ≠ 0) ∪
        (univ.filter fun x => dist₂ x ≠ 0) := by
      intro x hx
      simp only [X, mem_filter, mem_univ, true_and] at hx
      simp only [mem_union, mem_filter, mem_univ, true_and]
      tauto
    have u1 := card_le_card hX
    have u2 := card_union_le ((univ.filter fun x => n x ≠ 0) ∪ (univ.filter fun x => dist₁ x ≠ 0))
      (univ.filter fun x => dist₂ x ≠ 0)
    have u3 := card_union_le (univ.filter fun x => n x ≠ 0) (univ.filter fun x => dist₁ x ≠ 0)
    have c1 := card_pos_le_sum n
    have c2 := card_pos_le_sum dist₁
    have c3 := card_pos_le_sum dist₂
    have hs := sum_filter_add_sum_filter_not (s := (univ : Finset (Cube d))) side
      fun x => (deficit mo z mk x).natAbs
    have ht := sum_natAbs_deficit_le hmo z mk univ
    have e1 : ∑ x, dist₁ x = ∑ x ∈ univ.filter (fun x => side x), (deficit mo z mk x).natAbs := hd₁S
    have e2 : ∑ x, dist₂ x = ∑ x ∈ univ.filter (fun x => ¬ side x), (deficit mo z mk x).natAbs := hd₂S
    omega
  · intro x
    rw [load_add, load_add]
    have := hc₀L x; have := hc₁L x; have := hc₂L x
    omega

end X1362
