import X1362.RepairGrowth

/-!
# The cut inequality of the diffuse repair

`repair-and-row-closure.md` l. 148–184 (`X1362-proof.md` l. 3315–3351). For
sources `S` and targets `T` on the two live shores (size `Nl` each), with
`κ = K / L0`,
`G(S, T) = |T| + κ e(S, T̄) - |S| ≥ q min(|S|, Nl - |S|)`.
* `cut_of_assign`: a fractional assignment from `S` with demand `dem`,
  target caps one and arc caps `κ` gives `dem |S| ≤ |T| + κ e(S, T̄)`.
* `repair_cut`: the case analysis (small sources, small target complement,
  cardinality, the forward-cut bound, degree regularity).
-/

namespace X1362

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The cut test for a fractional assignment.** -/
theorem cut_of_assign (H : SimpleGraph V) (S T : Finset V) (g : V → V → ℝ) {dem κ : ℝ}
    (hg0 : ∀ u v, 0 ≤ g u v) (hgκ : ∀ u v, g u v ≤ κ) (hsupp : ∀ u v, g u v ≠ 0 → H.Adj u v)
    (hdem : ∀ u ∈ S, dem ≤ ∑ v, g u v) (hcap : ∀ v, ∑ u ∈ S, g u v ≤ 1) :
    dem * S.card ≤ T.card + κ * eB H S T := by
  have h1 : dem * S.card ≤ ∑ u ∈ S, ∑ v, g u v := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hdem
  have h2 : ∑ u ∈ S, ∑ v, g u v = ∑ u ∈ S, ∑ v ∈ T, g u v + ∑ u ∈ S, ∑ v ∈ Tᶜ, g u v := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro u _; exact (sum_add_sum_compl T _).symm
  have h3 : ∑ u ∈ S, ∑ v ∈ T, g u v ≤ T.card := by
    rw [sum_comm]
    calc ∑ v ∈ T, ∑ u ∈ S, g u v ≤ ∑ _v ∈ T, (1 : ℝ) := sum_le_sum fun v _ => hcap v
      _ = T.card := by simp
  have h4 : ∑ u ∈ S, ∑ v ∈ Tᶜ, g u v ≤ κ * eB H S T := by
    unfold eB; push_cast; rw [mul_sum]
    apply sum_le_sum; intro u _
    calc ∑ v ∈ Tᶜ, g u v = ∑ v ∈ univ.filter (fun w => H.Adj u w ∧ w ∉ T), g u v := by
          symm; apply sum_subset
          · intro v hv; exact mem_compl.mpr (mem_filter.mp hv).2.2
          · intro v hv hv'
            by_contra hne
            exact hv' (mem_filter.mpr ⟨mem_univ _, hsupp u v hne, mem_compl.mp hv⟩)
      _ ≤ ∑ _v ∈ univ.filter (fun w => H.Adj u w ∧ w ∉ T), κ := sum_le_sum fun v _ => hgκ u v
      _ = κ * (univ.filter fun w => H.Adj u w ∧ w ∉ T).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  linarith

open Classical in
/-- **The cut inequality from its four sources.** -/
theorem repair_cut (col : V → Bool) (H : SimpleGraph V) (K L0 : ℕ) (hL0 : 1 ≤ L0) (n : ℝ)
    (hn : 1 ≤ n)
    (hshores : (univ.filter fun v => col v = true).card = (univ.filter fun v => col v = false).card)
    {s0 e0 c1 c2 cr C0 C1 : ℝ} (he0 : 0 < e0) (hc1 : 0 < c1) (hC1 : 1 ≤ C1)
    (hκ : C0 / n ≤ (K : ℝ) / L0) (hC0c2 : C1 + 1 ≤ C0 * c2) (hC0cr : 2 ≤ C0 * cr) (hc2 : 0 ≤ c2)
    (hcr : 0 ≤ cr)
    (hsmall : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      (S.card : ℝ) ≤ s0 → (1 + e0) * S.card ≤ T.card + (K / L0 : ℝ) * eB H S T)
    (hrev : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      (((univ.filter fun v => col v = false) \ T).card : ℝ) ≤ s0 →
      (1 + e0) * ((univ.filter fun v => col v = false) \ T).card ≤
        ((univ.filter fun v => col v = true) \ S).card + (K / L0 : ℝ) * eB H S T)
    (hfwd : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      s0 < min ((S.card : ℝ) + T.card) (2 * (univ.filter fun v => col v = true).card - S.card - T.card) →
      -c1 * min ((S.card : ℝ) + T.card) (2 * (univ.filter fun v => col v = true).card - S.card - T.card) ≤
        n * ((S.card : ℝ) - T.card) →
      c2 * min ((S.card : ℝ) + T.card) (2 * (univ.filter fun v => col v = true).card - S.card - T.card) ≤
        eB H S T)
    (hreg : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) →
      C1 * min ((S.card : ℝ) + T.card) (2 * (univ.filter fun v => col v = true).card - S.card - T.card) ≤
        n * ((S.card : ℝ) - T.card) →
      cr * n * ((S.card : ℝ) - T.card) ≤ eB H S T) :
    ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) → S.Nonempty →
      L0 * S.card + L0 * growthF (min (min (1 / 2) (e0 / 2)) (min (c1 / (2 * n)) (1 / (2 * n))))
        (univ.filter fun v => col v = true).card S.card ≤ L0 * T.card + K * eB H S T := by
  intro S T hS hT _
  set E := univ.filter fun v => col v = true
  set O := univ.filter fun v => col v = false
  set Nl : ℝ := (E.card : ℝ)
  set q := min (min (1 / 2) (e0 / 2)) (min (c1 / (2 * n)) (1 / (2 * n)))
  have hSE : S ⊆ E := fun v hv => mem_filter.mpr ⟨mem_univ _, hS v hv⟩
  have hTO : T ⊆ O := fun v hv => mem_filter.mpr ⟨mem_univ _, hT v hv⟩
  have hSc : (S.card : ℝ) ≤ Nl := by show (S.card : ℝ) ≤ (E.card : ℝ); exact_mod_cast card_le_card hSE
  have hTc : (T.card : ℝ) ≤ Nl := by
    have := card_le_card hTO; rw [← hshores] at this
    show (T.card : ℝ) ≤ (E.card : ℝ); exact_mod_cast this
  have hEdiff : ((E \ S).card : ℝ) = Nl - S.card := by
    rw [card_sdiff_of_subset hSE]; push_cast [card_le_card hSE]; ring
  have hOdiff : ((O \ T).card : ℝ) = Nl - T.card := by
    rw [card_sdiff_of_subset hTO]; push_cast [card_le_card hTO]; simp only [Nl, hshores]
  set m : ℝ := min (S.card : ℝ) (Nl - S.card)
  set e : ℝ := (eB H S T : ℝ)
  set κ : ℝ := (K : ℝ) / L0
  have he : 0 ≤ e := Nat.cast_nonneg _
  have hκ0 : 0 ≤ κ := by positivity
  have hm0 : 0 ≤ m := le_min (Nat.cast_nonneg _) (by linarith)
  have hmS : m ≤ S.card := min_le_left _ _
  have hmS' : m ≤ Nl - S.card := min_le_right _ _
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hq2 : q ≤ e0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hq3 : q ≤ c1 / (2 * n) := (min_le_right _ _).trans (min_le_left _ _)
  have hq4 : q ≤ 1 / (2 * n) := (min_le_right _ _).trans (min_le_right _ _)
  have hC0 : 0 < C0 := by
    by_contra h; push Not at h
    have : C0 * c2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hc2
    linarith
  have hn0 : 0 < n := by linarith
  have hqm1 : q * m ≤ m / 2 := by nlinarith
  have hqm2 : q * m ≤ e0 / 2 * m := mul_le_mul_of_nonneg_right hq2 hm0
  have hqm3 : q * m ≤ c1 / (2 * n) * m := mul_le_mul_of_nonneg_right hq3 hm0
  have hqm4 : q * m ≤ 1 / (2 * n) * m := mul_le_mul_of_nonneg_right hq4 hm0
  have hκe : 0 ≤ κ * e := mul_nonneg hκ0 he
  -- the real form
  have key : q * m ≤ T.card + κ * e - S.card := by
    by_cases h0 : Nl - T.card < (Nl - S.card) / 2
    · linarith
    by_cases hA : (S.card : ℝ) ≤ s0
    · have h1 := hsmall S T hS hT hA
      have h2 : e0 * m ≤ e0 * S.card := mul_le_mul_of_nonneg_left hmS he0.le
      have h3 : e0 / 2 * m ≤ e0 * m := by nlinarith
      linarith
    by_cases hB : ((O \ T).card : ℝ) ≤ s0
    · have h1 := hrev S T hS hT hB
      rw [hOdiff, hEdiff] at h1
      push Not at h0
      have h2 : e0 * ((Nl - S.card) / 2) ≤ e0 * (Nl - T.card) := mul_le_mul_of_nonneg_left h0 he0.le
      have h3 : e0 / 2 * m ≤ e0 * ((Nl - S.card) / 2) := by
        have := mul_le_mul_of_nonneg_left hmS' he0.le
        linarith
      linarith
    push Not at h0 hA hB
    rw [hOdiff] at hB
    set sc := min ((S.card : ℝ) + T.card) (2 * Nl - S.card - T.card)
    have hsc1 : s0 < sc := lt_min (by linarith [Nat.cast_nonneg (α := ℝ) T.card]) (by linarith)
    have hsc2 : m / 2 ≤ sc := by
      apply le_min
      · linarith [Nat.cast_nonneg (α := ℝ) T.card]
      · linarith
    have hκn : C0 / n ≤ κ := hκ
    have hsc0 : 0 ≤ sc := by linarith
    have h4 : q * m ≤ sc / n := by
      calc q * m ≤ 1 / (2 * n) * m := hqm4
        _ = (m / 2) / n := by field_simp
        _ ≤ sc / n := div_le_div_of_nonneg_right hsc2 hn0.le
    by_cases hC : n * ((S.card : ℝ) - T.card) < -c1 * sc
    · -- the cardinality term
      have h1 : c1 * sc / n ≤ (T.card : ℝ) - S.card := by
        rw [div_le_iff₀ hn0]; linarith
      have h2 : q * m ≤ c1 * sc / n := by
        calc q * m ≤ c1 / (2 * n) * m := hqm3
          _ = c1 * (m / 2) / n := by field_simp
          _ ≤ c1 * sc / n := by
              apply div_le_div_of_nonneg_right _ hn0.le
              exact mul_le_mul_of_nonneg_left hsc2 hc1.le
      linarith
    push Not at hC
    by_cases hD : n * ((S.card : ℝ) - T.card) < C1 * sc
    · -- the forward-cut bound
      have hf := hfwd S T hS hT hsc1 hC
      have h1 : C0 * c2 * sc / n ≤ κ * e := by
        calc C0 * c2 * sc / n = (C0 / n) * (c2 * sc) := by ring
          _ ≤ κ * e := mul_le_mul hκn hf (mul_nonneg hc2 hsc0) hκ0
      have h2 : (S.card : ℝ) - T.card ≤ C1 * sc / n := by
        rw [le_div_iff₀ hn0]; linarith
      have h3 : sc / n ≤ C0 * c2 * sc / n - C1 * sc / n := by
        rw [← sub_div]; apply div_le_div_of_nonneg_right _ hn0.le
        have := mul_le_mul_of_nonneg_right hC0c2 hsc0
        linarith
      linarith
    · -- degree regularity
      push Not at hD
      have hr := hreg S T hS hT hD
      have hC1s : 0 ≤ C1 * sc := mul_nonneg (by linarith) hsc0
      have hΔ : 0 ≤ (S.card : ℝ) - T.card := by
        by_contra h; push Not at h
        have : n * ((S.card : ℝ) - T.card) < 0 := mul_neg_of_pos_of_neg hn0 h
        linarith
      have h1 : 2 * ((S.card : ℝ) - T.card) ≤ κ * e := by
        calc 2 * ((S.card : ℝ) - T.card) ≤ C0 * cr * ((S.card : ℝ) - T.card) :=
              mul_le_mul_of_nonneg_right hC0cr hΔ
          _ = (C0 / n) * (cr * n * ((S.card : ℝ) - T.card)) := by field_simp
          _ ≤ κ * e := mul_le_mul hκn hr (by positivity) hκ0
      have h2 : sc / n ≤ (S.card : ℝ) - T.card := by
        rw [div_le_iff₀ hn0]
        have : sc ≤ C1 * sc := le_mul_of_one_le_left hsc0 hC1
        linarith
      linarith
  -- the integral form
  have hL0r : (0 : ℝ) < L0 := by exact_mod_cast hL0
  have hfloor : (growthF q E.card S.card : ℝ) ≤ q * m := by
    unfold growthF
    have hmin : ((min S.card (E.card - S.card) : ℕ) : ℝ) = m := by
      simp only [m, Nl]; rw [Nat.cast_min, Nat.cast_sub (card_le_card hSE)]
    rw [hmin]; exact Nat.floor_le (by positivity)
  have : ((L0 * S.card + L0 * growthF q E.card S.card : ℕ) : ℝ) ≤ ((L0 * T.card + K * eB H S T : ℕ) : ℝ) := by
    push_cast
    have hK : (K : ℝ) = κ * L0 := by simp only [κ]; field_simp
    rw [hK]
    have h1 : (L0 : ℝ) * (growthF q E.card S.card : ℝ) ≤ L0 * (q * m) :=
      mul_le_mul_of_nonneg_left hfloor hL0r.le
    have h2 : (L0 : ℝ) * (q * m) ≤ L0 * (T.card + κ * e - S.card) :=
      mul_le_mul_of_nonneg_left key hL0r.le
    have h3 : κ * L0 * e = L0 * (κ * e) := by ring
    nlinarith
  exact_mod_cast this

end X1362
