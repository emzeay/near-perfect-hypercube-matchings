import X1362.ForwardCut1

/-!
# The forward-cut bound, part 2: a near coordinate half

A nonreserve cut `C` (in box coordinates) of size `s`, at most as large as
its nonreserve complement, with at most `2 (1 + κ₀) s` crossing nonreserve
edges (directed), extends to a cut `C'` of `Q_N` agreeing with `C` on the
nonreserve labels and differing from a coordinate half on at most
`25 κ^{1/4} 2^N` labels.
-/

namespace X1362

open Finset SimpleGraph

variable {N D R : ℕ}

open Classical in
/-- **A near coordinate half.** -/
theorem near_half_box (hBB : BonamiBeckner) (ψ : cubeGraph N ≃g boxHost D R) (F : Finset (Cube D))
    {sF : ℕ} (hsF : ∀ b, (flagD F b).card ≤ sF) (hD : 10 * sF + 10 ≤ D)
    (C : Finset (Cube D × Cube R)) (hCNR : ∀ q ∈ C, q.1 ∉ F) (hs1 : 1 ≤ C.card)
    (hNRs : C.card ≤ ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ C).card) {κ₀ κ : ℝ}
    (hX : ∑ q ∈ univ.filter (fun q : Cube D × Cube R => q.1 ∉ F),
      ((univ.filter fun v => (boxHost D R).Adj q v ∧ v.1 ∉ F ∧ (q ∈ C) ≠ (v ∈ C)).card : ℝ) ≤
        2 * (1 + κ₀) * C.card)
    (hκ : (1 + 30 * sF / D) * (1 + κ₀) + 1 / (2 * C.card) ≤ 1 + κ) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 10)
    (hκ₀ : 0 ≤ κ₀) :
    ∃ C' : Finset (Cube N), (∀ x, (ψ x).1 ∉ F → (x ∈ C' ↔ ψ x ∈ C)) ∧
      ∃ i : Fin N, ∃ c : Bool,
        ((univ.filter fun x : Cube N => (x ∈ C') ≠ (x i = c)).card : ℝ) ≤ 25 * κ ^ ((1 : ℝ) / 4) * 2 ^ N := by
  obtain ⟨C'', hagree, hbd⟩ := chart_extend (R := R) F hsF hD C
  rw [crossX_eq] at hbd
  set C' := C''.map ψ.symm.toEquiv.toEmbedding
  have hmem : ∀ x, x ∈ C' ↔ ψ x ∈ C'' := by
    intro x
    simp only [C', Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have : ψ (ψ.symm.toEquiv q) = q := ψ.apply_symm_apply q
      rw [this]; exact hq
    · intro hx
      exact ⟨ψ x, hx, ψ.symm_apply_apply x⟩
  refine ⟨C', fun x hx => (hmem x).trans (hagree _ hx), ?_⟩
  have hout : outDeg C' = boxBdry C'' := (boxBdry_eq_outDeg ψ C'').symm
  -- sizes
  have hsub : C ⊆ C'' := fun q hq => (hagree q (hCNR q hq)).mpr hq
  have hcardC' : C'.card = C''.card := card_map _
  have hcomp : ((univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ C) ⊆ C''ᶜ := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hq
    exact mem_compl.mpr fun h => h2 ((hagree q (mem_filter.mp h1).2).mp h)
  have hC''le : C''.card ≤ 2 ^ N := by
    have := card_le_univ C''
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, ← pow_add] at this
    have hN : N = D + R := by
      have := Fintype.card_congr ψ.toEquiv
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← pow_add] at this
      exact Nat.pow_right_injective (le_refl 2) this
    rw [hN]; exact this
  have hcompl : 2 ^ N - C''.card ≥ C.card := by
    have h1 := card_le_card hcomp
    have h2 : C''ᶜ.card = 2 ^ N - C''.card := by
      rw [card_compl, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ← pow_add]
      have := Fintype.card_congr ψ.toEquiv
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← pow_add] at this
      rw [← this]
    omega
  have hmin : C.card ≤ min C'.card (2 ^ N - C'.card) := by
    rw [hcardC']
    exact le_min (card_le_card hsub) hcompl
  -- the boundary
  have hs0 : (0 : ℝ) < C.card := by exact_mod_cast hs1
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hfac : 0 ≤ 1 + 30 * (sF : ℝ) / D := by positivity
  have hB : (outDeg C' : ℝ) ≤ (1 + κ) * (min C'.card (2 ^ N - C'.card) : ℕ) := by
    rw [hout]
    have h1 : (2 * boxBdry C'' : ℝ) ≤ (1 + 30 * sF / D) * (2 * (1 + κ₀) * C.card) + 1 :=
      hbd.trans (by nlinarith [mul_le_mul_of_nonneg_left hX hfac])
    have h2 : (boxBdry C'' : ℝ) ≤ (1 + κ) * C.card := by
      have h3 : (1 + 30 * (sF : ℝ) / D) * (1 + κ₀) * C.card + 1 / 2 ≤ (1 + κ) * C.card := by
        have := mul_le_mul_of_nonneg_right hκ hs0.le
        have e : 1 / (2 * (C.card : ℝ)) * C.card = 1 / 2 := by field_simp
        nlinarith
      nlinarith
    have h4 : (C.card : ℝ) ≤ (min C'.card (2 ^ N - C'.card) : ℕ) := by exact_mod_cast hmin
    calc (boxBdry C'' : ℝ) ≤ (1 + κ) * C.card := h2
      _ ≤ (1 + κ) * (min C'.card (2 ^ N - C'.card) : ℕ) :=
          mul_le_mul_of_nonneg_left h4 (by linarith)
  exact near_half hBB C' hκ0 hκ1 (hs1.trans hmin) hB

end X1362
