import X1362.RX3
import X1362.SZ1
import X1362.HighAssembly

/-!
# The high-hole range from a survivor supply

**`SurvSupply B₀`** is the statement the survivor sections deliver: in the regime of
`RX2.lean` (any `ε ∈ (0, ε₀]`, any `Cm > 0`, all large `n`), for a maximal matching with `k`
even holes in the high-hole range, an axis `j` and coordinate sets `Ob ⊆ O` of the regime sizes
with `j = inO O j₀` and outer axes `lamO`-light, there is a survivor output `SurvReady` with the
regime parameters and the survivor-side bounds of `finishReady_regime'`.

**`highReadyAll_of_supply`**: `SurvSupply B₀ → HighReadyAll`. The axis `j` is a weak axis if
there is one; the heavy axes (`heavyAx M (β/64)`, at most `64/β`) other than `j` are kept out of
`O` (`choose_coords_light`, possible since `m → ∞`, **`rx_coords_ok`**), so `lamO = β/64`.
-/

namespace X1362

open Finset Real SimpleGraph

open Classical in
/-- **The survivor supply** (in the regime of `RX2.lean`, with polynomial exponent `B₀`). -/
def SurvSupply (B₀ : ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ Cm : ℝ, 0 < Cm → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ M : (cubeGraph n).Subgraph, IsMaximalMatching M → ∀ k : ℕ,
    ((holes M).filter fun x => IsEven x).card = k → n < 128 * k →
    (k : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (1 - ε)) →
    ∀ (j : Fin n) (Ob O : Finset (Fin n)) (_ : Ob ⊆ O) (j₀ : Fin (n - O.card)),
    Ob.card = rxD ε Cm n → O.card = rxD ε Cm n + rxt ε n → inO O j₀ = j → j ∉ O →
    ∀ lamO : ℝ, (∀ i : Fin O.card,
      ((univ.filter fun x : Cube n => M.Adj x (flip (outO O i) x)).card : ℝ) ≤ lamO * 2 ^ n) →
    ∃ (Jmax : ℕ) (ηr dem u κ : ℝ),
      (Jmax : ℝ) ≤ (n : ℝ) ^ B₀ * 2 ^ ((n : ℝ) - rxδ ε n * n) ∧ ηr ≤ 6 * rxδ ε n ^ 40 ∧
      1 / 2 ≤ u ∧ u * (1 + rxδ ε n ^ 4) ≤ dem ∧ κ ≤ (rxδ ε n)⁻¹ ^ 5 / n ∧
      SurvReady M j (rxD ε Cm n) (rxt ε n) (rxsF₀ ε Cm n) (rxsF ε Cm n) (rxa ε Cm n) (rxsc ε n)
        Jmax (rxsX ε n) ηr dem u κ lamO

/-- **The regime sizes fit**: `D + t + m = n`, and `m ≥ K + 1` for large `n`. -/
theorem rx_coords_ok {ε Cm : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hCm : 0 < Cm) (K : ℝ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      rxD ε Cm n + rxt ε n + rxm ε Cm n = n ∧ K + 1 ≤ (rxm ε Cm n : ℝ) := by
  obtain ⟨nB, HB⟩ := regime_base hε0 hε1 hCm (le_refl 0) (K₀ := 1) one_pos
  obtain ⟨N10, h10⟩ : ∃ N10 : ℕ, (2 : ℝ) ^ ((|K| + 1) / (Cm * ε)) ≤ N10 := exists_nat_ge _
  refine ⟨max nB (max N10 1), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨hnB, hn10, hn1⟩ := hn
  obtain ⟨hδ0, hδ2, hL2, hLZ, hY48, hZ48, -, -, -, -, -, hN2⟩ := HB n hnB
  have hδε : rxδ ε n = (n : ℝ) ^ (-ε) := rfl
  rw [← hδε] at hδ0 hδ2 hL2 hLZ hY48 hZ48
  have hnpos : (0 : ℝ) < n := by linarith
  have em : rxm ε Cm n = ⌈Cm * logb 2 (1 / rxδ ε n)⌉₊ := rfl
  have et : rxt ε n = 2 * ⌊(n : ℝ) * rxδ ε n ^ 24 / 2⌋₊ := rfl
  have eD : rxD ε Cm n = n - rxm ε Cm n - rxt ε n := rfl
  -- `log₂(1/δ) = ε log₂ n`
  have hlogb : logb 2 (1 / rxδ ε n) = ε * (Real.log n / Real.log 2) := by
    rw [one_div, hδε, Real.rpow_neg hnpos.le, inv_inv, logb, Real.log_rpow hnpos]; ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmK : |K| + 1 ≤ Cm * logb 2 (1 / rxδ ε n) := by
    rw [hlogb]
    have hN10 : (2 : ℝ) ^ ((|K| + 1) / (Cm * ε)) ≤ n := h10.trans (by exact_mod_cast hn10)
    have hl : (|K| + 1) / (Cm * ε) ≤ Real.log n / Real.log 2 := by
      rw [le_div_iff₀ hl2]
      have := Real.log_le_log (by positivity) hN10
      rw [Real.log_rpow (by norm_num)] at this
      exact this
    have hCe : 0 < Cm * ε := by positivity
    calc |K| + 1 = Cm * ε * ((|K| + 1) / (Cm * ε)) := by field_simp
      _ ≤ Cm * ε * (Real.log n / Real.log 2) := mul_le_mul_of_nonneg_left hl hCe.le
      _ = Cm * (ε * (Real.log n / Real.log 2)) := by ring
  generalize rxm ε Cm n = m at *
  generalize rxt ε n = t at *
  generalize rxD ε Cm n = D at *
  generalize rxδ ε n = δ at *
  generalize logb 2 (1 / δ) = L at *
  have hm1 : Cm * L ≤ m := by rw [em]; exact Nat.le_ceil _
  have hL0 : 0 ≤ L := by
    by_contra h0; push Not at h0
    have : Cm * L < 0 := mul_neg_of_pos_of_neg hCm h0
    linarith
  have hm2 : (m : ℝ) < Cm * L + 1 := by rw [em]; exact Nat.ceil_lt_add_one (by positivity)
  have ht1 : (t : ℝ) ≤ n * δ ^ 24 := by
    have := Nat.floor_le (by positivity : (0 : ℝ) ≤ n * δ ^ 24 / 2)
    rw [et]; push_cast; linarith
  have hXn : δ * n ≤ n := by
    have : δ * n ≤ 1 * n := mul_le_mul_of_nonneg_right (by linarith) hnpos.le
    linarith
  have hmtn : m + t ≤ n := by
    have : ((m + t : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  refine ⟨by omega, ?_⟩
  have : K ≤ |K| := le_abs_self K
  linarith

set_option maxHeartbeats 4000000 in
open Classical in
/-- **The high-hole range from the survivor supply.** -/
theorem highReadyAll_of_supply (hBB : BonamiBeckner) (hHax : HaxellIT) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hS : SurvSupply B₀) : HighReadyAll := by
  intro β hβ C hC
  obtain ⟨Cm, hCm, ε₁, hε₁, hε₁', HF⟩ := finishReady_regime' hBB hHax hβ hC hB₀
  obtain ⟨ε₀, hε₀, HS⟩ := hS
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = min ε₁ ε₀ := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεd]; exact lt_min hε₁ hε₀
  have hεε₁ : ε ≤ ε₁ := by rw [hεd]; exact min_le_left _ _
  have hεε₀ : ε ≤ ε₀ := by rw [hεd]; exact min_le_right _ _
  obtain ⟨n₁, HF⟩ := HF ε hε hεε₁
  obtain ⟨n₂, HS⟩ := HS ε hε hεε₀ Cm hCm
  obtain ⟨n₃, HC⟩ := rx_coords_ok hε (by linarith) hCm (64 / β)
  refine ⟨ε, hε, max (max n₁ n₂) (max n₃ 512), le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro n hn M hM k hk hk1 hk2
  simp only [max_le_iff] at hn
  obtain ⟨⟨hn₁, hn₂⟩, hn₃, hn512⟩ := hn
  have hMm : M.IsMatching := hM.1
  obtain ⟨hsum, hmK⟩ := HC n hn₃
  -- the finish for a given axis `j`
  have key : ∀ j : Fin n,
      ((∀ (i : Fin n) (c : Bool),
        (((phaseSet i c).filter fun x => M.Adj x (flip i x)).card : ℝ) ≤ 99 / 100 * (2 ^ n / 4)) ∨
      ∃ c₀ : Bool, 99 / 100 * ((2 : ℝ) ^ n / 4) <
        (((phaseSet j c₀).filter fun x => M.Adj x (flip j x)).card : ℝ)) → FinishReady β C n M := by
    intro j hax
    set Hv := (heavyAx M (β / 64)).erase j with hHvdef
    have hHv : (Hv.card : ℝ) ≤ 64 / β := by
      have h1 : Hv.card ≤ (heavyAx M (β / 64)).card := card_erase_le
      have h2 := card_heavyAx_le hMm (lam := β / 64) (by positivity)
      have e : 1 / (β / 64) = 64 / β := by field_simp
      rw [e] at h2
      exact (Nat.cast_le.mpr h1).trans h2
    have hcoord : rxD ε Cm n + rxt ε n + 1 + Hv.card ≤ n := by
      have : ((Hv.card + 1 : ℕ) : ℝ) ≤ rxm ε Cm n := by push_cast; linarith
      have : Hv.card + 1 ≤ rxm ε Cm n := by exact_mod_cast this
      omega
    obtain ⟨Ob, O, hOO, j₀, hjO, hHvO, hObc, hOc, hj₀⟩ :=
      choose_coords_light j (rxD ε Cm n) (rxt ε n) Hv hcoord
    have hlight : ∀ i : Fin O.card,
        ((univ.filter fun x : Cube n => M.Adj x (flip (outO O i) x)).card : ℝ) ≤ β / 64 * 2 ^ n := by
      intro i
      have hk : outO O i ∉ heavyAx M (β / 64) := by
        intro hh
        have hne : outO O i ≠ j := fun e => hjO (e ▸ outO_mem O i)
        have hmem : outO O i ∈ Hv ∩ O := mem_inter.mpr ⟨mem_erase.mpr ⟨hne, hh⟩, outO_mem O i⟩
        rw [hHvO] at hmem
        exact absurd hmem (Finset.notMem_empty _)
      exact light_of_not_heavy hk
    obtain ⟨Jmax, ηr, dem, u, κ, hJ, hηr, hu, hud, hκ, hSR⟩ :=
      HS n hn₂ M hM k hk hk1 hk2 j Ob O hOO j₀ hObc hOc hj₀ hjO (β / 64) hlight
    exact HF n hn₁ M j Jmax ηr dem u κ (β / 64) hMm hSR hax hJ hηr le_rfl hu hud hκ
  by_cases hW : ∃ (i : Fin n) (c : Bool), 99 / 100 * ((2 : ℝ) ^ n / 4) <
      (((phaseSet i c).filter fun x => M.Adj x (flip i x)).card : ℝ)
  · obtain ⟨j, c₀, hw⟩ := hW
    exact key j (Or.inr ⟨c₀, hw⟩)
  · push Not at hW
    exact key ⟨0, by omega⟩ (Or.inl hW)

end X1362
