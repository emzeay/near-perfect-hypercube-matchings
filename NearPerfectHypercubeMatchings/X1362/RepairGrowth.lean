import X1362.RepairAug

/-!
# The growth bound for the augmenting search

`repair-and-row-closure.md` l. 196–201 (`X1362-proof.md` l. 3363–3368): with
`G(S, T) ≥ q min(|S|, N - |S|)`, the reached set grows by a factor `1 + q`
up to half the shore, then its complement shrinks by `1 - q`. An augmenting
path is found within `2 ⌈1/q⌉ (log₂ N + 1) + 1` rounds.
-/

namespace X1362

open Finset Real

/-- The growth function. -/
noncomputable def growthF (q : ℝ) (N : ℕ) (s : ℕ) : ℕ := ⌊q * (min s (N - s) : ℕ)⌋₊

/-- **The number of rounds.** -/
theorem growth_rounds {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (N : ℕ) (s : ℕ → ℕ) (hs0 : 1 ≤ s 0)
    (hstep : ∀ j < 2 * (⌈1 / q⌉₊ * (Nat.log 2 N + 1)) + 1, s j + growthF q N (s j) + 1 ≤ s (j + 1)) :
    N < s (2 * (⌈1 / q⌉₊ * (Nat.log 2 N + 1)) + 1) := by
  set M := ⌈1 / q⌉₊
  set k := Nat.log 2 N + 1
  set A := M * k
  have hmono : ∀ j ≤ 2 * A + 1, ∀ i ≤ j, s i ≤ s j := by
    intro j hj
    induction j with
    | zero => intro i hi; rw [Nat.le_zero.mp hi]
    | succ j ih =>
      intro i hi
      rcases Nat.lt_or_eq_of_le hi with h | h
      · exact (ih (by omega) i (by omega)).trans (by have := hstep j (by omega); omega)
      · rw [h]
  by_contra hcon
  push Not at hcon
  have hsN : ∀ j ≤ 2 * A + 1, s j ≤ N := fun j hj => (hmono _ le_rfl j hj).trans hcon
  -- basic numerics
  have hMq : 1 ≤ (M : ℝ) * q := by
    have := Nat.le_ceil (1 / q)
    rw [div_le_iff₀ hq0] at this; linarith
  have hpow2 : (2 : ℝ) ≤ (1 + q) ^ M := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ q by linarith) M
    linarith
  have hpowk : (2 : ℝ) ^ k ≤ (1 + q) ^ A := by
    rw [show A = M * k from rfl, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) hpow2 k
  have hNk : (N : ℝ) < 2 ^ k := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) N
  have hfl : ∀ y : ℝ, 0 ≤ y → y ≤ (⌊y⌋₊ : ℝ) + 1 := fun y hy => (Nat.lt_floor_add_one y).le
  by_cases hhalf : ∀ j ≤ A, 2 * s j ≤ N
  · -- the reached set doubles
    have hgr : ∀ j ≤ A, (1 + q) ^ j ≤ (s j : ℝ) := by
      intro j hj
      induction j with
      | zero => simp; exact_mod_cast hs0
      | succ j ih =>
        have h1 := ih (by omega)
        have h2 := hstep j (by omega)
        have hmin : min (s j) (N - s j) = s j := min_eq_left (by have := hhalf j (by omega); omega)
        have h3 : (s j : ℝ) + q * s j ≤ s (j + 1) := by
          have := hfl (q * (s j : ℝ)) (by positivity)
          unfold growthF at h2; rw [hmin] at h2
          have h2' : ((s j + ⌊q * (s j : ℕ)⌋₊ + 1 : ℕ) : ℝ) ≤ s (j + 1) := by exact_mod_cast h2
          push_cast at h2'; linarith
        calc (1 + q) ^ (j + 1) = (1 + q) ^ j * (1 + q) := pow_succ _ _
          _ ≤ (s j : ℝ) * (1 + q) := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ ≤ s (j + 1) := by linarith
    have := hgr A le_rfl
    have h4 : (s A : ℝ) ≤ N := by exact_mod_cast hsN A (by omega)
    linarith
  · push Not at hhalf
    obtain ⟨j1, hj1, hj1h⟩ := hhalf
    -- after `j1` the complement shrinks
    have hpowm : (1 - q) ^ M ≤ 1 / 2 := by
      have h1 : (1 - q) ^ M * (1 + q) ^ M ≤ 1 := by
        rw [← mul_pow]; apply pow_le_one₀ (by nlinarith) (by nlinarith)
      have h0 : 0 ≤ (1 - q) ^ M := pow_nonneg (by linarith) _
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    have hpowA : (1 - q) ^ A ≤ 1 / 2 ^ k := by
      rw [show A = M * k from rfl, pow_mul, one_div, ← inv_pow]
      exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) (by rw [← one_div]; exact hpowm) k
    have hsh : ∀ t ≤ A, (N - s (j1 + t) : ℕ) ≤ (1 - q) ^ t * N := by
      intro t ht
      induction t with
      | zero =>
        simp only [add_zero, pow_zero, one_mul]
        exact_mod_cast Nat.sub_le _ _
      | succ t ih =>
        have h1 := ih (by omega)
        have h2 := hstep (j1 + t) (by omega)
        have hge : N < 2 * s (j1 + t) := lt_of_lt_of_le hj1h (by
          have := hmono (j1 + t) (by omega) j1 (by omega); omega)
        have hmin : min (s (j1 + t)) (N - s (j1 + t)) = N - s (j1 + t) := min_eq_right (by omega)
        have hle := hsN (j1 + (t + 1)) (by omega)
        have h3 : ((N - s (j1 + (t + 1)) : ℕ) : ℝ) ≤ (1 - q) * (N - s (j1 + t) : ℕ) := by
          have hle' := hsN (j1 + t) (by omega)
          have hfa := hfl (q * ((N - s (j1 + t) : ℕ) : ℝ)) (by positivity)
          unfold growthF at h2; rw [hmin] at h2
          have h2' : ((s (j1 + t) + ⌊q * ((N - s (j1 + t) : ℕ) : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ s (j1 + t + 1) := by
            exact_mod_cast h2
          push_cast at h2'
          generalize (⌊q * ((N - s (j1 + t) : ℕ) : ℝ)⌋₊ : ℝ) = F at hfa h2'
          have hr : ((N - s (j1 + t) : ℕ) : ℝ) = N - s (j1 + t) := Nat.cast_sub hle'
          have hr' : ((N - s (j1 + (t + 1)) : ℕ) : ℝ) = N - s (j1 + (t + 1)) := Nat.cast_sub hle
          rw [show j1 + (t + 1) = j1 + t + 1 by ring] at hr'
          rw [show j1 + (t + 1) = j1 + t + 1 by ring, hr']
          rw [hr] at hfa ⊢
          nlinarith
        calc ((N - s (j1 + (t + 1)) : ℕ) : ℝ) ≤ (1 - q) * (N - s (j1 + t) : ℕ) := h3
          _ ≤ (1 - q) * ((1 - q) ^ t * N) := mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = (1 - q) ^ (t + 1) * N := by ring
    have hlast := hsh A le_rfl
    have hsmall : ((N - s (j1 + A) : ℕ) : ℝ) < 1 := by
      calc ((N - s (j1 + A) : ℕ) : ℝ) ≤ (1 - q) ^ A * N := hlast
        _ ≤ (1 / 2 ^ k) * N := mul_le_mul_of_nonneg_right hpowA (by positivity)
        _ < 1 := by rw [one_div_mul_eq_div, div_lt_one (by positivity)]; exact hNk
    have hzero : N - s (j1 + A) = 0 := by
      have : (N - s (j1 + A) : ℕ) < 1 := by exact_mod_cast hsmall
      omega
    have := hstep (j1 + A) (by omega)
    have := hsN (j1 + A + 1) (by omega)
    omega

open Classical in
/-- **The exact repair with a linear-in-`q` growth.** -/
theorem diffuse_repair_q {V : Type*} [Fintype V] [DecidableEq V] (col : V → Bool) (H : SimpleGraph V)
    (K L0 : ℕ) (hbip : ∀ u v, H.Adj u v → col u ≠ col v)
    (hshores : (univ.filter fun v => col v = true).card = (univ.filter fun v => col v = false).card)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hcut : ∀ S T : Finset V, (∀ v ∈ S, col v = true) → (∀ w ∈ T, col w = false) → S.Nonempty →
      L0 * S.card + L0 * growthF q (univ.filter fun v => col v = true).card S.card ≤
        L0 * T.card + K * eB H S T)
    (x0 : V → V → ℕ) (hx0 : ∀ u v, x0 u v ≤ capB col H K u v) (hdeg : ∀ u, degB col x0 u ≤ L0) :
    ∃ x : V → V → ℕ, (∀ u v, x u v ≤ capB col H K u v) ∧ (∀ u, degB col x u = L0) ∧
      ∃ Ch : Finset V, Ch.card ≤ (∑ u ∈ univ.filter (fun v => col v = true), (L0 - degB col x0 u)) *
        (2 * (2 * (⌈1 / q⌉₊ * (Nat.log 2 (univ.filter fun v => col v = true).card + 1)) + 1) + 2) ∧
        ∀ u v, x u v ≠ x0 u v → u ∈ Ch ∧ v ∈ Ch :=
  diffuse_repair col H K L0 hbip hshores _ hcut _
    (fun s hs0 hs => growth_rounds hq0 hq1 _ s hs0 hs) _ x0 hx0 hdeg rfl

end X1362
