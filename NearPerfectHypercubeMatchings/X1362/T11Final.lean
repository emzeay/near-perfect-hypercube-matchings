import X1362.T11Numerics

/-!
# Theorem 11

`guarded-pure-deletions.md` l. 10–206, `theorem11_holds`: the named
internal claim `Theorem11` holds, given the published results of Fink, of
Fink–Mütze, of Haxell, and the Bonami–Beckner inequality.
-/

namespace X1362

open SimpleGraph Finset

lemma two_pi_le_seven : 2 * Real.pi ≤ 7 := by
  have := Real.pi_lt_d2; linarith

/-- **The size of `R` after coarsening.** -/
lemma R_bound {d d' r t T : ℕ} (hd' : d' ≤ d) (htT : t ≤ T) (hr : 1 ≤ r) :
    ((2 ^ t * r + 9 * (2 * (⌈2 * Real.pi * √d' * ((2 * (2 ^ t * r) : ℕ) : ℝ)⌉₊ + 2 * (2 ^ t * r)) +
      8 * (⌈2 * Real.pi * √d' * ((8 * (2 ^ t * r) : ℕ) : ℝ)⌉₊ + 8 * (2 ^ t * r))) + 8 : ℕ) : ℝ) ≤
      (4897 * 2 ^ T + 98) * ((r + 1) * √(d + 1)) := by
  set r' := 2 ^ t * r
  set s := √((d : ℝ) + 1)
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hdd : (d' : ℝ) ≤ d := by exact_mod_cast hd'
  have hsd : √(d' : ℝ) ≤ s := Real.sqrt_le_sqrt (by linarith)
  have hr' : (r' : ℝ) ≤ 2 ^ T * r := by
    have : r' ≤ 2 ^ T * r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) htT)
    exact_mod_cast this
  have hr'0 : (0 : ℝ) ≤ r' := by positivity
  have hpi := two_pi_le_seven
  have hc : ∀ k : ℕ, (⌈2 * Real.pi * √d' * ((k * r' : ℕ) : ℝ)⌉₊ : ℝ) ≤ 7 * (k : ℝ) * s * r' + 1 := by
    intro k
    have h0 : 0 ≤ 2 * Real.pi * √d' * ((k * r' : ℕ) : ℝ) := by positivity
    have := Nat.ceil_lt_add_one h0
    have h1 : 2 * Real.pi * √(d' : ℝ) * ((k * r' : ℕ) : ℝ) ≤ 7 * k * s * r' := by
      push_cast
      have : 2 * Real.pi * √(d' : ℝ) ≤ 7 * s := by
        have := Real.sqrt_nonneg (d' : ℝ)
        nlinarith
      have hk : (0 : ℝ) ≤ k * r' := by positivity
      nlinarith
    linarith
  have h2 := hc 2
  have h8 := hc 8
  push_cast at h2 h8 ⊢
  have hsr : (r' : ℝ) ≤ s * r' := by nlinarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hQ : (1 : ℝ) ≤ (r + 1) * s := by nlinarith
  have hsr' : s * r' ≤ 2 ^ T * ((r + 1) * s) := by
    have : (2 : ℝ) ^ T * r ≤ 2 ^ T * (r + 1) := by
      have : (0 : ℝ) ≤ 2 ^ T := by positivity
      nlinarith
    nlinarith
  have hT : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  nlinarith

/-- **The numerical conditions follow from the dimension bound.** -/
theorem t11_numerics {η : ℝ} (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ d m r a : ℕ, 1 ≤ r →
      C * ((r + 1) * √(d + 1) + Real.log (a + 2)) ≤ m →
      (∀ t : ℕ, (t : ℝ) * η ≤ 1 → ∀ d', 1 ≤ d' → d' ≤ d → T11Num d' (d + m - d') (2 ^ t * r) a) ∧
      (∀ t : ℕ, (t : ℝ) * η ≤ 1 → 64 * (2 ^ t * r) + 256 ≤ d + m) := by
  set T := ⌊1 / η⌋₊
  obtain ⟨N₀, hN₀⟩ := big_pow_bound
  set c₁ : ℝ := 64 * (4897 * 2 ^ T + 98) + 256
  refine ⟨max (max c₁ 20) (N₀ + 8),
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 20) (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro d m r a hr hm
  have htT : ∀ t : ℕ, (t : ℝ) * η ≤ 1 → t ≤ T := fun t ht =>
    Nat.le_floor (by rw [le_div_iff₀ hη]; exact ht)
  set Q := ((r : ℝ) + 1) * √((d : ℝ) + 1)
  have hs1 : 1 ≤ √((d : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hQ : 1 ≤ Q := by nlinarith
  have hlog : 0 ≤ Real.log ((a : ℝ) + 2) := Real.log_nonneg (by linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)])
  set C := max (max c₁ 20) ((N₀ : ℝ) + 8)
  have hC1 : c₁ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC20 : 20 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCN : (N₀ : ℝ) + 8 ≤ C := le_max_right _ _
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hmQ : c₁ * Q ≤ m := by nlinarith
  have hmN : (N₀ : ℝ) + 8 ≤ m := by nlinarith
  have hmlog : Real.log ((a : ℝ) + 2) ≤ m / 20 := by
    have : 20 * Real.log ((a : ℝ) + 2) ≤ m := by nlinarith
    linarith
  -- the bound on `R`
  have hR64 : ∀ t ≤ T, ∀ d' ≤ d,
      64 * (2 ^ t * r + 9 * (2 * (⌈2 * Real.pi * √d' * ((2 * (2 ^ t * r) : ℕ) : ℝ)⌉₊ + 2 * (2 ^ t * r)) +
        8 * (⌈2 * Real.pi * √d' * ((8 * (2 ^ t * r) : ℕ) : ℝ)⌉₊ + 8 * (2 ^ t * r))) + 8) + 256 ≤ m := by
    intro t ht d' hd'
    have hRb := R_bound (r := r) hd' ht hr
    have : (64 * (2 ^ t * r + 9 * (2 * (⌈2 * Real.pi * √d' * ((2 * (2 ^ t * r) : ℕ) : ℝ)⌉₊ + 2 * (2 ^ t * r)) +
        8 * (⌈2 * Real.pi * √d' * ((8 * (2 ^ t * r) : ℕ) : ℝ)⌉₊ + 8 * (2 ^ t * r))) + 8) + 256 : ℕ) ≤ (m : ℝ) := by
      push_cast at hRb ⊢
      have : (64 : ℝ) * ((4897 * 2 ^ T + 98) * Q) + 256 ≤ c₁ * Q := by
        simp only [c₁]; nlinarith
      nlinarith
    exact_mod_cast this
  refine ⟨fun t ht d' hd'1 hd' => ?_, fun t ht => ?_⟩
  · have hM : m ≤ d + m - d' := by omega
    have hmN' : N₀ + 8 ≤ m := by exact_mod_cast hmN
    apply t11num_of_bounds (by omega) ((hR64 t (htT t ht) d' hd').trans hM)
    apply hN₀ _ a (by omega)
    have : (m : ℝ) ≤ (d + m - d' : ℕ) := by exact_mod_cast hM
    linarith
  · have := hR64 t (htT t ht) 0 (Nat.zero_le _)
    omega

/-- **Theorem 11 holds.** -/
theorem theorem11_holds (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) (hHax : HaxellIT)
    (hBB : BonamiBeckner) : Theorem11 := by
  classical
  obtain ⟨η, hη, hcube⟩ := t11_cube hFink hFM hHax hBB
  obtain ⟨C, hC, hnum⟩ := t11_numerics hη
  refine ⟨C, hC, fun d m r A hr hbal hrow hm P hP => ?_⟩
  obtain ⟨hn1, hn2⟩ := hnum d m r A.card hr hm
  apply box_of_cube _ P hP
  intro Q hQ
  set Ac := A.map boxSplit.symm.toEmbedding
  set O : Finset (Fin (d + m)) := (univ : Finset (Fin d)).map (Fin.castAddEmb m)
  have hOc : O.card = d := by simp [O]
  have hAc : Ac.card = A.card := card_map _
  have hrowC : ∀ u₀ : Cube (d + m), (Ac.filter fun u => ∀ k ∈ O, u k = u₀ k).card ≤ 2 * r := by
    intro u₀
    refine le_trans (card_le_card (t := (A.filter fun p => p.1 = (boxSplit u₀).1).map boxSplit.symm.toEmbedding) ?_)
      (by rw [card_map]; exact hrow _)
    intro u hu
    obtain ⟨huA, hag⟩ := mem_filter.mp hu
    obtain ⟨p, hp, rfl⟩ := mem_map.mp huA
    refine mem_map.mpr ⟨p, mem_filter.mpr ⟨hp, ?_⟩, rfl⟩
    funext i
    have h := hag (Fin.castAdd m i) (by simp [O])
    rw [boxSplit_fst]
    have e : p = boxSplit (boxSplit.symm p) := by simp
    rw [e, boxSplit_fst]
    simpa using h
  have := hcube (d + m) O r Ac hbal hrowC
    (fun t ht d' hd'1 hd' => by rw [hAc]; exact hn1 t ht d' hd'1 (hOc ▸ hd'))
    (fun t ht => hn2 t ht) Q hQ
  exact this

end X1362
