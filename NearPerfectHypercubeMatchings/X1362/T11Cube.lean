import X1362.Coarsen

/-!
# Theorem 11 in cube form, with coarsening

`guarded-pure-deletions.md` l. 18–27. Take `Q_n` with outer coordinates `O`
and rows (fibres of the restriction to `O`) carrying at most `2r` deleted
labels. Remove the heavy outer axes `S` (fewer than `1/η`) from `O`. If
nothing remains, there is a single row and Theorem 7 applies
(`phaseBal_row`). Otherwise `t11_light` applies to the coarser split.
The numerical conditions are collected in `T11Num`.
-/

namespace X1362

open SimpleGraph Finset

/-- The numerical conditions of `t11_light`. -/
def T11Num (d m r a : ℕ) : Prop :=
  let K : ℕ → ℕ := fun B => ⌈2 * Real.pi * √d * B⌉₊ + B
  let L := 2 * K (2 * r) + 8 * K (8 * r)
  let R := r + 9 * L + 8
  let Gq := 2 * R + 1 + 4 * a * (2 * R * (2 * m) + 1)
  let Gt := 4 * m * Gq * (2 * a)
  64 * R + 256 ≤ m ∧ 4 * m * Gq + Gq + 2 * (2 * r) ≤ 2 ^ (m - 3) ∧
    2 * (4 * R + 2 * Gt + 4 * (2 * (2 * a) + 1)) + 8 < 2 ^ (m - 3) ∧
    128 * (9 * (2 * (2 * r + 2 * Gt)) + 144) * 4 ^ m ≤ 5 ^ m ∧ 41472 * L * 4 ^ m ≤ 5 ^ m

variable {n : ℕ}

/-- **Theorem 11 in cube form.** -/
theorem t11_cube (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) (hHax : HaxellIT)
    (hBB : BonamiBeckner) :
    ∃ η > (0 : ℝ), ∀ (n : ℕ) (O : Finset (Fin n)) (r : ℕ) (A : Finset (Cube n)), PhaseBal A →
      (∀ u₀ : Cube n, (A.filter fun u => ∀ k ∈ O, u k = u₀ k).card ≤ 2 * r) →
      (∀ t : ℕ, (t : ℝ) * η ≤ 1 → ∀ d', 1 ≤ d' → d' ≤ O.card → T11Num d' (n - d') (2 ^ t * r) A.card) →
      (∀ t : ℕ, (t : ℝ) * η ≤ 1 → 64 * (2 ^ t * r) + 256 ≤ n) →
      ∀ P : SimpleGraph (Cube n), IsPairingOn (univ \ A) P →
        ∃ F, IsCompanionOn (cubeGraph n) (univ \ A) P F := by
  classical
  obtain ⟨η, hη, hlight⟩ := t11_light hFink hFM hHax hBB
  refine ⟨η, hη, ?_⟩
  intro n O r A hbal hrow hnum hnum0 P hP
  have hPm := hP.isMatchingGraph
  set PO := splitP O P
  have hPOm : IsMatchingGraph PO := fun a b c h1 h2 => (splitO O).symm.injective (hPm _ _ _ h1 h2)
  -- the heavy axes
  set S' := univ.filter fun i : Fin O.card => η < expect (dirDens PO i)
  have hS' : (S'.card : ℝ) * η ≤ 1 := by
    have h1 : (S'.card : ℝ) * η ≤ ∑ i ∈ S', expect (dirDens PO i) := by
      have e : ∑ _i ∈ S', η = S'.card * η := by rw [sum_const, nsmul_eq_mul]
      rw [← e]
      exact sum_le_sum fun i hi => (mem_filter.mp hi).2.le
    have h2 : ∑ i ∈ S', expect (dirDens PO i) ≤ ∑ i, expect (dirDens PO i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        expect_nonneg fun w => dirDens_nonneg PO i w
    exact h1.trans (h2.trans (sum_dens_le_one PO hPOm))
  set D := S'.image (outO O)
  set O' := O \ D
  have hDO : D ⊆ O := by
    intro k hk; obtain ⟨i, -, rfl⟩ := mem_image.mp hk; exact outO_mem O i
  have hDc : D.card = S'.card := card_image_of_injective _ (outO_injective O)
  have hOO : O' ∪ D = O := sdiff_union_of_subset hDO
  have hrow' : ∀ u₀ : Cube n, (A.filter fun u => ∀ k ∈ O', u k = u₀ k).card ≤ 2 ^ S'.card * (2 * r) := by
    intro u₀
    have := card_agree_le A D O' (M := 2 * r) (by rw [hOO]; exact hrow) u₀
    rwa [hDc] at this
  have hO'c : O'.card ≤ O.card := card_le_card sdiff_subset
  rcases Nat.eq_zero_or_pos O'.card with h0 | hpos
  · -- a single row
    have hO'e : O' = ∅ := card_eq_zero.mp h0
    have hA : A.card ≤ 2 * (2 ^ S'.card * r) := by
      have := hrow' (fun _ => false)
      have e : A.filter (fun u => ∀ k ∈ O', u k = (fun _ => false) k) = A :=
        filter_true_of_mem fun u _ k hk => by rw [hO'e] at hk; exact absurd hk (notMem_empty k)
      rw [e] at this
      calc A.card ≤ 2 ^ S'.card * (2 * r) := this
        _ = 2 * (2 ^ S'.card * r) := by ring
    exact phaseBal_row hFink hFM A hbal hA (hnum0 _ hS') P hP
  · -- the coarser split
    set A' := A.map (splitO O').toEmbedding
    have hbal' : PhaseBalBox A' := phaseBalBox_splitO O' hbal
    have hA'c : A'.card = A.card := card_map _
    have hrowB : ∀ x, (A'.filter fun p => p.1 = x).card ≤ 2 * (2 ^ S'.card * r) := by
      intro x
      set u₀ : Cube n := (splitO O').symm (x, fun _ => false)
      have hu0 : (splitO O' u₀).1 = x := by simp [u₀]
      have e : A'.filter (fun p => p.1 = x) = (A.filter fun u => ∀ k ∈ O', u k = u₀ k).map
          (splitO O').toEmbedding := by
        ext p
        simp only [A', mem_filter, mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hx⟩
          exact ⟨u, ⟨hu, (splitO_fst_eq_iff O' u u₀).mp (by rw [hx, hu0])⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hag⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, by rw [(splitO_fst_eq_iff O' u u₀).mpr hag, hu0]⟩
      rw [e, card_map]
      calc _ ≤ 2 ^ S'.card * (2 * r) := hrow' u₀
        _ = 2 * (2 ^ S'.card * r) := by ring
    set P' := splitP O' P
    have hmapU : (univ \ A').map (splitO O').symm.toEmbedding = univ \ A := by
      ext u
      simp only [mem_map, mem_sdiff, mem_univ, true_and, Equiv.toEmbedding_apply, A']
      constructor
      · rintro ⟨p, hp, rfl⟩ hu
        exact hp ⟨_, hu, by simp⟩
      · intro hu
        refine ⟨splitO O' u, fun ⟨v, hv, he⟩ => ?_, by simp⟩
        rw [(splitO O').injective he] at hv; exact hu hv
    have hP' : IsPairingOn (univ \ A') P' := by
      have : IsPairingOn ((univ \ A').map (splitO O').symm.toEmbedding) P := by rw [hmapU]; exact hP
      exact isPairingOn_comap this
    have hlight' : ∀ i, expect (dirDens P' i) ≤ η := by
      intro i
      rw [expect_dirDens_split]
      have hk : outO O' i ∈ O' := outO_mem O' i
      have hkO : outO O' i ∈ O := (mem_sdiff.mp hk).1
      have hkD : outO O' i ∉ D := (mem_sdiff.mp hk).2
      obtain ⟨i', hi'⟩ := outO_surj O hkO
      have hni : i' ∉ S' := fun h => hkD (mem_image.mpr ⟨i', h, hi'⟩)
      have := expect_dirDens_split O P i'
      rw [hi'] at this
      rw [← this]
      simp only [S', mem_filter, mem_univ, true_and, not_lt] at hni
      exact hni
    obtain ⟨c1, c2, c3, c4, c5⟩ := hnum S'.card hS' O'.card hpos hO'c
    rw [← hA'c] at c2 c3 c4
    obtain ⟨F', hF'⟩ := hlight O'.card (n - O'.card) (2 ^ S'.card * r) hpos A' hbal' hrowB P' hP' hlight'
      c1 c2 c3 c4 c5
    have hL : IsPairingOn ((univ \ A').map (splitO O').symm.toEmbedding) P := by rw [hmapU]; exact hP
    have := companion_map (splitO O').symm.toEmbedding (boxHost O'.card (n - O'.card)) (cubeGraph n)
      (fun p q h => ((splitIsoO O').symm.map_adj_iff).mpr h) hL hF'
    rw [hmapU] at this
    exact ⟨_, this⟩

end X1362
