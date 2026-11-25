import X1362.T7Fin9

/-!
# The theorem X1362 and its reduction

`main-proof.md` l. 1–26.

**Theorem (X1362).** There are absolute constants `ε > 0` and `n₀` such that
every matching in `Q_n`, `n ≥ n₀`, with at most `2^{n - n^{1-ε}}` uncovered
vertices of each physical parity extends to a Hamilton cycle.

The reduction extends the matching to a maximal one. It then splits into the
perfect case `k = 0` (Fink), the small-hole range `1 ≤ k ≤ n/128` (Theorem 7,
checked) and the high-hole range `n/128 < k ≤ 2^{n-n^{1-ε}}`. The high-hole
range is the named internal claim `HighHoleBranch`.
-/

namespace X1362

open SimpleGraph

/-- **The statement of X1362** (`main-proof.md` l. 3–6). -/
def X1362Statement : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ M : (cubeGraph n).Subgraph, M.IsMatching →
    (((holes M).filter fun x => IsEven x).card : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (1 - ε)) →
    (((holes M).filter fun x => ¬ IsEven x).card : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (1 - ε)) →
    ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges

/-- **The high-hole branch** (`main-proof.md` l. 28–73), an internal claim not
yet formalized: for `n ≥ n₀`, a maximal matching with `k` holes of each parity,
`n < 128 k ≤ 128 · 2^{n - n^{1-ε}}`, extends to a Hamilton cycle. -/
def HighHoleBranch (ε : ℝ) (n₀ : ℕ) : Prop :=
  ∀ n : ℕ, n₀ ≤ n → ∀ M : (cubeGraph n).Subgraph, IsMaximalMatching M → ∀ k : ℕ,
    ((holes M).filter fun x => IsEven x).card = k → n < 128 * k →
    (k : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (1 - ε)) →
    ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges

/-- **The perfect case** (`main-proof.md` l. 14): Fink's theorem. -/
theorem perfect_case (hFink : FinkPerfectPairing) {n : ℕ} (hn : 2 ≤ n)
    (M : (cubeGraph n).Subgraph) (hM : M.IsMatching) (hH : holes M = ∅) :
    ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges := by
  classical
  have hv : ∀ x, x ∈ M.verts := by
    intro x
    by_contra hx
    have : x ∈ holes M := mem_holes.mpr hx
    rw [hH] at this; exact Finset.notMem_empty _ this
  have hP : IsPairing M.spanningCoe := fun x => hM (hv x)
  obtain ⟨F, hF⟩ := hFink n hn _ hP
  have hyp : ContractionHyp (cubeGraph n) id M.spanningCoe F :=
    { surj := Function.surjective_id
      pairing := hP
      companion_perfect := hF.perfect
      disjoint := hF.disjoint
      connected := hF.connected
      twin_paired := fun x y hne h => absurd h hne
      companion_phys := fun x y h => hF.le_host h
      pair_phys := fun x y h _ => M.adj_sub h
      separated := fun x y _ ⟨x', hx', h⟩ _ => hx' h }
  obtain ⟨a, p, hp, -, hM'⟩ := hyp.exists_hamiltonianCycle
  exact ⟨a, p, hp, fun u v h => hM' u v h h.ne⟩

/-- **X1362 from its branches** (`main-proof.md` l. 8–26): the perfect case,
the small-hole branch (checked) and the high-hole branch. -/
theorem x1362_of_highHole (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault)
    {ε : ℝ} (hε : 0 < ε) {n₀ : ℕ} (hn₀ : 512 ≤ n₀) (hHigh : HighHoleBranch ε n₀) :
    X1362Statement := by
  classical
  refine ⟨ε, hε, n₀, fun n hn M₀ hM₀ hbe _ => ?_⟩
  obtain ⟨M, hle, hM, hsub⟩ := exists_maximal_extension M₀ hM₀
  set k := ((holes M).filter fun x => IsEven x).card with hk
  have hkle : (k : ℝ) ≤ 2 ^ ((n : ℝ) - (n : ℝ) ^ (1 - ε)) := by
    refine le_trans ?_ hbe
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)
  -- a cycle containing `M` contains `M₀`
  suffices h : ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges by
    obtain ⟨a, p, hp, hpM⟩ := h
    exact ⟨a, p, hp, fun u v huv => hpM u v (hle.2 huv)⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk1
  · -- perfect
    have hodd := (holes_even_card_eq_odd (by omega) hM.1).symm.trans hk.symm
    rw [hk0] at hodd
    have hH : holes M = ∅ := by
      have := Finset.card_filter_add_card_filter_not (s := holes M) (fun x => IsEven x)
      rw [← hk, hk0, hodd] at this
      exact Finset.card_eq_zero.mp this.symm
    exact perfect_case hFink (by omega) M hM.1 hH
  by_cases hsmall : 128 * k ≤ n
  · exact small_hole_branch hFink hFM M hM hk.symm hk1 hsmall (by omega)
  · exact hHigh n hn M hM k hk.symm (by omega) hkle

end X1362
