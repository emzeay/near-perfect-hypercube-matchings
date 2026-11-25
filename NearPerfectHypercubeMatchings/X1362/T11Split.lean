import X1362.T11Final

/-!
# Theorem 11 for an arbitrary split

Theorem 11 read in `Q_n` with any set `O` of outer coordinates: rows are the
fibres of the restriction to `O`. This is the form used for rows of the
directed finish, whose secondary buffer is a set of inner coordinates
(`directed-finish.md` l. 186–200).
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

/-- **Theorem 11 for an arbitrary split.** -/
theorem theorem11_split (h11 : Theorem11) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (O : Finset (Fin n)) (r : ℕ) (A : Finset (Cube n)), 1 ≤ r →
      PhaseBal A →
      (∀ u₀ : Cube n, (A.filter fun u => ∀ k ∈ O, u k = u₀ k).card ≤ 2 * r) →
      C * ((r + 1) * √(O.card + 1) + Real.log (A.card + 2)) ≤ (n - O.card : ℕ) →
      ∀ P : SimpleGraph (Cube n), IsPairingOn (univ \ A) P →
        ∃ F, IsCompanionOn (cubeGraph n) (univ \ A) P F := by
  classical
  obtain ⟨C, hC, h⟩ := h11
  refine ⟨C, hC, fun n O r A hr hbal hrow hm P hP => ?_⟩
  set A' := A.map (splitO O).toEmbedding
  have hbal' : PhaseBalBox A' := phaseBalBox_splitO O hbal
  have hA'c : A'.card = A.card := card_map _
  have hrow' : ∀ x, (A'.filter fun p => p.1 = x).card ≤ 2 * r := by
    intro x
    set u₀ : Cube n := (splitO O).symm (x, fun _ => false)
    have hu0 : (splitO O u₀).1 = x := by simp [u₀]
    have e : A'.filter (fun p => p.1 = x) = (A.filter fun u => ∀ k ∈ O, u k = u₀ k).map
        (splitO O).toEmbedding := by
      ext p
      simp only [A', mem_filter, mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hx⟩
        exact ⟨u, ⟨hu, (splitO_fst_eq_iff O u u₀).mp (by rw [hx, hu0])⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hag⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by rw [(splitO_fst_eq_iff O u u₀).mpr hag, hu0]⟩
    rw [e, card_map]; exact hrow u₀
  have hmapU : (univ \ A').map (splitO O).symm.toEmbedding = univ \ A := by
    ext u
    simp only [mem_map, mem_sdiff, mem_univ, true_and, Equiv.toEmbedding_apply, A']
    constructor
    · rintro ⟨p, hp, rfl⟩ hu
      exact hp ⟨_, hu, by simp⟩
    · intro hu
      refine ⟨splitO O u, fun ⟨v, hv, he⟩ => ?_, by simp⟩
      rw [(splitO O).injective he] at hv; exact hu hv
  have hL : IsPairingOn ((univ \ A').map (splitO O).symm.toEmbedding) P := by rw [hmapU]; exact hP
  have hP' : IsPairingOn (univ \ A') (splitP O P) := isPairingOn_comap hL
  obtain ⟨F', hF'⟩ := h O.card (n - O.card) r A' hr hbal' hrow' (by rw [hA'c]; exact hm) _ hP'
  have := companion_map (splitO O).symm.toEmbedding (boxHost O.card (n - O.card)) (cubeGraph n)
    (fun p q h => ((splitIsoO O).symm.map_adj_iff).mpr h) hL hF'
  rw [hmapU] at this
  exact ⟨_, this⟩

end X1362
