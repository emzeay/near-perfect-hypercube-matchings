import X1362.T14CaseB3

/-!
# The slab swap

`X1362-proof.md` l. 2287 ("Name the nearly full slab zero"). The map
`swp i₀ : (s, x) ↦ (!s, flip i₀ x)` is an automorphism of the label graph
that preserves `lpar` and exchanges the two slabs. Transporting an erased
chart along it (`ErasedChart.swap`) preserves every quantity in the
statement of the mixed case, so the orientation with slab one nearly full
reduces to the one with slab zero nearly full.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- The slab swap composed with a coordinate flip. -/
def swp (i₀ : Fin d) (v : Lab d) : Lab d := (!v.1, flip i₀ v.2)

lemma swp_swp (i₀ : Fin d) (v : Lab d) : swp i₀ (swp i₀ v) = v := by
  simp [swp, flip_flip]

lemma swp_inj (i₀ : Fin d) : Function.Injective (swp i₀) := fun a b h => by
  rw [← swp_swp i₀ a, h, swp_swp]

lemma swp_flipL (i₀ : Fin d) (s : Option (Fin d)) (v : Lab d) :
    swp i₀ (flipL s v) = flipL s (swp i₀ v) := by
  cases s with
  | none => rfl
  | some i => simp [swp, flipL, flip_comm']

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

lemma lpar_swp (i₀ : Fin d) (v : Lab d) : lpar (swp i₀ v) = lpar v := by
  obtain ⟨b, x⟩ := v
  simp only [lpar, swp]
  rw [parity_flip]
  cases b <;> simp [add_assoc, zmod2_one_add_one]

lemma swp_adj (i₀ : Fin d) {u v : Lab d} : (labG d).Adj (swp i₀ u) (swp i₀ v) ↔ (labG d).Adj u v := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have := congrArg (swp i₀) hs
    rwa [swp_swp, swp_flipL, swp_swp] at this
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, swp_flipL]⟩

lemma swp_snd (i₀ : Fin d) (v : Lab d) : (swp i₀ v).2 = flip i₀ v.2 := rfl

lemma swp_fst (i₀ : Fin d) (v : Lab d) : (swp i₀ v).1 = !v.1 := rfl

namespace ErasedChart

lemma tgt_swp (i₀ : Fin d) (p : Lab d × Fin d) : tgt (swp i₀ p.1, p.2) = swp i₀ (tgt p) := by
  unfold tgt; rw [swp_flipL]

/-- The chart transported along the slab swap. -/
def swap (C : ErasedChart d) (i₀ : Fin d) : ErasedChart d where
  M := C.M.comap (swp i₀)
  hMle := by
    intro u v h
    rw [SimpleGraph.comap_adj] at h
    exact (swp_adj i₀).mp (C.hMle h)
  hMm := by
    intro x y z h1 h2
    rw [SimpleGraph.comap_adj] at h1 h2
    exact swp_inj i₀ (C.hMm _ _ _ h1 h2)
  hmax := by
    intro u v h
    rcases C.hmax _ _ ((swp_adj i₀).mpr h) with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨swp i₀ w, by rw [SimpleGraph.comap_adj, swp_swp]; exact hw⟩
    · exact Or.inr ⟨swp i₀ w, by rw [SimpleGraph.comap_adj, swp_swp]; exact hw⟩
  Om := C.Om.image (flip i₀)

variable (C : ErasedChart d) (i₀ : Fin d)

lemma flip_inj' (i₀ : Fin d) : Function.Injective (flip i₀ : Cube d → Cube d) := fun a b h => by
  rw [← flip_flip i₀ a, h, flip_flip]

lemma swap_Act (v : Lab d) : (C.swap i₀).Act (swp i₀ v) ↔ C.Act v := by
  unfold Act swap
  simp only [swp_snd, mem_image]
  constructor
  · intro h hv; exact h ⟨v.2, hv, rfl⟩
  · rintro h ⟨w, hw, hwv⟩; exact h (by rw [← flip_inj' i₀ hwv]; exact hw)

lemma swap_Adj {u v : Lab d} : (C.swap i₀).M.Adj (swp i₀ u) (swp i₀ v) ↔ C.M.Adj u v := by
  show C.M.Adj (swp i₀ (swp i₀ u)) (swp i₀ (swp i₀ v)) ↔ _
  rw [swp_swp, swp_swp]

lemma swap_Cov (v : Lab d) : (C.swap i₀).Cov (swp i₀ v) ↔ C.Cov v := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨swp i₀ w, ?_⟩
    rw [← swp_swp i₀ w] at hw
    exact (C.swap_Adj i₀).mp hw
  · rintro ⟨w, hw⟩
    exact ⟨swp i₀ w, (C.swap_Adj i₀).mpr hw⟩

lemma swap_Hole (v : Lab d) : (C.swap i₀).Hole (swp i₀ v) ↔ C.Hole v := by
  unfold Hole; rw [swap_Act, swap_Cov]

lemma swap_mate {v : Lab d} (h : C.Cov v) : (C.swap i₀).mate (swp i₀ v) = swp i₀ (C.mate v) :=
  (C.swap i₀).mate_eq ((C.swap_Adj i₀).mpr (C.mate_adj h))

lemma swap_Good (B : Finset (Lab d)) (a : Lab d) :
    (C.swap i₀).Good (B.image (swp i₀)) (swp i₀ a) ↔ C.Good B a := by
  unfold Good
  by_cases hc : C.Cov a
  · rw [swap_mate C i₀ hc, swap_Act, swap_Cov, (swp_inj i₀).mem_finset_image]
  · have : ¬ (C.swap i₀).Cov (swp i₀ a) := by rw [swap_Cov]; exact hc
    simp [hc, this]

open Classical in
lemma swap_rho (v : Lab d) : (C.swap i₀).rho (swp i₀ v) = C.rho v := by
  unfold rho
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, swap, swp_snd, mem_image]
  constructor
  · rintro ⟨w, hw, hwv⟩
    rw [flip_comm' i i₀] at hwv
    rw [← flip_inj' i₀ hwv]; exact hw
  · intro h; exact ⟨_, h, flip_comm' _ _ _⟩

end ErasedChart

end X1362
