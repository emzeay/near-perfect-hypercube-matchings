import X1362.T14Grow

/-!
# Net weights of the small populations

`X1362-proof.md` l. 2017–2035, 2262–2266. For a set `Z` of labels whose
tag law is dominated by `m ν` (vacuous when `Z` is empty),
`|J_Z - |Z|(d - log₂ |Z|)| ≤ |Z|(1 + 32√2 R + θ d)` where
`R = √d √(√d √(log m))` and every label of `Z` has at most `θd` erased
neighbouring tags (**`setnet_Z`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
lemma tag_mult (t : Cube d) : (univ.filter fun z : Lab d => z.2 = t).card ≤ 2 := by
  have : (univ.filter fun z : Lab d => z.2 = t) ⊆ {(false, t), (true, t)} := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    obtain ⟨b, t'⟩ := z
    simp only at hz; subst hz
    cases b <;> simp
  exact (card_le_card this).trans (card_le_two)

open Classical in
lemma missing_le (Z : Finset (Lab d)) {θ : ℝ} (hρ : ∀ v ∈ Z, (C.rho v : ℝ) ≤ θ * d) :
    ((∑ z ∈ Z, ((univ : Finset (Fin d)) \ C.actDir z).card : ℕ) : ℝ) ≤ θ * d * Z.card := by
  push_cast
  rw [mul_comm (θ * d), ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum; intro z hz
  refine le_trans ?_ (hρ z hz)
  have : (univ : Finset (Fin d)) \ C.actDir z = univ.filter fun i => flip i z.2 ∈ C.Om := by
    ext i
    rw [mem_sdiff, mem_filter]
    unfold actDir
    rw [mem_filter]
    simp only [Act, mem_univ, true_and, flipL_some, not_not]
  rw [this]; rfl

open Classical in
/-- **The net weight of one population.** -/
theorem setnet_Z {ν : Cube d → ℝ} (hν : IsLaw ν) {m : ℝ} (hm : 1 ≤ m) (Z : Finset (Lab d)) {θ : ℝ}
    (hρ : ∀ v ∈ Z, (C.rho v : ℝ) ≤ θ * d)
    (hle : Z.Nonempty → ∀ t, setLaw Prod.snd Z t ≤ m * ν t) :
    |C.netAct ν Z - Z.card * (d - logb 2 Z.card)| ≤
      Z.card * (1 + 32 * √2 * (√d * √(√d * √(log m))) + θ * d) := by
  rcases Z.eq_empty_or_nonempty with h | h
  · subst h
    simp [netAct, sumAct]
  · rw [netAct_eq]
    have := set_net Prod.snd (fun t => tag_mult t) h hν hm (hle h) C.actDir
    have hmiss := C.missing_le Z hρ
    calc _ ≤ _ := this
      _ ≤ _ := by nlinarith

end ErasedChart

end X1362
