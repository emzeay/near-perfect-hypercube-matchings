import X1362.SurvB3
import X1362.FR9

/-!
# Survivor assembly, stage R2: the reserve on the actual sample

`X1362-proof.md` l. 2723–2776 and 3108–3114. The flags are selected after
the sample (`flat_reserve_out`) with
* tag sets `A v`: the background addresses of the closed neighbourhood of
  `v` and of the `J` mates of those labels (so the tag test bounds the
  reserve hits that can change exposures near `v`);
* two counting functionals: the `J`-matched labels (one address each) and
  the switchable guard holes (the addresses of the hole and its two arms).
The output (**`reserve_stage`**): the flag degree bounds, the reserve mass,
the reserve expansion, the tag bound, at most `6ρ·#matched` matched reserve
labels and at most `18ρ|Sw|` guards met by the reserve.
-/

namespace X1362

open Finset

variable {n : ℕ}

open Classical in
/-- The tag set of a label: the addresses of its closed neighbourhood and of their mates. -/
noncomputable def tagA (Ob : Finset (Fin n)) (J : SimpleGraph (Cube n)) (v : Cube n) : Finset (Cube Ob.card) :=
  ((insert v (univ.filter fun u => (cubeGraph n).Adj v u)) ∪
    univ.filter fun u => ∃ w, (w = v ∨ (cubeGraph n).Adj v w) ∧ J.Adj w u).image fun u => (splitO Ob u).1

open Classical in
/-- **The reserve on the actual sample.** -/
theorem reserve_stage (Ob : Finset (Fin n)) (J : SimpleGraph (Cube n)) (G3 : Finset (Cube n))
    (a1 a2 : Cube n → Cube n) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hD : 6 ≤ Ob.card)
    (aMax Γt kt : ℕ) (haMax : ∀ v, (tagA Ob J v).card ≤ aMax)
    (hΓt : ∀ z, (univ.filter fun v => z ∈ tagA Ob J v).card ≤ Γt)
    {q₁ q₂ : ℝ} (hq1 : 2 * Real.exp (-(ρ ^ 2 * Ob.card / 2)) ≤ q₁)
    (hq2 : Real.exp (-((((Ob.card : ℝ) - 3) * ρ ^ 4 / 2) ^ 2) / (2 * Ob.card)) ≤ q₁)
    (hq3 : ((aMax.choose kt : ℕ) : ℝ) * ρ ^ kt ≤ q₂) (hq₁1 : 2 * q₁ < 1) (hq₂1 : 2 * q₂ < 1)
    (hsmall : 2 * q₁ * (((4 * Ob.card + aMax) * (Ob.card + 3 * Ob.card ^ 3 + 4 * Ob.card ^ 4) : ℕ) : ℝ) +
      2 * q₂ * (((4 * Ob.card + aMax) * Γt : ℕ) : ℝ) ≤ 1 / 2)
    (T : Finset (Fin (n - Ob.card))) (hT : 0 < T.card) :
    ∃ F : Finset (Cube Ob.card),
      (∀ x, ρ * Ob.card / 2 ≤ ((flagD F x).card : ℝ) ∧ (flagD F x).card ≤ ⌊2 * ρ * Ob.card⌋₊) ∧
      (((univ.filter fun q : Cube Ob.card × Cube (n - Ob.card) => q.1 ∈ F).card : ℝ) ≤
        3 * 2 * ρ * 2 ^ (Ob.card + (n - Ob.card))) ∧
      (∀ b sc : ℕ, (b : ℝ) * 580 ≤ ρ ^ 6 * (Ob.card - Real.logb 2 (6 * sc / ρ)) →
        ∀ S ⊆ F, S.card ≤ sc → b * S.card ≤ bdryTo S (F \ S)) ∧
      (∀ v, ((tagA Ob J v).filter fun z => z ∈ F).card < kt) ∧
      ((((univ.filter fun u : Cube n => ∃ w, J.Adj u w).filter fun u => (splitO Ob u).1 ∈ F).card : ℝ) ≤
        3 * 2 * ρ * (univ.filter fun u : Cube n => ∃ w, J.Adj u w).card) ∧
      (((G3.filter fun u => (splitO Ob u).1 ∈ F ∨ (splitO Ob (a1 u)).1 ∈ F ∨ (splitO Ob (a2 u)).1 ∈ F).card : ℝ) ≤
        3 * 2 * ρ * (3 * G3.card)) ∧
      (∀ u v, resW F T u v = resW F T v u) ∧
      (∀ u v, resW F T u v ≠ 0 → u.1 ∉ F ∧ v.1 ∉ F ∧ (boxHost Ob.card (n - Ob.card)).Adj u v) ∧
      (∀ u v, u.1 ∉ F → v.1 ∉ F → (boxHost Ob.card (n - Ob.card)).Adj u v → 1 ≤ resW F T u v) ∧
      (∀ u v, resW F T u v ≤ 1 + (⌊2 * ρ * Ob.card⌋₊ : ℝ) / T.card) ∧
      (∀ v : Cube Ob.card × Cube (n - Ob.card), v.1 ∉ F → ∑ u, resW F T v u = (Ob.card : ℝ) + ((n - Ob.card : ℕ) : ℝ)) := by
  set Jm := univ.filter fun u : Cube n => ∃ w, J.Adj u w
  let items : Fin 2 → Finset (Cube n ⊕ Cube n) := ![Jm.map Function.Embedding.inl, G3.map Function.Embedding.inr]
  let B : Cube n ⊕ Cube n → Finset (Cube Ob.card) := Sum.elim (fun u => {(splitO Ob u).1})
    (fun u => {(splitO Ob u).1, (splitO Ob (a1 u)).1, (splitO Ob (a2 u)).1})
  obtain ⟨F, hdeg, hmass, hexp, htag, hfun, hw1, hw2, hw3, hw4, hw5⟩ :=
    flat_reserve_out hρ0 hρ1 hD (tagA Ob J) aMax haMax Γt hΓt kt hq1 hq2 hq3 hq₁1 hq₂1 hsmall items B T hT
  refine ⟨F, hdeg, ?_, hexp, htag, ?_, ?_, hw1, hw2, hw3, hw4, hw5⟩
  · have := hmass; push_cast at this ⊢; linarith
  · have h0 := hfun 0
    simp only [items, Matrix.cons_val_zero, B] at h0
    rw [filter_map, card_map, sum_map] at h0
    simp only [Function.Embedding.inl_apply, Sum.elim_inl, mem_singleton, exists_eq_left,
      card_singleton, Nat.cast_one, sum_const, nsmul_eq_mul, mul_one] at h0
    have e : (Jm.filter fun u => (splitO Ob u).1 ∈ F) =
        Jm.filter ((fun b : Cube n ⊕ Cube n => ∃ z ∈ B b, z ∈ F) ∘ Function.Embedding.inl) := by
      ext u; simp [B]
    rw [e]
    push_cast at h0 ⊢
    convert h0 using 2
    · ring
  · have h1 := hfun 1
    simp only [items, Matrix.cons_val_one, Matrix.cons_val_zero, B] at h1
    rw [filter_map, card_map, sum_map] at h1
    have e : (G3.filter fun u => (splitO Ob u).1 ∈ F ∨ (splitO Ob (a1 u)).1 ∈ F ∨ (splitO Ob (a2 u)).1 ∈ F) =
        G3.filter ((fun b : Cube n ⊕ Cube n => ∃ z ∈ B b, z ∈ F) ∘ Function.Embedding.inr) := by
      ext u; simp [B]
    rw [e]
    refine h1.trans ?_
    push_cast
    have hsum : ∑ u ∈ G3, ((Sum.elim (fun u => ({(splitO Ob u).1} : Finset (Cube Ob.card)))
        (fun u => {(splitO Ob u).1, (splitO Ob (a1 u)).1, (splitO Ob (a2 u)).1})
        (Function.Embedding.inr u)).card : ℝ) ≤ 3 * G3.card := by
      calc _ ≤ ∑ _u ∈ G3, (3 : ℝ) := by
            apply sum_le_sum; intro u _
            simp only [Function.Embedding.inr_apply, Sum.elim_inr]
            have h1 := card_insert_le (splitO Ob u).1 {(splitO Ob (a1 u)).1, (splitO Ob (a2 u)).1}
            have h2 := card_insert_le (splitO Ob (a1 u)).1 {(splitO Ob (a2 u)).1}
            rw [card_singleton] at h2
            exact_mod_cast h1.trans (by omega)
        _ = 3 * G3.card := by rw [sum_const, nsmul_eq_mul]; ring
    rw [show (2 : ℝ) + 1 = 3 by norm_num]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)

end X1362
