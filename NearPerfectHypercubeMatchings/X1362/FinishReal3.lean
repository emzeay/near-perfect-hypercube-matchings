import X1362.FinishReal2

/-!
# Directed finish: crossing moments

The actual crossing labels realize the formal moments exactly on the parity
coordinate and on the marked axis of each row (`cross_moment`). Summed over
all crossing requests, the formal moments are `netMomG c` (`cross_formal`).
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ} {U : Finset (Cube d)} {c : ReqCntG (SurvRow U) m} {mk : Cube d → Option (Fin m)}
  {Rep : ℕ}

open Classical in
lemma cross_formal (x : SurvRow U) (g : Cube m → ℤ) :
    ∑ r : CrIdx U c, ((if r.1.1 = x then g r.1.2.2 else 0) - (if r.1.2.1 = x then g r.1.2.2 else 0)) =
      ∑ y, ∑ t, ((c x y t : ℤ) - c y x t) * g t := by
  classical
  rw [Fintype.sum_sigma]
  have hc : ∀ p : SurvRow U × SurvRow U × Cube m, ∑ _j : Fin (c p.1 p.2.1 p.2.2),
      ((if p.1 = x then g p.2.2 else 0) - (if p.2.1 = x then g p.2.2 else 0)) =
      (c p.1 p.2.1 p.2.2 : ℤ) * ((if p.1 = x then g p.2.2 else 0) - (if p.2.1 = x then g p.2.2 else 0)) := by
    intro p; rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [sum_congr rfl fun p _ => hc p]
  simp_rw [mul_sub, sum_sub_distrib]
  have e1 : ∑ p : SurvRow U × SurvRow U × Cube m, (c p.1 p.2.1 p.2.2 : ℤ) * (if p.1 = x then g p.2.2 else 0) =
      ∑ y, ∑ t, (c x y t : ℤ) * g t := by
    rw [Fintype.sum_prod_type]; simp only
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (by simp)]
    simp [Fintype.sum_prod_type]
  have e2 : ∑ p : SurvRow U × SurvRow U × Cube m, (c p.1 p.2.1 p.2.2 : ℤ) * (if p.2.1 = x then g p.2.2 else 0) =
      ∑ y, ∑ t, (c y x t : ℤ) * g t := by
    rw [Fintype.sum_prod_type]; simp only
    apply sum_congr rfl; intro y _
    rw [Fintype.sum_prod_type]; simp only
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (by simp)]
    simp
  rw [e1, e2, ← sum_sub_distrib]
  apply sum_congr rfl; intro y _; rw [← sum_sub_distrib]; apply sum_congr rfl; intro t _; ring

open Classical in
/-- **Crossing labels realize the formal moments on parity and the marked axis.** -/
lemma cross_moment {P : SimpleGraph (Cube d × Cube m)} {A : Cube d → Finset (Cube m)}
    (hkept : ∀ x y t, 0 < c x y t → (keptG U (blockG P mk)).Adj x y)
    {f : FRq U c mk Rep → Cube m} (hcand : ∀ r, f r ∈ fcand P A r) (r : CrIdx U c) (x : SurvRow U)
    (k : Option (Fin m)) (hk : k = none ∨ k = mk x.1) :
    ∑ w ∈ tagsAt f (Sum.inl r) x.1, moment x.1 w k =
      (if r.1.1 = x then unitMom r.1.2.2 k else 0) - (if r.1.2.1 = x then unitMom r.1.2.2 k else 0) := by
  classical
  have hpos : 0 < c r.1.1 r.1.2.1 r.1.2.2 := by have := r.2.isLt; omega
  have hadj : (cubeGraph d).Adj r.1.1.1 r.1.2.1.1 := (hkept _ _ _ hpos).1
  have hne : r.1.1 ≠ r.1.2.1 := fun h => hadj.ne (congrArg Subtype.val h)
  have hc := hcand (Sum.inl r)
  simp only [fcand, crossCand, mem_filter, mem_univ, true_and] at hc
  obtain ⟨hs, ha1, ha2, -, -, -⟩ := hc
  set w := f (Sum.inl r)
  -- the tail and head signs
  have hpd : psgn r.1.2.1.1 = - psgn r.1.1.1 := by
    obtain ⟨i, hi⟩ := cubeGraph_adj_iff_flip.mp hadj
    rw [hi, psgn_flip]
  rw [tagsAt_inl]
  by_cases h1 : r.1.1 = x
  · have h2 : ¬ r.1.2.1 = x := fun h => hne (h1.trans h.symm)
    have h1' : r.1.1.1 = x.1 := congrArg Subtype.val h1
    rw [if_pos (Or.inl h1'), if_pos h1, if_neg h2, sum_singleton, sub_zero]
    rcases hk with rfl | hk
    · simp only [moment, unitMom]; rw [← h1']; exact hs
    · cases hmx : mk x.1 with
      | none => rw [hk, hmx]; simp only [moment, unitMom]; rw [← h1']; exact hs
      | some j =>
        rw [hk, hmx]
        simp only [moment, unitMom]
        rw [← h1', hs, one_mul]
        have : agreeOn (mk r.1.1.1) r.1.2.2 w := ha1
        rw [h1', hmx] at this
        simp only [agreeOn] at this; exact congrArg zsgn this
  · by_cases h2 : r.1.2.1 = x
    · have h2' : r.1.2.1.1 = x.1 := congrArg Subtype.val h2
      rw [if_pos (Or.inr h2'), if_neg h1, if_pos h2, sum_singleton, zero_sub]
      have hs' : psgn x.1 * psgn w = -1 := by rw [← h2', hpd]; linarith
      rcases hk with rfl | hk
      · simp only [moment, unitMom]; rw [hs']
      · cases hmx : mk x.1 with
        | none => rw [hk, hmx]; simp only [moment, unitMom]; rw [hs']
        | some j =>
          rw [hk, hmx]
          simp only [moment, unitMom]
          rw [hs']
          have : agreeOn (mk r.1.2.1.1) r.1.2.2 w := ha2
          rw [h2', hmx] at this
          simp only [agreeOn] at this; show -1 * zsgn (f (Sum.inl r) j) = -zsgn (r.1.2.2 j); rw [show f (Sum.inl r) j = r.1.2.2 j from this]; ring
    · have h1' : ¬ r.1.1.1 = x.1 := fun h => h1 (Subtype.ext h)
      have h2' : ¬ r.1.2.1.1 = x.1 := fun h => h2 (Subtype.ext h)
      rw [if_neg (by tauto), if_neg h1, if_neg h2, sum_empty]; ring

end X1362
