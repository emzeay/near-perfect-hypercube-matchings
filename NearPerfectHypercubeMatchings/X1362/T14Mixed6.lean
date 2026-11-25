import X1362.T14Mixed5

/-!
# The mixed case, part 6: the population net bound

`X1362-proof.md` l. 2113–2125. The common law is the uniform mixture of
`7 + 2d` laws: the tag laws of the seven small sets
`P, Q, T, U, G, X_H, Y_H` and the pair endpoint laws of each direction. With
`mixed_decomp`, `net_identity_tr` and `setnet_Z`:
`|Δ(|P| + |Q| - |T| - |U| - 2|G| + |X_H| - |Y_H|)| ≤ E + Σ errZ`
(**`pop7_bound`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- The predictor-error scale for the mixed case. -/
noncomputable def R7 (d : ℕ) : ℝ := √d * √(√d * √(log ((7 + 2 * d : ℕ) : ℝ)))

/-- The error allowance of a population of size `z` (mixed case). -/
noncomputable def errZ7 (d : ℕ) (θ N z : ℝ) : ℝ := z * (1 + 32 * √2 * R7 d + θ * d) + |z * logb 2 (N / z)|

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
/-- The components of the mixed-case mixture. -/
noncomputable def comps7 (C : ErasedChart d) (X Y A B : Finset (Lab d)) (k : ℕ) : Cube d → ℝ :=
  match k with
  | 0 => compLaw (A.filter fun v => v.1 = true)
  | 1 => compLaw (B.filter fun v => v.1 = true)
  | 2 => compLaw ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B)
  | 3 => compLaw ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A)
  | 4 => compLaw (A.filter fun a => C.Good B a)
  | 5 => compLaw (X.filter fun x => ¬ C.Cov x)
  | 6 => compLaw (Y.filter fun y => ¬ C.Cov y)
  | n + 7 => if h : n / 2 < d then
      (if n % 2 = 0 then compLaw (Yps C A B ⟨n / 2, h⟩) else compLaw ((Yps C A B ⟨n / 2, h⟩).image C.mate))
      else unifLaw

/-- The mixed-case common mixture. -/
noncomputable def cmix7 (C : ErasedChart d) (X Y A B : Finset (Lab d)) : Cube d → ℝ :=
  mixLaw (m := 7 + 2 * d) fun k => comps7 C X Y A B k.val

lemma comps7_isLaw (k : ℕ) : IsLaw (comps7 C X Y A B k) := by
  match k with
  | 0 => exact compLaw_isLaw _
  | 1 => exact compLaw_isLaw _
  | 2 => exact compLaw_isLaw _
  | 3 => exact compLaw_isLaw _
  | 4 => exact compLaw_isLaw _
  | 5 => exact compLaw_isLaw _
  | 6 => exact compLaw_isLaw _
  | n + 7 =>
    simp only [comps7]
    split_ifs
    · exact compLaw_isLaw _
    · exact compLaw_isLaw _
    · exact unifLaw_isLaw

lemma cmix7_isLaw : IsLaw (cmix7 C X Y A B) := mixLaw_isLaw (by omega) fun k => comps7_isLaw k.val

lemma setLaw_le_of_comp7 {Z : Finset (Lab d)} (hZ : Z.Nonempty) {k : ℕ} (hk : k < 7 + 2 * d)
    (hc : comps7 C X Y A B k = compLaw Z) (t : Cube d) :
    setLaw Prod.snd Z t ≤ ((7 + 2 * d : ℕ) : ℝ) * cmix7 C X Y A B t := by
  have := le_mixLaw (m := 7 + 2 * d) (fun k => comps7_isLaw (C := C) (X := X) (Y := Y) (A := A) (B := B) k.val)
    ⟨k, hk⟩ t
  simp only at this
  rw [hc] at this
  unfold compLaw at this; rw [if_pos hZ] at this; exact this

set_option maxHeartbeats 2000000 in
open Classical in
/-- **The population net bound in the mixed case.** -/
theorem pop7_bound (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {θ : ℝ}
    (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ θ * d) {N : ℝ} (hN0 : 0 < N) :
    |(d - logb 2 N) * (((A.filter fun v => v.1 = true).card : ℝ) + (B.filter fun v => v.1 = true).card -
        ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card -
        ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card -
        2 * (A.filter fun a => C.Good B a).card + (X.filter fun x => ¬ C.Cov x).card -
        (Y.filter fun y => ¬ C.Cov y).card)| ≤
      2 * (((S2 C A B).image tgt).filter fun y => C.mdir y ≠ none).card * (1 + 32 * √2 * R7 d) +
      2 * ((((B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))).card -
        ((S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card) : ℝ) +
      (((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
        (fun p => C.Act (tgt p) ∧ tgt p ∉ A)).card +
      eF C X Y + Lorph C A B + Limg C A B) +
      errZ7 d θ N (A.filter fun v => v.1 = true).card + errZ7 d θ N (B.filter fun v => v.1 = true).card +
      errZ7 d θ N ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card +
      errZ7 d θ N ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card +
      2 * errZ7 d θ N (A.filter fun a => C.Good B a).card + errZ7 d θ N (X.filter fun x => ¬ C.Cov x).card +
      errZ7 d θ N (Y.filter fun y => ¬ C.Cov y).card := by
  set ν := cmix7 C X Y A B
  have hν : IsLaw ν := cmix7_isLaw
  set m : ℝ := ((7 + 2 * d : ℕ) : ℝ)
  have hm : 1 ≤ m := by simp only [m]; norm_cast; omega
  have hmix : ∀ s : Fin d, (((S2 C A B).image tgt).filter fun y => C.mdir y = some s).Nonempty →
      (∀ t, setLaw Prod.snd (((S2 C A B).image tgt).filter fun y => C.mdir y = some s) t ≤ m * ν t) ∧
      (∀ t, setLaw Prod.snd ((((S2 C A B).image tgt).filter fun y => C.mdir y = some s).image C.mate) t ≤
        m * ν t) := by
    intro s hs
    have hs2 : (s : ℕ) < d := s.2
    constructor
    · intro t
      refine setLaw_le_of_comp7 hs (k := 2 * s + 7) (by omega) ?_ t
      simp only [comps7, show (2 * (s : ℕ)) / 2 = s by omega, show (2 * (s : ℕ)) % 2 = 0 by omega, dif_pos hs2,
        if_true]
      rfl
    · intro t
      refine setLaw_le_of_comp7 (hs.image _) (k := (2 * s + 1) + 7) (by omega) ?_ t
      simp only [comps7, show (2 * (s : ℕ) + 1) / 2 = s by omega, show (2 * (s : ℕ) + 1) % 2 = 1 by omega,
        dif_pos hs2, one_ne_zero, if_false]
      rfl
  have hni := net_identity_tr hN ν hν hm hmix
  rw [mixed_decomp hN ν] at hni
  have hactB : ∀ v ∈ B, C.Act v := fun v hv => (hN.hB v hv).1
  have hactA : ∀ v ∈ A, C.Act v := fun v hv => (hN.hA v hv).1
  have hZ1 := C.setnet_Z hν hm (A.filter fun v => v.1 = true) (fun v hv => hρ v (hactA v (mem_filter.mp hv).1))
    (fun h t => setLaw_le_of_comp7 h (k := 0) (by omega) rfl t)
  have hZ2 := C.setnet_Z hν hm (B.filter fun v => v.1 = true) (fun v hv => hρ v (hactB v (mem_filter.mp hv).1))
    (fun h t => setLaw_le_of_comp7 h (k := 1) (by omega) rfl t)
  have hZ3 := C.setnet_Z hν hm ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B)
    (fun v hv => hρ v (mem_filter.mp (mem_sdiff.mp hv).1).2.1)
    (fun h t => setLaw_le_of_comp7 h (k := 2) (by omega) rfl t)
  have hZ4 := C.setnet_Z hν hm ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A)
    (fun v hv => hρ v (mem_filter.mp (mem_sdiff.mp hv).1).2.1)
    (fun h t => setLaw_le_of_comp7 h (k := 3) (by omega) rfl t)
  have hZ5 := C.setnet_Z hν hm (A.filter fun a => C.Good B a) (fun v hv => hρ v (hactA v (mem_filter.mp hv).1))
    (fun h t => setLaw_le_of_comp7 h (k := 4) (by omega) rfl t)
  have hZ6 := C.setnet_Z hν hm (X.filter fun x => ¬ C.Cov x) (fun v hv => hρ v (hN.hX v (mem_filter.mp hv).1).1)
    (fun h t => setLaw_le_of_comp7 h (k := 5) (by omega) rfl t)
  have hZ7 := C.setnet_Z hν hm (Y.filter fun y => ¬ C.Cov y) (fun v hv => hρ v (hN.hY v (mem_filter.mp hv).1).1)
    (fun h t => setLaw_le_of_comp7 h (k := 6) (by omega) rfl t)
  rw [split_log hN0 (Nat.cast_nonneg _)] at hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 hZ7
  unfold errZ7
  rw [show (32 : ℝ) * √2 * R7 d = 32 * √2 * (√d * √(√d * √(log m))) from rfl]
  rw [abs_le] at hni hZ1 hZ2 hZ3 hZ4 hZ5 hZ6 hZ7 ⊢
  have l1 := neg_abs_le ((((A.filter fun v => v.1 = true).card : ℝ)) *
    logb 2 (N / ((A.filter fun v => v.1 = true).card : ℝ)))
  have l1' := le_abs_self ((((A.filter fun v => v.1 = true).card : ℝ)) *
    logb 2 (N / ((A.filter fun v => v.1 = true).card : ℝ)))
  have l2 := neg_abs_le ((((B.filter fun v => v.1 = true).card : ℝ)) *
    logb 2 (N / ((B.filter fun v => v.1 = true).card : ℝ)))
  have l2' := le_abs_self ((((B.filter fun v => v.1 = true).card : ℝ)) *
    logb 2 (N / ((B.filter fun v => v.1 = true).card : ℝ)))
  have l3 := neg_abs_le ((((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card : ℝ) *
    logb 2 (N / (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card : ℝ)))
  have l3' := le_abs_self ((((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card : ℝ) *
    logb 2 (N / (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card : ℝ)))
  have l4 := neg_abs_le ((((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card : ℝ) *
    logb 2 (N / (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card : ℝ)))
  have l4' := le_abs_self ((((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card : ℝ) *
    logb 2 (N / (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card : ℝ)))
  have l5 := neg_abs_le (((A.filter fun a => C.Good B a).card : ℝ) *
    logb 2 (N / ((A.filter fun a => C.Good B a).card : ℝ)))
  have l5' := le_abs_self (((A.filter fun a => C.Good B a).card : ℝ) *
    logb 2 (N / ((A.filter fun a => C.Good B a).card : ℝ)))
  have l6 := neg_abs_le (((X.filter fun x => ¬ C.Cov x).card : ℝ) *
    logb 2 (N / ((X.filter fun x => ¬ C.Cov x).card : ℝ)))
  have l6' := le_abs_self (((X.filter fun x => ¬ C.Cov x).card : ℝ) *
    logb 2 (N / ((X.filter fun x => ¬ C.Cov x).card : ℝ)))
  have l7 := neg_abs_le (((Y.filter fun y => ¬ C.Cov y).card : ℝ) *
    logb 2 (N / ((Y.filter fun y => ¬ C.Cov y).card : ℝ)))
  have l7' := le_abs_self (((Y.filter fun y => ¬ C.Cov y).card : ℝ) *
    logb 2 (N / ((Y.filter fun y => ¬ C.Cov y).card : ℝ)))
  constructor <;> linarith [hni.1, hni.2, hZ1.1, hZ1.2, hZ2.1, hZ2.2, hZ3.1, hZ3.2, hZ4.1, hZ4.2,
    hZ5.1, hZ5.2, hZ6.1, hZ6.2, hZ7.1, hZ7.2]

end ErasedChart

end X1362
