import X1362.T14SetNet

/-!
# The common mixture and the population net bound

`X1362-proof.md` l. 2011–2016, 2262–2269. The common law is the uniform
mixture of `5 + 2d` laws: the tag laws of `B, A_bad, X_H, G, Y_H` and, for
each direction `s`, of the reflected-class targets with old edge in
direction `s` and of their mates (a uniform law stands in for an empty set).
With it, `net_identity` and `setnet_Z` give
`|Δ(|B| + |A_bad| + |X_H| - |G| - |Y_H|)| ≤ E + Σ_Z err_Z` with
`Δ = d - log₂ N` (**`pop_net_bound`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

/-- The uniform law on tags. -/
noncomputable def unifLaw (t : Cube d) : ℝ := 1 / 2 ^ d

lemma unifLaw_isLaw : IsLaw (unifLaw (d := d)) := by
  refine ⟨fun t => by unfold unifLaw; positivity, ?_⟩
  unfold unifLaw
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp

open Classical in
/-- The law of a set, or the uniform law if it is empty. -/
noncomputable def compLaw (Z : Finset (Lab d)) : Cube d → ℝ :=
  if Z.Nonempty then setLaw Prod.snd Z else unifLaw

lemma compLaw_isLaw (Z : Finset (Lab d)) : IsLaw (compLaw Z) := by
  unfold compLaw; split_ifs with h
  · exact setLaw_isLaw Prod.snd h
  · exact unifLaw_isLaw

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

open Classical in
/-- The pair targets of direction `s`. -/
noncomputable def Yps (C : ErasedChart d) (A B : Finset (Lab d)) (s : Fin d) : Finset (Lab d) :=
  ((S2 C A B).image tgt).filter fun y => C.mdir y = some s

open Classical in
/-- The components of the common mixture. -/
noncomputable def comps (C : ErasedChart d) (X Y A B : Finset (Lab d)) (k : ℕ) : Cube d → ℝ :=
  match k with
  | 0 => compLaw B
  | 1 => compLaw (A.filter fun a => C.Cov a ∧ ¬ C.Good B a)
  | 2 => compLaw (X.filter fun x => ¬ C.Cov x)
  | 3 => compLaw (A.filter fun a => C.Good B a)
  | 4 => compLaw (Y.filter fun y => ¬ C.Cov y)
  | n + 5 => if h : n / 2 < d then
      (if n % 2 = 0 then compLaw (Yps C A B ⟨n / 2, h⟩) else compLaw ((Yps C A B ⟨n / 2, h⟩).image C.mate))
      else unifLaw

/-- The common mixture. -/
noncomputable def cmix (C : ErasedChart d) (X Y A B : Finset (Lab d)) : Cube d → ℝ :=
  mixLaw (m := 5 + 2 * d) fun k => comps C X Y A B k.val

lemma comps_isLaw (k : ℕ) : IsLaw (comps C X Y A B k) := by
  match k with
  | 0 => exact compLaw_isLaw _
  | 1 => exact compLaw_isLaw _
  | 2 => exact compLaw_isLaw _
  | 3 => exact compLaw_isLaw _
  | 4 => exact compLaw_isLaw _
  | n + 5 =>
    simp only [comps]
    split_ifs
    · exact compLaw_isLaw _
    · exact compLaw_isLaw _
    · exact unifLaw_isLaw

lemma cmix_isLaw : IsLaw (cmix C X Y A B) := mixLaw_isLaw (by omega) fun k => comps_isLaw k.val

lemma comps_le (k : ℕ) (hk : k < 5 + 2 * d) (t : Cube d) :
    comps C X Y A B k t ≤ ((5 + 2 * d : ℕ) : ℝ) * cmix C X Y A B t :=
  le_mixLaw (m := 5 + 2 * d) (fun k => comps_isLaw k.val) ⟨k, hk⟩ t

lemma setLaw_le_of_comp {Z : Finset (Lab d)} (hZ : Z.Nonempty) {k : ℕ} (hk : k < 5 + 2 * d)
    (hc : comps C X Y A B k = compLaw Z) (t : Cube d) :
    setLaw Prod.snd Z t ≤ ((5 + 2 * d : ℕ) : ℝ) * cmix C X Y A B t := by
  have := comps_le (C := C) (X := X) (Y := Y) (A := A) (B := B) k hk t
  rw [hc] at this
  unfold compLaw at this; rw [if_pos hZ] at this; exact this

lemma split_log {z N : ℝ} (hN : 0 < N) (hz : 0 ≤ z) (dd : ℝ) :
    z * (dd - logb 2 z) = (dd - logb 2 N) * z + z * logb 2 (N / z) := by
  rcases hz.eq_or_lt with rfl | hz'
  · simp
  · rw [logb_div hN.ne' hz'.ne']; ring

/-- The predictor-error scale `d^{3/4} (log(5 + 2d))^{1/4}`. -/
noncomputable def R0 (d : ℕ) : ℝ := √d * √(√d * √(log ((5 + 2 * d : ℕ) : ℝ)))

/-- The error allowance of a population of size `z`. -/
noncomputable def errZ (d : ℕ) (θ N z : ℝ) : ℝ := z * (1 + 32 * √2 * R0 d + θ * d) + |z * logb 2 (N / z)|

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The population net bound.** -/
theorem pop_net_bound (hN : C.NormCut ev X Y A B) {θ : ℝ} (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ θ * d)
    {N : ℝ} (hN0 : 0 < N) :
    |(d - logb 2 N) * ((B.card : ℝ) + (A.filter fun a => C.Cov a ∧ ¬ C.Good B a).card +
        (X.filter fun x => ¬ C.Cov x).card - (A.filter fun a => C.Good B a).card -
        (Y.filter fun y => ¬ C.Cov y).card)| ≤
      2 * ((S2 C A B).image tgt).card * (1 + 32 * √2 * R0 d) +
      2 * ((((B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))).card -
        ((S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card) : ℝ) +
      (((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
        (fun p => C.Act (tgt p) ∧ tgt p ∉ A)).card +
      eF C X Y + Lorph C A B + Limg C A B) +
      errZ d θ N B.card + errZ d θ N (A.filter fun a => C.Cov a ∧ ¬ C.Good B a).card +
      errZ d θ N (X.filter fun x => ¬ C.Cov x).card + errZ d θ N (A.filter fun a => C.Good B a).card +
      errZ d θ N (Y.filter fun y => ¬ C.Cov y).card := by
  set ν := cmix C X Y A B
  have hν : IsLaw ν := cmix_isLaw
  set m : ℝ := ((5 + 2 * d : ℕ) : ℝ)
  have hm : 1 ≤ m := by simp only [m]; norm_cast; omega
  have hmix : ∀ s : Fin d, (((S2 C A B).image tgt).filter fun y => C.mdir y = some s).Nonempty →
      (∀ t, setLaw Prod.snd (((S2 C A B).image tgt).filter fun y => C.mdir y = some s) t ≤ m * ν t) ∧
      (∀ t, setLaw Prod.snd ((((S2 C A B).image tgt).filter fun y => C.mdir y = some s).image C.mate) t ≤
        m * ν t) := by
    intro s hs
    have hs2 : (s : ℕ) < d := s.2
    constructor
    · intro t
      refine setLaw_le_of_comp hs (k := 2 * s + 5) (by omega) ?_ t
      simp only [comps, show (2 * (s : ℕ)) / 2 = s by omega, show (2 * (s : ℕ)) % 2 = 0 by omega, dif_pos hs2,
        if_true]
      rfl
    · intro t
      refine setLaw_le_of_comp (hs.image _) (k := (2 * s + 1) + 5) (by omega) ?_ t
      simp only [comps, show (2 * (s : ℕ) + 1) / 2 = s by omega, show (2 * (s : ℕ) + 1) % 2 = 1 by omega,
        dif_pos hs2, one_ne_zero, if_false]
      rfl
  have hni := net_identity hN ν hν hm hmix
  have hρZ : ∀ Z : Finset (Lab d), (∀ v ∈ Z, C.Act v) → ∀ v ∈ Z, (C.rho v : ℝ) ≤ θ * d :=
    fun Z hZ v hv => hρ v (hZ v hv)
  have hactB : ∀ v ∈ B, C.Act v := fun v hv => (hN.hB v hv).1
  have hactA : ∀ v ∈ A, C.Act v := fun v hv => (hN.hA v hv).1
  have hZ1 := C.setnet_Z hν hm B (hρZ _ hactB) (fun h t => setLaw_le_of_comp h (k := 0) (by omega) rfl t)
  have hZ2 := C.setnet_Z hν hm (A.filter fun a => C.Cov a ∧ ¬ C.Good B a)
    (hρZ _ fun v hv => hactA v (mem_filter.mp hv).1) (fun h t => setLaw_le_of_comp h (k := 1) (by omega) rfl t)
  have hZ3 := C.setnet_Z hν hm (X.filter fun x => ¬ C.Cov x)
    (hρZ _ fun v hv => (hN.hX v (mem_filter.mp hv).1).1) (fun h t => setLaw_le_of_comp h (k := 2) (by omega) rfl t)
  have hZ4 := C.setnet_Z hν hm (A.filter fun a => C.Good B a)
    (hρZ _ fun v hv => hactA v (mem_filter.mp hv).1) (fun h t => setLaw_le_of_comp h (k := 3) (by omega) rfl t)
  have hZ5 := C.setnet_Z hν hm (Y.filter fun y => ¬ C.Cov y)
    (hρZ _ fun v hv => (hN.hY v (mem_filter.mp hv).1).1) (fun h t => setLaw_le_of_comp h (k := 4) (by omega) rfl t)
  rw [split_log hN0 (Nat.cast_nonneg _)] at hZ1 hZ2 hZ3 hZ4 hZ5
  unfold errZ
  rw [show (32 : ℝ) * √2 * R0 d = 32 * √2 * (√d * √(√d * √(log m))) from rfl]
  rw [abs_le] at hni hZ1 hZ2 hZ3 hZ4 hZ5 ⊢
  have a1 := abs_nonneg ((B.card : ℝ) * logb 2 (N / B.card))
  have a1' := neg_abs_le ((B.card : ℝ) * logb 2 (N / B.card))
  have a1'' := le_abs_self ((B.card : ℝ) * logb 2 (N / B.card))
  have a2' := neg_abs_le (((A.filter fun a => C.Cov a ∧ ¬ C.Good B a).card : ℝ) *
    logb 2 (N / (A.filter fun a => C.Cov a ∧ ¬ C.Good B a).card))
  have a2'' := le_abs_self (((A.filter fun a => C.Cov a ∧ ¬ C.Good B a).card : ℝ) *
    logb 2 (N / (A.filter fun a => C.Cov a ∧ ¬ C.Good B a).card))
  have a3' := neg_abs_le (((X.filter fun x => ¬ C.Cov x).card : ℝ) * logb 2 (N / (X.filter fun x => ¬ C.Cov x).card))
  have a3'' := le_abs_self (((X.filter fun x => ¬ C.Cov x).card : ℝ) * logb 2 (N / (X.filter fun x => ¬ C.Cov x).card))
  have a4' := neg_abs_le (((A.filter fun a => C.Good B a).card : ℝ) * logb 2 (N / (A.filter fun a => C.Good B a).card))
  have a4'' := le_abs_self (((A.filter fun a => C.Good B a).card : ℝ) * logb 2 (N / (A.filter fun a => C.Good B a).card))
  have a5' := neg_abs_le (((Y.filter fun y => ¬ C.Cov y).card : ℝ) * logb 2 (N / (Y.filter fun y => ¬ C.Cov y).card))
  have a5'' := le_abs_self (((Y.filter fun y => ¬ C.Cov y).card : ℝ) * logb 2 (N / (Y.filter fun y => ¬ C.Cov y).card))
  constructor <;> linarith [hni.1, hni.2, hZ1.1, hZ1.2, hZ2.1, hZ2.2, hZ3.1, hZ3.2, hZ4.1, hZ4.2, hZ5.1, hZ5.2]

end ErasedChart

end X1362
