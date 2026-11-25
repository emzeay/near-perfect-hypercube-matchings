import X1362.M2Net1
import X1362.Entropy6

/-!
# The net identity

`X1362-proof.md` l. 2080–2117. Apply `weighted_identity` to the outward
entropy weights (whose inward weights are the inward entropy weights) and to
the inward ones (whose inward weights are the outward ones), and subtract:
`J_B = -J_{A_bad} - J_{X_H} + J_G + J_{Y_H} + O(E_*)`. The transfer errors
on the reflected class are bounded by `pair_transfer`, grouping the old pairs
by direction (column pairs keep the tag and transfer exactly); this needs the
endpoint laws of the pairs of each direction in the common mixture.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

/-- Entropy weights of a common law on labels, outward (`inw = false`) or inward. -/
noncomputable def ewt (ν : Cube d → ℝ) (inw : Bool) (v : Lab d) (i : Fin d) : ℝ :=
  wt (pred ν i v.2) (xor inw (v.2 i))

lemma wIn_ewt (ν : Cube d → ℝ) (inw : Bool) : wIn (ewt ν inw) = ewt ν (!inw) := by
  funext v i
  simp only [wIn, ewt, flipL_some]
  rw [← pred_congr (pre_flip i v.2)]
  cases inw <;> simp [flip_apply_self]

lemma ewt_nonneg {ν : Cube d → ℝ} (hν : IsLaw ν) (inw : Bool) (v : Lab d) (i : Fin d) : 0 ≤ ewt ν inw v i :=
  wt_nonneg (pred_nonneg hν.nonneg i v.2) (pred_le_one hν.nonneg i v.2) _

lemma ewt_le_one {ν : Cube d → ℝ} (hν : IsLaw ν) (inw : Bool) (v : Lab d) (i : Fin d) : ewt ν inw v i ≤ 1 :=
  wt_le_one (pred_nonneg hν.nonneg i v.2) (pred_le_one hν.nonneg i v.2) _

open Classical in
/-- The transfer error on the reflected class is charged to its targets. -/
lemma S2_transfer (w : Lab d → Fin d → ℝ) :
    ∑ p ∈ S2 C A B, |w (C.mate (tgt p)) p.2 - w (tgt p) p.2| ≤
      ∑ y ∈ (S2 C A B).image tgt, ∑ i : Fin d, |w (C.mate y) i - w y i| := by
  have e : ∑ p ∈ S2 C A B, |w (C.mate (tgt p)) p.2 - w (tgt p) p.2| =
      ∑ q ∈ (S2 C A B).image img1, |w (C.mate q.1) q.2 - w q.1 q.2| := by
    rw [sum_image (fun a _ b _ h => img1_inj h)]; rfl
  rw [e]
  rw [show ∑ y ∈ (S2 C A B).image tgt, ∑ i : Fin d, |w (C.mate y) i - w y i| =
      ∑ q ∈ (S2 C A B).image tgt ×ˢ (univ : Finset (Fin d)), |w (C.mate q.1) q.2 - w q.1 q.2| from
    (sum_product (s := (S2 C A B).image tgt) (t := (univ : Finset (Fin d)))
      (f := fun q => |w (C.mate q.1) q.2 - w q.1 q.2|)).symm]
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
  · intro _ _ _; exact abs_nonneg _

open Classical in
/-- **Old pairs transfer the entropy weights.** -/
theorem pairs_transfer (ν : Cube d → ℝ) (hν : IsLaw ν) {m : ℝ} (hm : 1 ≤ m) (inw : Bool)
    (Yp : Finset (Lab d)) (hcov : ∀ y ∈ Yp, C.Cov y)
    (hmix : ∀ s : Fin d, (Yp.filter fun y => C.mdir y = some s).Nonempty →
      (∀ t, setLaw Prod.snd (Yp.filter fun y => C.mdir y = some s) t ≤ m * ν t) ∧
      (∀ t, setLaw Prod.snd ((Yp.filter fun y => C.mdir y = some s).image C.mate) t ≤ m * ν t)) :
    ∑ y ∈ Yp, ∑ i : Fin d, |ewt ν inw (C.mate y) i - ewt ν inw y i| ≤
      Yp.card * (1 + 32 * √2 * (√d * √(√d * √(log m)))) := by
  set R := (1 + 32 * √2 * (√d * √(√d * √(log m))))
  have hR : 0 ≤ R := by positivity
  rw [← sum_fiberwise Yp C.mdir, Fintype.sum_option]
  -- column pairs keep the tag
  have h0 : ∑ y ∈ Yp.filter (fun y => C.mdir y = none), ∑ i : Fin d,
      |ewt ν inw (C.mate y) i - ewt ν inw y i| = 0 := by
    apply sum_eq_zero; intro y hy
    obtain ⟨hyY, hdir⟩ := mem_filter.mp hy
    have : C.mate y = flipL none y := by rw [C.mate_eq_flip (hcov y hyY), hdir]
    apply sum_eq_zero; intro i _
    rw [this]; simp [ewt]
  rw [h0, zero_add]
  -- transverse pairs, one direction at a time
  have hs : ∀ s : Fin d, ∑ y ∈ Yp.filter (fun y => C.mdir y = some s), ∑ i : Fin d,
      |ewt ν inw (C.mate y) i - ewt ν inw y i| ≤ (Yp.filter fun y => C.mdir y = some s).card * R := by
    intro s
    set Z := Yp.filter fun y => C.mdir y = some s
    rcases Z.eq_empty_or_nonempty with hZ | hZ
    · rw [hZ]; simp
    obtain ⟨h1, h2⟩ := hmix s hZ
    have hinj : Set.InjOn C.mate Z := by
      intro a ha b hb h
      rw [← C.mate_mate (hcov a (mem_filter.mp ha).1), h, C.mate_mate (hcov b (mem_filter.mp hb).1)]
    have htag : ∀ y ∈ Z, (C.mate y).2 = flip s y.2 := by
      intro y hy
      rw [C.mate_eq_flip (hcov y (mem_filter.mp hy).1), (mem_filter.mp hy).2]; rfl
    have := pair_transfer Prod.snd hZ C.mate hinj s htag hν hm h1 h2 inw
    calc _ = ∑ y ∈ Z, ∑ i : Fin d, |wt (pred ν i y.2) (xor inw (y.2 i)) -
          wt (pred ν i (C.mate y).2) (xor inw ((C.mate y).2 i))| := by
          apply sum_congr rfl; intro y _; apply sum_congr rfl; intro i _
          simp only [ewt]; rw [abs_sub_comm]
      _ ≤ _ := this
  calc ∑ s : Fin d, ∑ y ∈ Yp.filter (fun y => C.mdir y = some s), ∑ i : Fin d,
        |ewt ν inw (C.mate y) i - ewt ν inw y i|
      ≤ ∑ s : Fin d, ((Yp.filter fun y => C.mdir y = some s).card : ℝ) * R := sum_le_sum fun s _ => hs s
    _ ≤ Yp.card * R := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ hR
        have := card_eq_sum_card_fiberwise (s := Yp) (t := univ) (f := C.mdir) (fun _ _ => mem_univ _)
        rw [Fintype.sum_option] at this
        have : ∑ s : Fin d, (Yp.filter fun y => C.mdir y = some s).card ≤ Yp.card := by omega
        exact_mod_cast this

/-- The net weight of a set on its active incidences. -/
noncomputable def netAct (C : ErasedChart d) (ν : Cube d → ℝ) (S : Finset (Lab d)) : ℝ :=
  C.sumAct (ewt ν false) S - C.sumAct (ewt ν true) S

open Classical in
/-- **The net identity.** -/
theorem net_identity (hN : C.NormCut ev X Y A B) (ν : Cube d → ℝ) (hν : IsLaw ν) {m : ℝ} (hm : 1 ≤ m)
    (hmix : ∀ s : Fin d, (((S2 C A B).image tgt).filter fun y => C.mdir y = some s).Nonempty →
      (∀ t, setLaw Prod.snd (((S2 C A B).image tgt).filter fun y => C.mdir y = some s) t ≤ m * ν t) ∧
      (∀ t, setLaw Prod.snd ((((S2 C A B).image tgt).filter fun y => C.mdir y = some s).image C.mate) t ≤
        m * ν t)) :
    |C.netAct ν B + C.netAct ν (A.filter fun a => C.Cov a ∧ ¬ C.Good B a) +
        C.netAct ν (X.filter fun x => ¬ C.Cov x) - C.netAct ν (A.filter fun a => C.Good B a) -
        C.netAct ν (Y.filter fun y => ¬ C.Cov y)| ≤
      2 * ((S2 C A B).image tgt).card * (1 + 32 * √2 * (√d * √(√d * √(log m)))) +
      2 * ((((B ×ˢ (univ : Finset (Fin d))).filter (fun p => C.Act (tgt p))).card -
        ((S1 C Y A B).card + (S2 C A B).card + (S3 C X Y).card) : ℝ) +
      (((Y.filter fun y => ¬ C.Cov y) ×ˢ (univ : Finset (Fin d))).filter
        (fun p => C.Act (tgt p) ∧ tgt p ∉ A)).card +
      eF C X Y + Lorph C A B + Limg C A B) := by
  have hcov : ∀ y ∈ (S2 C A B).image tgt, C.Cov y := by
    intro y hy; obtain ⟨p, hp, rfl⟩ := mem_image.mp hy; exact (mem_filter.mp hp).2.2.2.1
  have h1 := weighted_identity hN (ewt ν false) (ewt_nonneg hν false) (ewt_le_one hν false)
  have h2 := weighted_identity hN (ewt ν true) (ewt_nonneg hν true) (ewt_le_one hν true)
  rw [wIn_ewt] at h1 h2
  simp only [Bool.not_false, Bool.not_true] at h1 h2
  have t1 := (S2_transfer (C := C) (A := A) (B := B) (ewt ν false)).trans
    (pairs_transfer ν hν hm false _ hcov hmix)
  have t2 := (S2_transfer (C := C) (A := A) (B := B) (ewt ν true)).trans
    (pairs_transfer ν hν hm true _ hcov hmix)
  unfold netAct
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end ErasedChart

end X1362
