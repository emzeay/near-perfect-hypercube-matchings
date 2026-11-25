import X1362.T14Mixed4

/-!
# The mixed case, part 5: only transverse pairs cost

`X1362-proof.md` l. 2064–2079. Column pairs keep the tag, so the transfer
error of the reflected class is carried by its transverse targets alone
(`pairs_transfer_tr`, `net_identity_tr`). In the mixed orientation there are
at most `|U| + 2|Q|` of them (**`transverse_targets_le`**): an upper target
lies in `Q`; a lower target's mate is in `U`, or is good and then its column
neighbour lies in `Q`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

open Classical in
theorem pairs_transfer_tr (ν : Cube d → ℝ) (hν : IsLaw ν) {m : ℝ} (hm : 1 ≤ m) (inw : Bool)
    (Yp : Finset (Lab d)) (hcov : ∀ y ∈ Yp, C.Cov y)
    (hmix : ∀ s : Fin d, (Yp.filter fun y => C.mdir y = some s).Nonempty →
      (∀ t, setLaw Prod.snd (Yp.filter fun y => C.mdir y = some s) t ≤ m * ν t) ∧
      (∀ t, setLaw Prod.snd ((Yp.filter fun y => C.mdir y = some s).image C.mate) t ≤ m * ν t)) :
    ∑ y ∈ Yp, ∑ i : Fin d, |ewt ν inw (C.mate y) i - ewt ν inw y i| ≤
      (Yp.filter fun y => C.mdir y ≠ none).card * (1 + 32 * √2 * (√d * √(√d * √(log m)))) := by
  set Yt := Yp.filter fun y => C.mdir y ≠ none
  have hsplit := sum_filter_add_sum_filter_not Yp (fun y => C.mdir y ≠ none)
    (fun y => ∑ i : Fin d, |ewt ν inw (C.mate y) i - ewt ν inw y i|)
  have h0 : ∑ y ∈ Yp.filter (fun y => ¬ C.mdir y ≠ none), ∑ i : Fin d,
      |ewt ν inw (C.mate y) i - ewt ν inw y i| = 0 := by
    apply sum_eq_zero; intro y hy
    obtain ⟨hyY, hdir⟩ := mem_filter.mp hy
    have : C.mate y = flipL none y := by rw [C.mate_eq_flip (hcov y hyY), not_not.mp hdir]
    apply sum_eq_zero; intro i _
    rw [this]; simp [ewt]
  have hYt : ∀ s : Fin d, (Yt.filter fun y => C.mdir y = some s) = Yp.filter fun y => C.mdir y = some s := by
    intro s; ext y; simp only [Yt, mem_filter]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, by rw [h']; simp⟩, h'⟩
  have := pairs_transfer ν hν hm inw Yt (fun y hy => hcov y (mem_filter.mp hy).1) (by
    intro s hs; rw [hYt] at hs ⊢; exact hmix s hs)
  rw [← hsplit, h0, add_zero]; exact this

open Classical in
/-- **The net identity with transverse pairs only.** -/
theorem net_identity_tr (hN : C.NormCut ev X Y A B) (ν : Cube d → ℝ) (hν : IsLaw ν) {m : ℝ} (hm : 1 ≤ m)
    (hmix : ∀ s : Fin d, (((S2 C A B).image tgt).filter fun y => C.mdir y = some s).Nonempty →
      (∀ t, setLaw Prod.snd (((S2 C A B).image tgt).filter fun y => C.mdir y = some s) t ≤ m * ν t) ∧
      (∀ t, setLaw Prod.snd ((((S2 C A B).image tgt).filter fun y => C.mdir y = some s).image C.mate) t ≤
        m * ν t)) :
    |C.netAct ν B + C.netAct ν (A.filter fun a => C.Cov a ∧ ¬ C.Good B a) +
        C.netAct ν (X.filter fun x => ¬ C.Cov x) - C.netAct ν (A.filter fun a => C.Good B a) -
        C.netAct ν (Y.filter fun y => ¬ C.Cov y)| ≤
      2 * (((S2 C A B).image tgt).filter fun y => C.mdir y ≠ none).card *
        (1 + 32 * √2 * (√d * √(√d * √(log m)))) +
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
    (pairs_transfer_tr ν hν hm false _ hcov hmix)
  have t2 := (S2_transfer (C := C) (A := A) (B := B) (ewt ν true)).trans
    (pairs_transfer_tr ν hν hm true _ hcov hmix)
  unfold netAct
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

open Classical in
/-- **At most `|U| + 2|Q|` transverse reflected targets.** -/
theorem transverse_targets_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((((S2 C A B).image tgt).filter fun y => C.mdir y ≠ none).card : ℝ) ≤
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card +
        2 * (B.filter fun v => v.1 = true).card := by
  set Yt := ((S2 C A B).image tgt).filter fun y => C.mdir y ≠ none
  set U := (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A
  set Q := B.filter fun v => v.1 = true
  have hprop : ∀ y ∈ Yt, y ∈ B ∧ C.Cov y ∧ C.Act (C.mate y) ∧ C.mdir y ≠ none := by
    intro y hy
    obtain ⟨hy1, hdir⟩ := mem_filter.mp hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy1
    obtain ⟨hp1, hg, ha, hc, hm, -⟩ := mem_filter.mp hp
    exact ⟨hN.close _ (mem_product.mp hp1).1 hg _ (tgt_adj p) ha, hc, hm, hdir⟩
  set D1 := Yt.filter fun y => y.1 = true
  set D2 := Yt.filter fun y => y.1 = false ∧ C.mate y ∉ A
  set D3 := Yt.filter fun y => y.1 = false ∧ C.mate y ∈ A
  have hcov : (Yt.card : ℝ) ≤ D1.card + D2.card + D3.card := by
    have : Yt ⊆ D1 ∪ D2 ∪ D3 := by
      intro y hy
      simp only [D1, D2, D3, mem_union, mem_filter, hy, true_and]
      cases y.1 <;> simp; tauto
    have h0 := card_le_card this
    have h1 := card_union_le (D1 ∪ D2) D3
    have h2 := card_union_le D1 D2
    have h : Yt.card ≤ D1.card + D2.card + D3.card := by omega
    exact_mod_cast h
  have hmslab : ∀ y ∈ Yt, (C.mate y).1 = y.1 := by
    intro y hy
    obtain ⟨-, hc, -, hdir⟩ := hprop y hy
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hdir
    rw [C.mate_eq_flip hc, hi]; rfl
  have hmpar : ∀ y ∈ Yt, lpar (C.mate y) = 0 := by
    intro y hy
    obtain ⟨hB, hc, -, -⟩ := hprop y hy
    rw [lpar_adj (C.hMle (C.mate_adj hc)), (lpar_cases y).resolve_left (hN.hB y hB).2]; rfl
  have h1 : (D1.card : ℝ) ≤ Q.card := by
    exact_mod_cast card_le_card fun y hy => by
      obtain ⟨hyt, hs⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(hprop y hyt).1, hs⟩
  have h2 : (D2.card : ℝ) ≤ U.card := by
    have : D2.card ≤ U.card := by
      refine card_le_card_of_injOn C.mate ?_ ?_
      · intro y hy
        obtain ⟨hyt, hs, hA⟩ := mem_filter.mp hy
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hprop y hyt).2.2.1, hmpar y hyt,
          by rw [hmslab y hyt, hs]⟩, hA⟩
      · intro a ha b hb h
        rw [← C.mate_mate (hprop a (mem_filter.mp ha).1).2.1, h, C.mate_mate (hprop b (mem_filter.mp hb).1).2.1]
    exact_mod_cast this
  have h3 : (D3.card : ℝ) ≤ Q.card := by
    have : D3.card ≤ Q.card := by
      refine card_le_card_of_injOn (fun y => cap (C.mate y)) ?_ ?_
      · intro y hy
        obtain ⟨hyt, hs, hA⟩ := mem_filter.mp hy
        obtain ⟨hB, hc, hm, -⟩ := hprop y hyt
        have hg : C.Good B (C.mate y) := Or.inr ⟨by rw [C.mate_mate hc]; exact (hN.hB y hB).1,
          by rw [C.mate_mate hc]; exact hB⟩
        refine mem_filter.mpr ⟨hN.close _ hA hg _ (cap_adj _) (cap_act hm), ?_⟩
        simp only [cap, flipL_none]; rw [hmslab y hyt, hs]; rfl
      · intro a ha b hb h
        have := cap_inj h
        rw [← C.mate_mate (hprop a (mem_filter.mp ha).1).2.1, this,
          C.mate_mate (hprop b (mem_filter.mp hb).1).2.1]
    exact_mod_cast this
  linarith

end ErasedChart

end X1362
