import X1362.T14Loc3

/-!
# Localization, part 4: each slab is nearly empty or nearly full

`X1362-proof.md` l. 2200–2222. At a normalized cut with positive reduced
deficit and `β ≤ 1/9`, the boundary in `Q_d` of the diffuse tags of each
slab is at most `d(2h'₊ + 28r)` (**`slab_outDeg_le`**), so by `small_side`
the smaller side has at most `2d(2h'₊ + 28r)/D` tags (**`slab_small`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
lemma eFs_add (X Y : Finset (Lab d)) : (C.eFs X Y false : ℝ) + C.eFs X Y true = eF C X Y := by
  unfold eFs eF
  rw [← Nat.cast_add]; congr 1
  rw [← card_filter_add_card_filter_not (s := (X ×ˢ (univ : Finset (Fin d))).filter
    fun p => C.Act (tgt p) ∧ tgt p ∉ Y) (fun p => p.1.1 = false)]
  congr 1
  · congr 1; ext p
    simp only [mem_filter, mem_product, slab, mem_univ, and_true]
    tauto
  · congr 1; ext p
    simp only [mem_filter, mem_product, slab, mem_univ, and_true, Bool.not_eq_false]
    tauto

open Classical in
lemma card_slab_add (S : Finset (Lab d)) : ((slab S false).card : ℝ) + (slab S true).card = S.card := by
  rw [← Nat.cast_add]; congr 1
  rw [← card_filter_add_card_filter_not (s := S) (fun v => v.1 = false)]
  congr 2; ext v; simp [slab]

open Classical in
lemma inS_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) (s : Bool) :
    (C.inS (slab X s) : ℝ) ≤ d * C.Om.card := by
  have : (C.inS (slab X s) : ℝ) = ∑ v ∈ slab X s, (C.rho v : ℝ) := by
    unfold inS
    rw [card_eq_sum_ones, sum_filter, sum_product]; push_cast
    apply sum_congr rfl; intro v _; unfold rho; rw [card_eq_sum_ones, sum_filter]; push_cast
    apply sum_congr rfl; intro i _; simp [tgt, Act]
  rw [this]
  exact rho_sum_le hN (slab X s) (fun _ _ => Or.inr trivial) (fun u hu v hv h =>
    side_inj hN.hev (iff_of_true (hN.hX u (mem_filter.mp hu).1).2 (hN.hX v (mem_filter.mp hv).1).2) h)

open Classical in
/-- **The slab boundary bound.** -/
theorem slab_outDeg_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 9)
    (hd : 0 < d)
    (hpos : 0 < β * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) -
      (1 - β) * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
      β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)) - 4 * eF C X Y / d) (s : Bool) :
    (outDeg ((slab X s ∪ slab Y s).image Prod.snd) : ℝ) ≤
      d * (2 * max (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) 0 +
        28 * C.Om.card) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set hp : ℝ := ((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card
  set S : ℝ := (B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card
  set q : ℝ := eF C X Y / d
  set r : ℝ := (C.Om.card : ℝ)
  set ℓ : ℝ := ((Lsrc C X A + Lorph C A B + Limg C A B : ℕ) : ℝ) / d
  set bO := β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hr0 : 0 ≤ r := by positivity
  -- the global reduced-deficit estimate
  have hℓ : ℓ ≤ 4 * r := by
    have := lstar_le_global hN
    have h' : ((Lsrc C X A + Lorph C A B + Limg C A B : ℕ) : ℝ) ≤ ((4 * d * C.Om.card : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    rw [show (C.Om.card : ℝ) = r from rfl] at h'
    simp only [ℓ]; rw [div_le_iff₀ hdr]
    have e : 4 * r * (d : ℝ) = 4 * d * r := by ring
    rw [e]; push_cast; exact h'
  have hbO : |bO| ≤ β * r := bOmega_global hN hβ0.le hd
  have hrc := reflect_count hN
  have hS : -q - ℓ ≤ S := by
    have h' : ((d * A.card + d * (X.filter fun x => ¬ C.Cov x).card + (Wst C X A).card +
        d * ((Y.filter fun y => ¬ C.Cov y) \ B).card : ℕ) : ℝ) ≤
        ((d * B.card + d * (Y.filter fun y => ¬ C.Cov y).card + Lsrc C X A + eF C X Y +
          Lorph C A B + Limg C A B : ℕ) : ℝ) := by exact_mod_cast hrc
    push_cast at h'
    have e1 : (d : ℝ) * q = eF C X Y := by simp only [q]; field_simp
    have e2 : (d : ℝ) * ℓ = (Lsrc C X A : ℝ) + Lorph C A B + Limg C A B := by
      simp only [ℓ]; push_cast; field_simp
    have h0 : (0 : ℝ) ≤ (Wst C X A).card + d * ((Y.filter fun y => ¬ C.Cov y) \ B).card := by positivity
    have : d * (-q - ℓ) ≤ d * S := by
      have e3 : (d : ℝ) * S = d * B.card - d * A.card - d * (X.filter fun x => ¬ C.Cov x).card +
        d * (Y.filter fun y => ¬ C.Cov y).card := by simp only [S]; ring
      rw [e3, mul_sub, mul_neg, e1, e2]; linarith
    exact le_of_mul_le_mul_left this hdr
  have hpos' : 0 < β * hp - (1 - β) * S + bO - 4 * q := by
    have e : 4 * (eF C X Y : ℝ) / d = 4 * q := by simp only [q]; ring
    rw [← e]; exact hpos
  have hpd := pos_deficit hβ0 (by linarith) hq0 hℓ0 hS hpos'
  have hpd' : q + |S| ≤ 3 * β * max hp 0 + 3 * β * r + 8 * r := by
    have := le_abs_self bO
    linarith
  -- the slab difference
  have hdiff : ∀ t : Bool, ((slab X t).card : ℝ) - (slab Y t).card ≤ (C.eFs X Y t : ℝ) / d + r := by
    intro t
    have h1 := C.slab_diff_le X Y t
    have h1' : ((d * (slab X t).card : ℕ) : ℝ) ≤ ((d * (slab Y t).card + C.eFs X Y t +
        ((slab X t ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1'
    have h2 := inS_le hN t
    unfold inS at h2
    have : d * (((slab X t).card : ℝ) - (slab Y t).card) ≤ d * ((C.eFs X Y t : ℝ) / d + r) := by
      rw [mul_add, mul_div_cancel₀ _ hdr.ne']; linarith
    exact le_of_mul_le_mul_left this hdr
  have hlinks := links_nonneg hN
  have hfa : ((slab X false).card : ℝ) + (slab X true).card = X.card := card_slab_add X
  have hfb : ((slab Y false).card : ℝ) + (slab Y true).card = Y.card := card_slab_add Y
  have heF := C.eFs_add X Y
  have heF0 : ∀ t, (0 : ℝ) ≤ C.eFs X Y t := fun t => Nat.cast_nonneg _
  have hYX : ((slab Y s).card : ℝ) - (slab X s).card ≤ |S| + max hp 0 + q + r := by
    have h1 := hdiff (!s)
    have h2 : (C.eFs X Y (!s) : ℝ) / d ≤ q := by
      simp only [q]; apply div_le_div_of_nonneg_right _ hdr.le
      cases s
      · simp only [Bool.not_false]; linarith [heF0 false, heF0 true]
      · simp only [Bool.not_true]; linarith [heF0 false, heF0 true]
    have h3 := le_abs_self S
    have h4 := le_max_left hp 0
    cases s
    · simp only [Bool.not_false] at h1 h2; linarith
    · simp only [Bool.not_true] at h1 h2; linarith
  -- the boundary
  have hb := C.slab_bdry X Y s (fun x hx => ⟨(hN.hX x hx).1, (hN.hX x hx).2⟩)
    (fun y hy => ⟨(hN.hY y hy).1, (lpar_cases y).resolve_left (hN.hY y hy).2⟩)
  have hb' : ((outDeg ((slab X s ∪ slab Y s).image Prod.snd) + d * (slab X s).card : ℕ) : ℝ) =
      ((2 * C.eFs X Y s + 2 * C.inS (slab X s) + d * (slab Y s).card : ℕ) : ℝ) := by rw [hb]
  push_cast at hb'
  have hin := inS_le hN s
  have heFs : (C.eFs X Y s : ℝ) ≤ d * q := by
    have e : (d : ℝ) * q = eF C X Y := by simp only [q]; field_simp
    rw [e]; cases s <;> linarith [heF0 false, heF0 true]
  have hmax0 := le_max_right hp 0
  have : (outDeg ((slab X s ∪ slab Y s).image Prod.snd) : ℝ) ≤ d * (3 * q + |S| + max hp 0 + 3 * r) := by
    have h1 := mul_le_mul_of_nonneg_left hYX hdr.le
    rw [show (C.Om.card : ℝ) = r from rfl] at hin
    have e1 : (d : ℝ) * (3 * q + |S| + max hp 0 + 3 * r) = 3 * (d * q) + d * |S| + d * max hp 0 + 3 * (d * r) := by ring
    have e2 : (d : ℝ) * (((slab Y s).card : ℝ) - (slab X s).card) = d * (slab Y s).card - d * (slab X s).card := by ring
    have e3 : (d : ℝ) * (|S| + max hp 0 + q + r) = d * |S| + d * max hp 0 + d * q + d * r := by ring
    rw [e2, e3] at h1
    rw [e1]
    linarith
  calc (outDeg ((slab X s ∪ slab Y s).image Prod.snd) : ℝ) ≤ d * (3 * q + |S| + max hp 0 + 3 * r) := this
    _ ≤ d * (2 * max hp 0 + 28 * r) := by
        apply mul_le_mul_of_nonneg_left _ hdr.le
        have : 3 * q + |S| ≤ 3 * (q + |S|) := by have := abs_nonneg S; linarith
        have hm0 : 0 ≤ max hp 0 := le_max_right hp 0
        have h1 : 3 * β * max hp 0 ≤ max hp 0 / 3 := by
          have := mul_le_mul_of_nonneg_right hβ1 hm0; linarith
        have h2 : 9 * β * r ≤ r := by
          have := mul_le_mul_of_nonneg_right hβ1 hr0; linarith
        linarith

open Classical in
/-- **Each slab is nearly empty or nearly full.** -/
theorem slab_small (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {β D : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 9)
    (hd : 0 < d) (hD0 : 0 < D)
    (hpos : 0 < β * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) -
      (1 - β) * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
      β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)) - 4 * eF C X Y / d)
    (hlogB : logb 2 (d * (2 * max (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) 0 +
        28 * C.Om.card)) ≤ d - D / 2) (s : Bool) :
    (min ((slab X s ∪ slab Y s).image Prod.snd).card ((slab X s ∪ slab Y s).image Prod.snd)ᶜ.card : ℝ) ≤
      2 * (d * (2 * max (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) 0 +
        28 * C.Om.card)) / D :=
  small_side _ (slab_outDeg_le hN hβ0 hβ1 hd hpos s) hD0 hlogB

end ErasedChart

end X1362
