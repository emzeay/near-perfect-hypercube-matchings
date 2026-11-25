import X1362.T14Mixed6

/-!
# The global reduced-deficit estimate

`X1362-proof.md` l. 1919–1937, 2200–2203. At a normalized cut with positive
reduced deficit, `q + |S_*| ≤ 3β h'₊ + 3β r + 8r` (**`pd_global`**), from
`pos_deficit`, `lstar_le_global` and `bOmega_global`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
/-- **The global reduced-deficit estimate.** -/
theorem pd_global (hN : C.NormCut (fun v => lpar v = 0) X Y A B) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 9)
    (hd : 0 < d)
    (hpos : 0 < β * (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) -
      (1 - β) * ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card + (Y.filter fun y => ¬ C.Cov y).card) +
      β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)) - 4 * eF C X Y / d) :
    (eF C X Y : ℝ) / d + |(B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card +
        (Y.filter fun y => ¬ C.Cov y).card| ≤
      3 * β * max (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) 0 +
        3 * β * C.Om.card + 8 * C.Om.card := by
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
  exact hpd'

end ErasedChart

end X1362
