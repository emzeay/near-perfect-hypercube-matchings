import X1362.T14Block

/-!
# Localization, part 3: global consequences of a positive deficit

`X1362-proof.md` l. 1898–1937, 2200–2214.

* `rho_sum_le`: the erased incidences of the labels of one side number at
  most `d r`; hence `|b_Ω| ≤ β r` (`bOmega_global`);
* `links_nonneg`: the covered link crossings `|X| - |Y| + S_* + h'` are
  nonnegative at a normalized cut.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

open Classical in
/-- The erased incidences of one side number at most `d r`. -/
lemma rho_sum_le (hN : C.NormCut ev X Y A B) (S : Finset (Lab d)) (hS : ∀ v ∈ S, ev v ∨ True)
    (hside : ∀ u ∈ S, ∀ v ∈ S, u.2 = v.2 → u = v) :
    ∑ v ∈ S, (C.rho v : ℝ) ≤ d * C.Om.card := by
  have : ∑ v ∈ S, C.rho v ≤ d * C.Om.card := by
    have h1 : ∑ v ∈ S, C.rho v = ((S ×ˢ (univ : Finset (Fin d))).filter fun p => flip p.2 p.1.2 ∈ C.Om).card := by
      rw [card_eq_sum_ones, sum_filter, sum_product]
      apply sum_congr rfl; intro v _; unfold rho; rw [card_eq_sum_ones, sum_filter]
    rw [h1]
    have h2 : ((S ×ˢ (univ : Finset (Fin d))).filter fun p => flip p.2 p.1.2 ∈ C.Om).card ≤
        (C.Om ×ˢ (univ : Finset (Fin d))).card := by
      refine card_le_card_of_injOn (fun p => (flip p.2 p.1.2, p.2)) ?_ ?_
      · intro p hp
        simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true] at hp
        simp only [mem_coe, mem_product, mem_univ, and_true]; exact hp.2
      · intro p hp q hq h
        simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_univ, and_true] at hp hq
        simp only [Prod.mk.injEq] at h
        refine Prod.ext (hside _ hp.1 _ hq.1 ?_) h.2
        have := congrArg (flip p.2) h.1
        rw [flip_flip, h.2, flip_flip] at this; exact this
    rw [card_product, card_univ, Fintype.card_fin, mul_comm] at h2; exact h2
  exact_mod_cast this

open Classical in
/-- **`|b_Ω| ≤ β r`.** -/
lemma bOmega_global (hN : C.NormCut ev X Y A B) {β : ℝ} (hβ : 0 ≤ β) (hd : 0 < d) :
    |β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ))| ≤ β * C.Om.card := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hX := rho_sum_le hN X (fun _ _ => Or.inr trivial) (fun u hu v hv h =>
    side_inj hN.hev (iff_of_true (hN.hX u hu).2 (hN.hX v hv).2) h)
  have hY := rho_sum_le hN Y (fun _ _ => Or.inr trivial) (fun u hu v hv h =>
    side_inj hN.hev (iff_of_false (hN.hY u hu).2 (hN.hY v hv).2) h)
  have h0X : 0 ≤ ∑ x ∈ X, (C.rho x : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h0Y : 0 ≤ ∑ y ∈ Y, (C.rho y : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β / d)]
  have : |∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)| ≤ d * C.Om.card := by
    rw [abs_le]; constructor <;> linarith
  calc β / d * |∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)| ≤ β / d * (d * C.Om.card) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = β * C.Om.card := by field_simp

open Classical in
/-- **The covered link crossings are nonnegative.** -/
lemma links_nonneg (hN : C.NormCut ev X Y A B) :
    0 ≤ (X.card : ℝ) - Y.card + ((B.card : ℝ) - A.card - (X.filter fun x => ¬ C.Cov x).card +
      (Y.filter fun y => ¬ C.Cov y).card) +
      (((A.filter fun a => ¬ C.Cov a).card : ℝ) - (B.filter fun b => ¬ C.Cov b).card) := by
  have hA : (A.filter fun a => C.Cov a) ⊆ X.filter fun x => C.Cov x :=
    fun a ha => mem_filter.mpr ⟨hN.normA a (mem_filter.mp ha).1 (mem_filter.mp ha).2, (mem_filter.mp ha).2⟩
  have hY : (Y.filter fun y => C.Cov y) ⊆ B.filter fun b => C.Cov b :=
    fun y hy => mem_filter.mpr ⟨hN.normY y (mem_filter.mp hy).1 (mem_filter.mp hy).2, (mem_filter.mp hy).2⟩
  have c1 := card_le_card hA
  have c2 := card_le_card hY
  have sX := card_filter_add_card_filter_not (s := X) (fun x => C.Cov x)
  have sY := card_filter_add_card_filter_not (s := Y) (fun x => C.Cov x)
  have sA := card_filter_add_card_filter_not (s := A) (fun x => C.Cov x)
  have sB := card_filter_add_card_filter_not (s := B) (fun x => C.Cov x)
  have c1' : ((A.filter fun a => C.Cov a).card : ℝ) ≤ (X.filter fun x => C.Cov x).card := by exact_mod_cast c1
  have c2' : ((Y.filter fun a => C.Cov a).card : ℝ) ≤ (B.filter fun x => C.Cov x).card := by exact_mod_cast c2
  have sX' : ((X.filter fun x => C.Cov x).card : ℝ) + (X.filter fun x => ¬ C.Cov x).card = X.card := by
    exact_mod_cast sX
  have sY' : ((Y.filter fun x => C.Cov x).card : ℝ) + (Y.filter fun x => ¬ C.Cov x).card = Y.card := by
    exact_mod_cast sY
  have sA' : ((A.filter fun x => C.Cov x).card : ℝ) + (A.filter fun x => ¬ C.Cov x).card = A.card := by
    exact_mod_cast sA
  have sB' : ((B.filter fun x => C.Cov x).card : ℝ) + (B.filter fun x => ¬ C.Cov x).card = B.card := by
    exact_mod_cast sB
  linarith

end ErasedChart

end X1362
