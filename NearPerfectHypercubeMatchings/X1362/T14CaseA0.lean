import X1362.T14Mix

/-!
# Population facts for the slab cases (Theorem 14)

`X1362-proof.md` l. 2244–2249: `(1 - θ)|G| ≤ |B|` (good stars enter `B`),
`(1 - θ) d |X| ≤ d |Y| + e_F`, `|A| = |A_bad| + |G|`, `h(A) ≤ |G|`, the
reflected-class targets lie in `B`, and `|b_Ω| ≤ βθ(|X| + |Y|)`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

open Classical in
/-- Incidences from `S` into `T` are at most `d|T|`. -/
lemma inc_into_le (S T : Finset (Lab d)) :
    ((S ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ T).card ≤ d * T.card := by
  have : ((S ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ T).card ≤
      (T ×ˢ (univ : Finset (Fin d))).card := by
    refine card_le_card_of_injOn img1 ?_ (fun p _ q _ h => img1_inj h)
    intro p hp
    simp only [coe_filter, Set.mem_setOf_eq] at hp
    simp only [mem_coe, mem_product, mem_univ, and_true, img1]; exact hp.2
  rw [card_product, card_univ, Fintype.card_fin, mul_comm] at this; exact this

open Classical in
/-- At least `d - ρ` incidences of each label are active. -/
lemma act_inc_ge (S : Finset (Lab d)) {θ : ℝ} (hρ : ∀ v ∈ S, (C.rho v : ℝ) ≤ θ * d) :
    (1 - θ) * d * S.card ≤ ((S ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p)).card := by
  have h := card_filter_add_card_filter_not (s := S ×ˢ (univ : Finset (Fin d))) (fun p => C.Act (tgt p))
  rw [card_product, card_univ, Fintype.card_fin] at h
  have hin : (((S ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℝ) ≤ θ * d * S.card := by
    rw [card_eq_sum_ones, sum_filter, sum_product]; push_cast
    rw [mul_comm (θ * d), ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro v hv
    refine le_trans ?_ (hρ v hv)
    unfold rho; rw [card_eq_sum_ones, sum_filter]; push_cast
    apply le_of_eq; apply sum_congr rfl; intro i _
    simp [tgt, Act]
  have : ((S.card * d : ℕ) : ℝ) = ((S ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p)).card +
      ((S ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card := by exact_mod_cast h.symm
  push_cast at this
  nlinarith

open Classical in
/-- `(1 - θ)|G| ≤ |B|`. -/
theorem good_weak (hN : C.NormCut ev X Y A B) {θ : ℝ} (hd : 0 < d)
    (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ θ * d) :
    (1 - θ) * (A.filter fun a => C.Good B a).card ≤ B.card := by
  set G := A.filter fun a => C.Good B a
  have h1 := C.act_inc_ge G (fun v hv => hρ v (hN.hA v (mem_filter.mp hv).1).1)
  have hsub : ((G ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p)) ⊆
      (G ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ B := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨hpG, -⟩ := mem_product.mp hp1
    exact mem_filter.mpr ⟨hp1, hN.close _ (mem_filter.mp hpG).1 (mem_filter.mp hpG).2 _ (tgt_adj p) hp2⟩
  have h2 := (card_le_card hsub).trans (inc_into_le G B)
  have h2' : (((G ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p)).card : ℝ) ≤ d * B.card := by
    exact_mod_cast h2
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have : d * ((1 - θ) * G.card) ≤ d * B.card := by nlinarith
  exact le_of_mul_le_mul_left this hdr

open Classical in
/-- `(1 - θ) d |X| ≤ d |Y| + e_F`. -/
theorem x_weak (hN : C.NormCut ev X Y A B) {θ : ℝ} (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ θ * d) :
    (1 - θ) * d * X.card ≤ d * Y.card + eF C X Y := by
  have h1 := C.act_inc_ge X (fun v hv => hρ v (hN.hX v hv).1)
  have hsub : ((X ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p)) ⊆
      ((X ×ˢ (univ : Finset (Fin d))).filter fun p => tgt p ∈ Y) ∪
        ((X ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p) ∧ tgt p ∉ Y) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    by_cases hy : tgt p ∈ Y
    · exact mem_union_left _ (mem_filter.mpr ⟨hp1, hy⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp1, hp2, hy⟩)
  have h2 := (card_le_card hsub).trans (card_union_le _ _)
  have h3 := inc_into_le X Y
  have : (((X ×ˢ (univ : Finset (Fin d))).filter fun p => C.Act (tgt p)).card : ℝ) ≤ d * Y.card + eF C X Y := by
    unfold eF; exact_mod_cast h2.trans (by omega)
  linarith

open Classical in
lemma card_A_split : (A.card : ℝ) = (A.filter fun a => C.Cov a ∧ ¬ C.Good B a).card +
    (A.filter fun a => C.Good B a).card := by
  rw [← Nat.cast_add]; congr 1
  rw [← card_filter_add_card_filter_not (s := A) (fun a => C.Good B a), add_comm]
  congr 1; congr 1; ext a; simp only [mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨h1, ?_, h2⟩; by_contra h; exact h2 (Or.inl h)
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

open Classical in
lemma holeA_le_G : ((A.filter fun a => ¬ C.Cov a).card : ℝ) ≤ (A.filter fun a => C.Good B a).card := by
  have : (A.filter fun a => ¬ C.Cov a) ⊆ A.filter fun a => C.Good B a :=
    fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, Or.inl (mem_filter.mp ha).2⟩
  exact_mod_cast card_le_card this

open Classical in
lemma Yp_le_B (hN : C.NormCut ev X Y A B) : (((S2 C A B).image tgt).card : ℝ) ≤ B.card := by
  exact_mod_cast card_le_card fun y hy => by
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
    obtain ⟨hp1, hg, ha, -⟩ := mem_filter.mp hp
    exact hN.close _ (mem_product.mp hp1).1 hg _ (tgt_adj p) ha

open Classical in
lemma card_BYH : (((B ∪ Y.filter fun y => ¬ C.Cov y)).card : ℝ) =
    B.card + ((Y.filter fun y => ¬ C.Cov y) \ B).card := by
  rw [← Nat.cast_add]; congr 1
  rw [← card_union_of_disjoint disjoint_sdiff, union_sdiff_self_eq_union]

open Classical in
/-- `|b_Ω| ≤ βθ(|X| + |Y|)`. -/
lemma bOmega_le (hN : C.NormCut ev X Y A B) {θ β : ℝ} (hβ : 0 ≤ β) (hd : 0 < d)
    (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ θ * d) (hρ0 : ∀ v, (0 : ℝ) ≤ C.rho v) :
    |β / d * (∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ))| ≤ β * θ * (X.card + Y.card) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∑ x ∈ X, (C.rho x : ℝ) ≤ θ * d * X.card := by
    rw [mul_comm (θ * d), ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x hx => hρ x (hN.hX x hx).1
  have h2 : ∑ y ∈ Y, (C.rho y : ℝ) ≤ θ * d * Y.card := by
    rw [mul_comm (θ * d), ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun y hy => hρ y (hN.hY y hy).1
  have h3 : 0 ≤ ∑ x ∈ X, (C.rho x : ℝ) := sum_nonneg fun x _ => hρ0 x
  have h4 : 0 ≤ ∑ y ∈ Y, (C.rho y : ℝ) := sum_nonneg fun x _ => hρ0 x
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β / d)]
  have : |∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)| ≤ θ * d * (X.card + Y.card) := by
    rw [abs_le]; constructor <;> nlinarith
  calc β / d * |∑ x ∈ X, (C.rho x : ℝ) - ∑ y ∈ Y, (C.rho y : ℝ)| ≤ β / d * (θ * d * (X.card + Y.card)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = β * θ * (X.card + Y.card) := by field_simp

end ErasedChart

end X1362
