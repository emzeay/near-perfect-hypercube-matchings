import X1362.T14Swap0

/-!
# The slab swap: transported quantities

Cardinalities, normalized cuts, erasure counts and escapes are invariant
under `ErasedChart.swap`, and the projection of slab `s` of a transported
set is the flipped projection of slab `!s` of the original.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d) (i₀ : Fin d)

lemma card_swp (S : Finset (Lab d)) : (S.image (swp i₀)).card = S.card :=
  card_image_of_injective _ (swp_inj i₀)

lemma mem_swp {S : Finset (Lab d)} {v : Lab d} : swp i₀ v ∈ S.image (swp i₀) ↔ v ∈ S :=
  (swp_inj i₀).mem_finset_image

lemma mem_swp' {S : Finset (Lab d)} {v : Lab d} : v ∈ S.image (swp i₀) ↔ swp i₀ v ∈ S := by
  rw [← mem_swp i₀ (v := swp i₀ v), swp_swp]

lemma filter_swp (S : Finset (Lab d)) (P : Lab d → Prop) (Q : Lab d → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ v, P (swp i₀ v) ↔ Q v) :
    ((S.image (swp i₀)).filter P).card = (S.filter Q).card := by
  rw [filter_image, card_image_of_injective _ (swp_inj i₀)]
  congr 1; ext v; simp only [mem_filter, h]

lemma univ_filter_swp (P : Lab d → Prop) (Q : Lab d → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ v, P (swp i₀ v) ↔ Q v) :
    (univ.filter P).card = (univ.filter Q).card := by
  have : (univ : Finset (Lab d)) = univ.image (swp i₀) := by
    ext v; simp only [mem_univ, mem_image, true_and, true_iff]; exact ⟨swp i₀ v, swp_swp _ _⟩
  conv_lhs => rw [this]
  exact filter_swp i₀ univ P Q h

lemma swap_Om_card : (C.swap i₀).Om.card = C.Om.card :=
  card_image_of_injective _ (flip_inj' i₀)

open Classical in
lemma swap_PO : (C.swap i₀).PO = C.PO.image (flip i₀) := by
  unfold PO
  ext t
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨ha, hc, hm⟩, rfl⟩
    refine ⟨(swp i₀ v).2, ⟨swp i₀ v, ?_, rfl⟩, ?_⟩
    · rw [← swp_swp i₀ v] at ha hc hm
      rw [swap_Act] at ha; rw [swap_Cov] at hc
      rw [swap_mate C i₀ hc, swap_Act] at hm
      exact ⟨ha, hc, hm⟩
    · simp [swp_snd, flip_flip]
  · rintro ⟨_, ⟨v, ⟨ha, hc, hm⟩, rfl⟩, rfl⟩
    refine ⟨swp i₀ v, ⟨(swap_Act C i₀ v).mpr ha, (swap_Cov C i₀ v).mpr hc, ?_⟩, rfl⟩
    rw [swap_mate C i₀ hc, swap_Act]; exact hm

open Classical in
lemma swap_theta (v : Lab d) :
    (univ.filter fun i : Fin d => flip i (swp i₀ v).2 ∈ (C.swap i₀).Om ∪ (C.swap i₀).PO).card =
      (univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card := by
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, swap_PO, swp_snd, mem_union]
  rw [flip_comm' i i₀]
  have hO : flip i₀ (flip i v.2) ∈ (C.swap i₀).Om ↔ flip i v.2 ∈ C.Om :=
    (flip_inj' i₀).mem_finset_image
  rw [hO, (flip_inj' i₀).mem_finset_image]

lemma prod_filter_swp (S : Finset (Lab d)) (P Q : Lab d × Fin d → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ p : Lab d × Fin d, P (swp i₀ p.1, p.2) ↔ Q p) :
    ((S.image (swp i₀) ×ˢ (univ : Finset (Fin d))).filter P).card =
      ((S ×ˢ (univ : Finset (Fin d))).filter Q).card := by
  have hinj : Function.Injective (fun p : Lab d × Fin d => (swp i₀ p.1, p.2)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (swp_inj i₀ hab.1) hab.2
  have e : S.image (swp i₀) ×ˢ (univ : Finset (Fin d)) =
      (S ×ˢ (univ : Finset (Fin d))).image fun p => (swp i₀ p.1, p.2) := by
    ext ⟨v, i⟩
    constructor
    · intro hm
      obtain ⟨hv, -⟩ := mem_product.mp hm
      obtain ⟨w, hw, hwv⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨(w, i), mem_product.mpr ⟨hw, mem_univ _⟩, by rw [hwv]⟩
    · intro hm
      obtain ⟨⟨w, j⟩, hp, he⟩ := mem_image.mp hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      exact mem_product.mpr ⟨mem_image.mpr ⟨w, (mem_product.mp hp).1, h1⟩, mem_univ _⟩
  rw [e, filter_image, card_image_of_injective _ hinj]
  congr 1; ext p; simp only [mem_filter, h]

open Classical in
lemma swap_eF (X Y : Finset (Lab d)) :
    eF (C.swap i₀) (X.image (swp i₀)) (Y.image (swp i₀)) = eF C X Y := by
  unfold eF
  apply prod_filter_swp
  intro p
  rw [tgt_swp, swap_Act, mem_swp]

open Classical in
lemma swap_sum_rho (X : Finset (Lab d)) :
    ∑ x ∈ X.image (swp i₀), ((C.swap i₀).rho x : ℝ) = ∑ x ∈ X, (C.rho x : ℝ) := by
  rw [sum_image (fun a _ b _ h => swp_inj i₀ h)]
  exact sum_congr rfl fun x _ => by rw [swap_rho]

open Classical in
lemma swap_slab_img (X Y : Finset (Lab d)) (s : Bool) :
    ((slab (X.image (swp i₀)) s ∪ slab (Y.image (swp i₀)) s).image Prod.snd) =
      ((slab X (!s) ∪ slab Y (!s)).image Prod.snd).image (flip i₀) := by
  ext t; constructor
  · intro ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    refine mem_image.mpr ⟨(swp i₀ v).2, mem_image.mpr ⟨swp i₀ v, ?_, rfl⟩, by simp [swp_snd, flip_flip]⟩
    rcases mem_union.mp hv with h | h
    · obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_swp' i₀).mp h1, by rw [swp_fst, h2]⟩)
    · obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_swp' i₀).mp h1, by rw [swp_fst, h2]⟩)
  · intro ht
    obtain ⟨_, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    refine mem_image.mpr ⟨swp i₀ v, ?_, rfl⟩
    rcases mem_union.mp hv with h | h
    · obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact mem_union_left _ (mem_filter.mpr ⟨(mem_swp i₀).mpr h1, by rw [swp_fst, h2, Bool.not_not]⟩)
    · obtain ⟨h1, h2⟩ := mem_filter.mp h
      exact mem_union_right _ (mem_filter.mpr ⟨(mem_swp i₀).mpr h1, by rw [swp_fst, h2, Bool.not_not]⟩)

lemma card_slab_img_swap (X Y : Finset (Lab d)) (s : Bool) :
    ((slab (X.image (swp i₀)) s ∪ slab (Y.image (swp i₀)) s).image Prod.snd).card =
      ((slab X (!s) ∪ slab Y (!s)).image Prod.snd).card := by
  rw [swap_slab_img, card_image_of_injective _ (flip_inj' i₀)]

lemma card_slab_compl_swap (X Y : Finset (Lab d)) (s : Bool) :
    ((slab (X.image (swp i₀)) s ∪ slab (Y.image (swp i₀)) s).image Prod.snd)ᶜ.card =
      ((slab X (!s) ∪ slab Y (!s)).image Prod.snd)ᶜ.card := by
  rw [card_compl, card_compl, card_slab_img_swap]

/-- **Normalized cuts transport.** -/
theorem swap_normCut {X Y A B : Finset (Lab d)} (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    (C.swap i₀).NormCut (fun v => lpar v = 0) (X.image (swp i₀)) (Y.image (swp i₀))
      (A.image (swp i₀)) (B.image (swp i₀)) where
  hev := hN.hev
  hX := by
    intro x hx; rw [mem_swp'] at hx
    rw [← swp_swp i₀ x, swap_Act, lpar_swp]; exact hN.hX _ hx
  hY := by
    intro x hx; rw [mem_swp'] at hx
    rw [← swp_swp i₀ x, swap_Act, lpar_swp]; exact hN.hY _ hx
  hA := by
    intro x hx; rw [mem_swp'] at hx
    rw [← swp_swp i₀ x, swap_Act, lpar_swp]; exact hN.hA _ hx
  hB := by
    intro x hx; rw [mem_swp'] at hx
    rw [← swp_swp i₀ x, swap_Act, lpar_swp]; exact hN.hB _ hx
  normA := by
    intro a ha hc; rw [mem_swp'] at ha ⊢
    rw [← swp_swp i₀ a, swap_Cov] at hc; exact hN.normA _ ha hc
  normY := by
    intro a ha hc; rw [mem_swp'] at ha ⊢
    rw [← swp_swp i₀ a, swap_Cov] at hc; exact hN.normY _ ha hc
  close := by
    intro a ha hg y hy hact
    rw [mem_swp'] at ha ⊢
    rw [← swp_swp i₀ a, swap_Good] at hg
    rw [← swp_swp i₀ a, ← swp_swp i₀ y, swp_adj] at hy
    rw [← swp_swp i₀ y, swap_Act] at hact
    exact hN.close _ ha hg _ hy hact
  conv := by
    intro y hh hev hB a ha hadj
    rw [mem_swp'] at ha hB
    rw [← swp_swp i₀ y, swap_Hole] at hh
    rw [← swp_swp i₀ y, lpar_swp] at hev
    rw [← swp_swp i₀ a, ← swp_swp i₀ y, swp_adj] at hadj
    exact hN.conv _ hh hev hB _ ha hadj

end ErasedChart

end X1362
