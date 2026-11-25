import X1362.W1Surv
import X1362.SmallCut
import X1362.SA3
import X1362.ForwardCut3

/-!
# The small-set estimates of the repair from the survivor assignments

`X1362-proof.md` l. 3330–3335 ("If `|S| ≤ s₀`, scale its strict unit
assignment … If `|T̄| ≤ s₀` use the reversed assignment"). The live labels of
the repair box are the exposed nonreserve labels of `Q_n` read through
`splitO Ob`. A small one-coloured set of them is a small set of actual live
nonreserve sources, so the class assignments of the survivor section supply
it (`combine_classes`). This gives `hsmallS` (**`small_S_of_classes`**) and
`hsmallT` (**`small_T_of_classes`**) in the exact form of `RepairHyp`.
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ}

section Transfer

variable {Ob : Finset (Fin n)} (Wn : Finset (Cube n)) (F : Finset (Cube Ob.card))

open Classical in
/-- The live labels of the repair box. -/
noncomputable def liveR : Finset (Cube Ob.card × Cube (n - Ob.card)) :=
  (univ.filter fun q : Cube Ob.card × Cube (n - Ob.card) => q.1 ∉ F) \
    (univ.filter fun u => u ∉ Wn).map (splitO Ob).toEmbedding

/-- A live label as a label of `Q_n`. -/
noncomputable def ιR (a : {q // q ∈ liveR Wn F}) : Cube n := (splitO Ob).symm a.1

lemma ιR_injective : Function.Injective (ιR Wn F) := fun a b h =>
  Subtype.ext ((splitO Ob).symm.injective h)

open Classical in
lemma mem_liveR_iff (q : Cube Ob.card × Cube (n - Ob.card)) :
    q ∈ liveR Wn F ↔ q.1 ∉ F ∧ (splitO Ob).symm q ∈ Wn := by
  unfold liveR
  simp only [mem_sdiff, Finset.mem_filter, mem_univ, true_and, mem_map_equiv, not_not]

lemma ιR_mem (a : {q // q ∈ liveR Wn F}) : ιR Wn F a ∈ Wn ∧ (splitO Ob (ιR Wn F a)).1 ∉ F := by
  have := (mem_liveR_iff Wn F a.1).mp a.2
  refine ⟨this.2, ?_⟩
  simp only [ιR, Equiv.apply_symm_apply]; exact this.1

lemma exists_ιR {y : Cube n} (hy : y ∈ Wn) (hF : (splitO Ob y).1 ∉ F) : ∃ b, ιR Wn F b = y :=
  ⟨⟨splitO Ob y, (mem_liveR_iff Wn F _).mpr ⟨hF, by simpa using hy⟩⟩, by simp [ιR]⟩

open Classical in
/-- **Transfer of a cube assignment to the live labels of the repair box.** -/
theorem transfer_assign (Pn : SimpleGraph (Cube n)) {κ u dem : ℝ} (S : Finset {q // q ∈ liveR Wn F})
    (G : Cube n → Cube n → ℝ) (hG0 : ∀ x y, 0 ≤ G x y) (hGκ : ∀ x y, G x y ≤ κ)
    (hGs : ∀ x y, G x y ≠ 0 → x ∈ S.image (ιR Wn F) ∧ (cubeGraph n).Adj x y ∧
      y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y)
    (hGo : ∀ x ∈ S.image (ιR Wn F), ∑ y, G x y = dem) (hGi : ∀ y, ∑ x, G x y ≤ u) :
    let g : {q // q ∈ liveR Wn F} → {q // q ∈ liveR Wn F} → ℝ := fun a b => G (ιR Wn F a) (ιR Wn F b)
    (∀ a b, 0 ≤ g a b) ∧ (∀ a b, g a b ≤ κ) ∧
    (∀ a b, g a b ≠ 0 → ((liveG (boxHost Ob.card (n - Ob.card)) (Pn.comap (splitO Ob).symm)
      (liveR Wn F)).comap (Function.Embedding.subtype _)).Adj a b) ∧
    (∀ a ∈ S, ∑ b, g a b = dem) ∧ (∀ b, ∑ a, g a b ≤ u) := by
  intro g
  refine ⟨fun a b => hG0 _ _, fun a b => hGκ _ _, fun a b h => ?_, fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨-, hadj, -, -, hnP⟩ := hGs _ _ h
    refine ⟨a.2, b.2, ?_, ?_⟩
    · have := ((splitIsoO Ob).map_adj_iff (v := ιR Wn F a) (w := ιR Wn F b)).mpr hadj
      simpa [splitIsoO_apply, ιR] using this
    · simpa [ιR] using hnP
  · rw [← hGo _ (mem_image_of_mem _ ha)]
    apply Fintype.sum_of_injective (ιR Wn F) (ιR_injective Wn F)
    · intro y hy
      by_contra hne
      obtain ⟨-, -, hyW, hyF, -⟩ := hGs _ _ hne
      obtain ⟨b, rfl⟩ := exists_ιR Wn F hyW hyF
      exact hy ⟨b, rfl⟩
    · intro b; rfl
  · calc ∑ a, g a b = ∑ x, G x (ιR Wn F b) := by
          apply Fintype.sum_of_injective (ιR Wn F) (ιR_injective Wn F)
          · intro x hx
            by_contra hne
            obtain ⟨hxS, -, -, -, -⟩ := hGs _ _ hne
            obtain ⟨a, -, rfl⟩ := mem_image.mp hxS
            exact hx ⟨a, rfl⟩
          · intro a; rfl
      _ ≤ u := hGi _

end Transfer

open Classical in
/-- The cube colouring read on the repair box. -/
noncomputable def colR (Ob : Finset (Fin n)) (q : Cube Ob.card × Cube (n - Ob.card)) : Bool :=
  decide (IsEven ((splitO Ob).symm q))

variable {Ob : Finset (Fin n)} (j : Fin n) (Wn : Finset (Cube n)) (Pn : SimpleGraph (Cube n))
  (F : Finset (Cube Ob.card)) {sX : ℕ} {dem u κ : ℝ}
  (hcl : ∀ (s p : Bool) (X : Finset (Cube n)),
    (∀ x ∈ X, x ∈ Wn ∧ (splitO Ob x).1 ∉ F ∧ x j = s ∧ decide (IsEven x) = p) → X.card ≤ sX →
    ∃ g : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
      (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph n).Adj x y ∧ y j = x j ∧
        y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y) ∧
      (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u))

include hcl in
open Classical in
lemma assign_of_live (S : Finset {q // q ∈ liveR Wn F}) (hS : S.card ≤ sX) :
    ∃ G : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ G x y) ∧ (∀ x y, G x y ≤ κ) ∧
      (∀ x y, G x y ≠ 0 → x ∈ S.image (ιR Wn F) ∧ (cubeGraph n).Adj x y ∧
        y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y) ∧
      (∀ x ∈ S.image (ιR Wn F), ∑ y, G x y = dem) ∧ (∀ y, ∑ x, G x y ≤ u) := by
  obtain ⟨G, h0, h1, h2, h3, h4⟩ := combine_classes j (κ := κ) (u := u) (dem := dem) (S.image (ιR Wn F))
    (fun x y => y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y)
    (fun s p X hX hXc => by
      obtain ⟨g, g0, g1, g2, g3, g4⟩ := hcl s p X (fun x hx => by
        obtain ⟨a, -, rfl⟩ := mem_image.mp (hX hx)
        exact ⟨(ιR_mem Wn F a).1, (ιR_mem Wn F a).2, (hXc _ hx).1, (hXc _ hx).2⟩)
        ((card_le_card hX).trans (card_image_le.trans hS))
      exact ⟨g, g0, g1, fun x y h => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g2 x y h
        exact ⟨a1, a2, a3, a4, a5, a6⟩, g3, g4⟩)
  exact ⟨G, h0, h1, fun x y h => by
    obtain ⟨a1, a2, -, a4, a5, a6⟩ := h2 x y h
    exact ⟨a1, a2, a4, a5, a6⟩, h3, h4⟩

include hcl in
open Classical in
/-- **The small-source estimate of the repair** (`hsmallS`). -/
theorem small_S_of_classes {δ₄ Kh s₀ : ℝ} (hu : 0 < u) (hnum : u * (1 + δ₄) ≤ dem) (hKh : κ / u ≤ Kh)
    (hs₀ : s₀ ≤ sX) (S T : Finset {q // q ∈ liveR Wn F}) (hScard : (S.card : ℝ) ≤ s₀) :
    δ₄ * S.card ≤ T.card + Kh *
      eB ((liveG (boxHost Ob.card (n - Ob.card)) (Pn.comap (splitO Ob).symm) (liveR Wn F)).comap
        (Function.Embedding.subtype _)) S T - S.card := by
  have hSc : S.card ≤ sX := by
    have : (S.card : ℝ) ≤ sX := hScard.trans hs₀
    exact_mod_cast this
  obtain ⟨G, h0, h1, h2, h3, h4⟩ := assign_of_live j Wn Pn F hcl S hSc
  obtain ⟨g0, g1, g2, g3, g4⟩ := transfer_assign Wn F Pn S G h0 h1 h2 h3 h4
  have key := small_src_of_scaled _ hu S T _ g0 g1 g2 g3 g4 hnum
  have heB : (0 : ℝ) ≤ eB ((liveG (boxHost Ob.card (n - Ob.card)) (Pn.comap (splitO Ob).symm)
      (liveR Wn F)).comap (Function.Embedding.subtype _)) S T := Nat.cast_nonneg _
  nlinarith

include hcl in
open Classical in
/-- **The small-target estimate of the repair** (`hsmallT`). -/
theorem small_T_of_classes {δ₄ Kh s₀ : ℝ} (hu : 0 < u) (hnum : u * (1 + δ₄) ≤ dem) (hKh : κ / u ≤ Kh)
    (hs₀ : s₀ ≤ sX)
    (hshore : (univ.filter fun v : {q // q ∈ liveR Wn F} => colR Ob v = true).card =
      (univ.filter fun v : {q // q ∈ liveR Wn F} => colR Ob v = false).card)
    (S T : Finset {q // q ∈ liveR Wn F}) (hS : ∀ v ∈ S, colR Ob v = true) (hT : ∀ w ∈ T, colR Ob w = false)
    (hTc : (((univ.filter fun v : {q // q ∈ liveR Wn F} => colR Ob v = false) \ T).card : ℝ) ≤ s₀) :
    δ₄ * ((univ.filter fun v : {q // q ∈ liveR Wn F} => colR Ob v = false) \ T).card ≤ T.card + Kh *
      eB ((liveG (boxHost Ob.card (n - Ob.card)) (Pn.comap (splitO Ob).symm) (liveR Wn F)).comap
        (Function.Embedding.subtype _)) S T - S.card := by
  set H := (liveG (boxHost Ob.card (n - Ob.card)) (Pn.comap (splitO Ob).symm) (liveR Wn F)).comap
    (Function.Embedding.subtype _)
  set Y := (univ.filter fun v : {q // q ∈ liveR Wn F} => colR Ob v = false) \ T
  have hYc : Y.card ≤ sX := by
    have : (Y.card : ℝ) ≤ sX := hTc.trans hs₀
    exact_mod_cast this
  obtain ⟨G, h0, h1, h2, h3, h4⟩ := assign_of_live j Wn Pn F hcl Y hYc
  obtain ⟨g0, g1, g2, g3, g4⟩ := transfer_assign Wn F Pn Y G h0 h1 h2 h3 h4
  have hbip : ∀ a b, H.Adj a b → colR Ob a ≠ colR Ob b := by
    intro a b h
    have hadj : (cubeGraph n).Adj (ιR Wn F a) (ιR Wn F b) := by
      have h1 : (boxHost Ob.card (n - Ob.card)).Adj (splitIsoO Ob (ιR Wn F a)) (splitIsoO Ob (ιR Wn F b)) := by
        simpa [splitIsoO_apply, ιR] using h.2.2.1
      exact (splitIsoO Ob).map_adj_iff.mp h1
    obtain ⟨i, hi⟩ := cubeGraph_adj_iff_flip.mp hadj
    unfold colR
    have := isEven_flip i (ιR Wn F a)
    rw [← hi] at this
    simp only [ιR] at this
    by_cases h' : IsEven ((splitO Ob).symm a.1) <;> simp_all
  have key := small_tgt_of_assign H (fun v => colR Ob v.1) hbip hshore (κ := κ / u) (δ₄ := δ₄) S T hS hT
    (fun a b => (fun a b => G (ιR Wn F a) (ιR Wn F b)) a b / u) (fun a b => div_nonneg (g0 a b) hu.le)
    (fun a b => div_le_div_of_nonneg_right (g1 a b) hu.le)
    (fun a b h => g2 a b (fun h0 => h (by simp only [h0, zero_div])))
    (fun a ha => by rw [← sum_div, g3 a ha, le_div_iff₀ hu]; linarith)
    (fun b => by
      rw [← sum_div, div_le_one hu]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => g0 a b).trans (g4 b))
  have heB : (0 : ℝ) ≤ eB H S T := Nat.cast_nonneg _
  nlinarith

end X1362
