import X1362.SR5

/-!
# Weak axis, part 3: the class assignments on a slab chart, and the transverse `w₁`

A slab chart `ι : Q_D □ Q_R → Q_n` (injective, onto the slab `u k = s`, reflecting
adjacency, with background row `(splitO Ob (ι a)).1 = a.1`). The live labels of the slab
repair box are the chart points `a` with `a.1 ∉ F` and `ι a` exposed. A small one-coloured
set of them is a small set of live nonreserve sources of `Q_n`, and the class assignments
(which keep the `k` bit, `y k = x k`) stay inside the slab: **`slab_small_S`**,
**`slab_small_T`** (the `hsmallS`, `hsmallT` of `RepairHyp`). **`w1_of_classes_weak`**: the
survivor assignment of `w1_of_classes`, transverse to the weak axis (`Transv {j₀}`).
-/

namespace X1362

open Finset SimpleGraph

variable {n : ℕ}

section Chart

variable {Ob : Finset (Fin n)} {R : ℕ} (ι : Cube Ob.card × Cube R → Cube n) (hι : Function.Injective ι)
  (k : Fin n) (s : Bool) (hk : ∀ a, ι a k = s) (hsurj : ∀ y, y k = s → ∃ b, ι b = y)
  (hadj : ∀ a b, (cubeGraph n).Adj (ι a) (ι b) → (boxHost Ob.card R).Adj a b)
  (hrow : ∀ a, (splitO Ob (ι a)).1 = a.1)
  (Wn : Finset (Cube n)) (F : Finset (Cube Ob.card)) (Pn : SimpleGraph (Cube n))

open Classical in
/-- The live labels of a slab chart. -/
noncomputable def liveS : Finset (Cube Ob.card × Cube R) :=
  (univ.filter fun q : Cube Ob.card × Cube R => q.1 ∉ F) \ (univ.filter fun a => ι a ∉ Wn)

open Classical in
lemma mem_liveS (a : Cube Ob.card × Cube R) : a ∈ liveS ι Wn F ↔ a.1 ∉ F ∧ ι a ∈ Wn := by
  unfold liveS
  simp only [mem_sdiff, Finset.mem_filter, mem_univ, true_and, not_not]

include hι in
lemma liveS_inj : Function.Injective (fun a : {q // q ∈ liveS ι Wn F} => ι a.1) := fun _ _ h =>
  Subtype.ext (hι h)

include hsurj hrow in
lemma exists_liveS {y : Cube n} (hyk : y k = s) (hy : y ∈ Wn) (hF : (splitO Ob y).1 ∉ F) :
    ∃ b : {q // q ∈ liveS ι Wn F}, ι b.1 = y := by
  obtain ⟨b, rfl⟩ := hsurj y hyk
  exact ⟨⟨b, (mem_liveS ι Wn F b).mpr ⟨by rw [← hrow]; exact hF, hy⟩⟩, rfl⟩

include hι hk hsurj hadj hrow in
open Classical in
/-- **Transfer of a cube assignment to the live labels of a slab chart.** -/
theorem slab_transfer {κ u dem : ℝ} (S : Finset {q // q ∈ liveS ι Wn F})
    (G : Cube n → Cube n → ℝ) (hG0 : ∀ x y, 0 ≤ G x y) (hGκ : ∀ x y, G x y ≤ κ)
    (hGs : ∀ x y, G x y ≠ 0 → x ∈ S.image (fun a => ι a.1) ∧ (cubeGraph n).Adj x y ∧ y k = x k ∧
      y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y)
    (hGo : ∀ x ∈ S.image (fun a => ι a.1), ∑ y, G x y = dem) (hGi : ∀ y, ∑ x, G x y ≤ u) :
    let g : {q // q ∈ liveS ι Wn F} → {q // q ∈ liveS ι Wn F} → ℝ := fun a b => G (ι a.1) (ι b.1)
    (∀ a b, 0 ≤ g a b) ∧ (∀ a b, g a b ≤ κ) ∧
    (∀ a b, g a b ≠ 0 → ((liveG (boxHost Ob.card R) (Pn.comap ι) (liveS ι Wn F)).comap
      (Function.Embedding.subtype _)).Adj a b) ∧
    (∀ a ∈ S, ∑ b, g a b = dem) ∧ (∀ b, ∑ a, g a b ≤ u) := by
  intro g
  refine ⟨fun a b => hG0 _ _, fun a b => hGκ _ _, fun a b h => ?_, fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨-, hadj', -, -, -, hnP⟩ := hGs _ _ h
    exact ⟨a.2, b.2, hadj _ _ hadj', by simpa using hnP⟩
  · rw [← hGo _ (mem_image_of_mem _ ha)]
    apply Fintype.sum_of_injective (fun a : {q // q ∈ liveS ι Wn F} => ι a.1) (liveS_inj ι hι Wn F)
    · intro y hy
      by_contra hne
      obtain ⟨-, -, hyk, hyW, hyF, -⟩ := hGs _ _ hne
      obtain ⟨b, hb⟩ := exists_liveS ι k s hsurj hrow Wn F (hyk.trans (hk a.1)) hyW hyF
      exact hy ⟨b, hb⟩
    · intro b; rfl
  · calc ∑ a, g a b = ∑ x, G x (ι b.1) := by
          apply Fintype.sum_of_injective (fun a : {q // q ∈ liveS ι Wn F} => ι a.1) (liveS_inj ι hι Wn F)
          · intro x hx
            by_contra hne
            obtain ⟨hxS, -⟩ := hGs _ _ hne
            obtain ⟨a, -, rfl⟩ := mem_image.mp hxS
            exact hx ⟨a, rfl⟩
          · intro a; rfl
      _ ≤ u := hGi _

variable {sX : ℕ} {dem u κ : ℝ}
  (hcl : ∀ (s p : Bool) (X : Finset (Cube n)),
    (∀ x ∈ X, x ∈ Wn ∧ (splitO Ob x).1 ∉ F ∧ x k = s ∧ decide (IsEven x) = p) → X.card ≤ sX →
    ∃ g : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
      (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph n).Adj x y ∧ y k = x k ∧
        y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y) ∧
      (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u))

include hcl hrow in
open Classical in
lemma slab_assign (S : Finset {q // q ∈ liveS ι Wn F}) (hS : S.card ≤ sX) :
    ∃ G : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ G x y) ∧ (∀ x y, G x y ≤ κ) ∧
      (∀ x y, G x y ≠ 0 → x ∈ S.image (fun a => ι a.1) ∧ (cubeGraph n).Adj x y ∧ y k = x k ∧
        y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y) ∧
      (∀ x ∈ S.image (fun a => ι a.1), ∑ y, G x y = dem) ∧ (∀ y, ∑ x, G x y ≤ u) := by
  obtain ⟨G, h0, h1, h2, h3, h4⟩ := combine_classes k (κ := κ) (u := u) (dem := dem)
    (S.image (fun a => ι a.1))
    (fun x y => y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y)
    (fun s' p X hX hXc => by
      obtain ⟨g, g0, g1, g2, g3, g4⟩ := hcl s' p X (fun x hx => by
        obtain ⟨a, -, rfl⟩ := mem_image.mp (hX hx)
        have ha := (mem_liveS ι Wn F a.1).mp a.2
        exact ⟨ha.2, by rw [hrow]; exact ha.1, (hXc _ hx).1, (hXc _ hx).2⟩)
        ((card_le_card hX).trans (card_image_le.trans hS))
      exact ⟨g, g0, g1, fun x y h => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g2 x y h
        exact ⟨a1, a2, a3, a4, a5, a6⟩, g3, g4⟩)
  exact ⟨G, h0, h1, fun x y h => by
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 x y h
    exact ⟨a1, a2, a3, a4, a5, a6⟩, h3, h4⟩

include hι hk hsurj hadj hrow hcl in
open Classical in
/-- **The small-source estimate on a slab chart.** -/
theorem slab_small_S {δ₄ Kh s₀ : ℝ} (hu : 0 < u) (hnum : u * (1 + δ₄) ≤ dem) (hKh : κ / u ≤ Kh)
    (hs₀ : s₀ ≤ sX) (S T : Finset {q // q ∈ liveS ι Wn F}) (hScard : (S.card : ℝ) ≤ s₀) :
    δ₄ * S.card ≤ T.card + Kh *
      eB ((liveG (boxHost Ob.card R) (Pn.comap ι) (liveS ι Wn F)).comap
        (Function.Embedding.subtype _)) S T - S.card := by
  have hSc : S.card ≤ sX := by
    have : (S.card : ℝ) ≤ sX := hScard.trans hs₀
    exact_mod_cast this
  obtain ⟨G, h0, h1, h2, h3, h4⟩ := slab_assign ι k hrow Wn F Pn hcl S hSc
  obtain ⟨g0, g1, g2, g3, g4⟩ := slab_transfer ι hι k s hk hsurj hadj hrow Wn F Pn S G h0 h1 h2 h3 h4
  have key := small_src_of_scaled _ hu S T _ g0 g1 g2 g3 g4 hnum
  have heB : (0 : ℝ) ≤ eB ((liveG (boxHost Ob.card R) (Pn.comap ι) (liveS ι Wn F)).comap
      (Function.Embedding.subtype _)) S T := Nat.cast_nonneg _
  nlinarith

include hι hk hsurj hadj hrow hcl in
open Classical in
/-- **The small-target estimate on a slab chart.** -/
theorem slab_small_T (col : Cube Ob.card × Cube R → Bool)
    (hbip : ∀ a b, (boxHost Ob.card R).Adj a b → col a ≠ col b)
    {δ₄ Kh s₀ : ℝ} (hu : 0 < u) (hnum : u * (1 + δ₄) ≤ dem) (hKh : κ / u ≤ Kh)
    (hs₀ : s₀ ≤ sX)
    (hshore : (univ.filter fun v : {q // q ∈ liveS ι Wn F} => col v = true).card =
      (univ.filter fun v : {q // q ∈ liveS ι Wn F} => col v = false).card)
    (S T : Finset {q // q ∈ liveS ι Wn F}) (hS : ∀ v ∈ S, col v = true) (hT : ∀ w ∈ T, col w = false)
    (hTc : (((univ.filter fun v : {q // q ∈ liveS ι Wn F} => col v = false) \ T).card : ℝ) ≤ s₀) :
    δ₄ * ((univ.filter fun v : {q // q ∈ liveS ι Wn F} => col v = false) \ T).card ≤ T.card + Kh *
      eB ((liveG (boxHost Ob.card R) (Pn.comap ι) (liveS ι Wn F)).comap
        (Function.Embedding.subtype _)) S T - S.card := by
  set H := (liveG (boxHost Ob.card R) (Pn.comap ι) (liveS ι Wn F)).comap (Function.Embedding.subtype _)
  set Y := (univ.filter fun v : {q // q ∈ liveS ι Wn F} => col v = false) \ T
  have hYc : Y.card ≤ sX := by
    have : (Y.card : ℝ) ≤ sX := hTc.trans hs₀
    exact_mod_cast this
  obtain ⟨G, h0, h1, h2, h3, h4⟩ := slab_assign ι k hrow Wn F Pn hcl Y hYc
  obtain ⟨g0, g1, g2, g3, g4⟩ := slab_transfer ι hι k s hk hsurj hadj hrow Wn F Pn Y G h0 h1 h2 h3 h4
  have hbipH : ∀ a b, H.Adj a b → col a ≠ col b := fun a b h => hbip _ _ h.2.2.1
  have key := small_tgt_of_assign H (fun v => col v.1) hbipH hshore (κ := κ / u) (δ₄ := δ₄) S T hS hT
    (fun a b => (fun a b => G (ι a.1) (ι b.1)) a b / u) (fun a b => div_nonneg (g0 a b) hu.le)
    (fun a b => div_le_div_of_nonneg_right (g1 a b) hu.le)
    (fun a b h => g2 a b (fun h0 => h (by simp only [h0, zero_div])))
    (fun a ha => by rw [← sum_div, g3 a ha, le_div_iff₀ hu]; linarith)
    (fun b => by
      rw [← sum_div, div_le_one hu]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => g0 a b).trans (g4 b))
  have heB : (0 : ℝ) ≤ eB H S T := Nat.cast_nonneg _
  nlinarith

end Chart

open Classical in
/-- **The survivor assignment on the clock box, transverse to the weak axis.** -/
theorem w1_of_classes_weak {Ob O : Finset (Fin n)} (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card))
    (Wn : Finset (Cube n)) (Pn : SimpleGraph (Cube n)) (F : Finset (Cube Ob.card)) {sX : ℕ}
    {dem u κ η ε₁ : ℝ}
    (hdem : 0 < dem) (hκη : κ / dem ≤ η) (huε : u / dem ≤ 1 - ε₁)
    (hcl : ∀ (s p : Bool) (X : Finset (Cube n)),
      (∀ x ∈ X, x ∈ Wn ∧ (splitO Ob x).1 ∉ F ∧ x (inO O j₀) = s ∧ decide (IsEven x) = p) →
      X.card ≤ sX →
      ∃ g : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph n).Adj x y ∧ y (inO O j₀) = x (inO O j₀) ∧
          y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u))
    (U : Finset (Cube Ob.card)) (hUF : Disjoint U F)
    (hsize : (univ.filter fun x : Cube n => x ∈ Wn ∧ (splitO Ob x).1 ∈ U).card ≤ sX) :
    ∃ w₁ : Cube O.card × Cube (n - O.card) → Cube O.card × Cube (n - O.card) → ℝ,
      (∀ p q, 0 ≤ w₁ p q) ∧ (∀ p q, w₁ p q ≤ η) ∧
      (∀ p q, w₁ p q ≠ 0 → p ∈ Wn.map (splitO O).toEmbedding ∧ p.1 ∈ rowsOver hOO U ∧
        (boxHost O.card (n - O.card)).Adj p q ∧ ¬ (Pn.comap (splitO O).symm).Adj p q ∧
        q ∈ Wn.map (splitO O).toEmbedding ∧ q.1 ∉ rowsOver hOO F ∧
        Transv ({j₀} : Finset (Fin (n - O.card))) p q) ∧
      (∀ p ∈ Wn.map (splitO O).toEmbedding, p.1 ∈ rowsOver hOO U → ∑ q, w₁ p q = 1) ∧
      (∀ q, ∑ p, w₁ p q ≤ 1 - ε₁) := by
  set A := univ.filter fun x : Cube n => x ∈ Wn ∧ (splitO Ob x).1 ∈ U
  obtain ⟨G, hG0, hGκ, hGs, hGo, hGi⟩ := combine_classes (inO O j₀) (κ := κ) (u := u) (dem := dem) A
    (fun x y => y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y)
    (fun s p X hXA hX => by
      obtain ⟨g, h0, h1, h2, h3, h4⟩ := hcl s p X (fun x hx => by
        obtain ⟨hxW, hxU⟩ := (Finset.mem_filter.mp (hXA hx)).2
        exact ⟨hxW, fun hF => Finset.disjoint_left.mp hUF hxU hF, (hX x hx).1, (hX x hx).2⟩)
        ((card_le_card hXA).trans hsize)
      exact ⟨g, h0, h1, fun x y h => by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h2 x y h
        exact ⟨a1, a2, a3, a4, a5, a6⟩, h3, h4⟩)
  set e := (splitO O).symm
  have hmemW : ∀ q, q ∈ Wn.map (splitO O).toEmbedding ↔ e q ∈ Wn := fun q => by
    simp only [mem_map_equiv]; rfl
  have hrow : ∀ q : Cube O.card × Cube (n - O.card), rowMap hOO q.1 = (splitO Ob (e q)).1 := by
    intro q
    have := rowMap_split hOO (e q)
    simp only [e, Equiv.apply_symm_apply] at this
    exact this
  have hsnd : ∀ q : Cube O.card × Cube (n - O.card), e q (inO O j₀) = q.2 j₀ := by
    intro q
    have := splitO_snd O (e q) j₀
    simp only [e, Equiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨fun p q => G (e p) (e q) / dem, fun p q => div_nonneg (hG0 _ _) hdem.le,
    fun p q => (div_le_div_of_nonneg_right (hGκ _ _) hdem.le).trans hκη, ?_, ?_, ?_⟩
  · intro p q h
    have hG : G (e p) (e q) ≠ 0 := fun h' => h (by show G (e p) (e q) / dem = 0; rw [h', zero_div])
    obtain ⟨hA, hadj, hk, hqW, hqF, hnP⟩ := hGs _ _ hG
    obtain ⟨hpW, hpU⟩ := (Finset.mem_filter.mp hA).2
    refine ⟨(hmemW p).mpr hpW, ?_, ?_, hnP, (hmemW q).mpr hqW, ?_, ?_⟩
    · rw [mem_rowsOver, hrow]; exact hpU
    · have := ((splitIsoO O).map_adj_iff (v := e p) (w := e q)).mpr hadj
      simpa [splitIsoO_apply, e] using this
    · rw [mem_rowsOver, hrow]; exact hqF
    · intro j hj
      rw [mem_singleton] at hj
      rw [hj]
      rintro ⟨-, he⟩
      rw [hsnd, hsnd, he, flip_apply_self] at hk
      cases h' : p.2 j₀ <;> rw [h'] at hk <;> simp at hk
  · intro p hp hpU
    have hpA : e p ∈ A := Finset.mem_filter.mpr ⟨mem_univ _, (hmemW p).mp hp, by
      rw [← hrow]; exact (mem_rowsOver hOO).mp hpU⟩
    rw [← sum_div]
    have : ∑ q, G (e p) (e q) = ∑ y, G (e p) y := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [this, hGo _ hpA, div_self hdem.ne']
  · intro q
    rw [← sum_div]
    have : ∑ p, G (e p) (e q) = ∑ x, G x (e q) := Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [this]
    exact (div_le_div_of_nonneg_right (hGi _) hdem.le).trans huε

end X1362
