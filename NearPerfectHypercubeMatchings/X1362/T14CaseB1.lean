import X1362.T14CaseB0

/-!
# The mixed case: sizes of the small sets

`X1362-proof.md` l. 2359–2364. With `k_e` the active even holes and
`k_o` the active odd holes:

* `|P| ≤ |P'| + k_e`, `|T| ≤ |T'| + k_o` (covered parts are diffuse
  deviations);
* `|U| ≤ |U'| + (|X_cov| - |A_cov|) + k_e`, `|Q| ≤ |Q'| + (|B_cov| - |Y_cov|) + k_o`;
* `|G| ≤ |P| + |Q|` (a lower good source has its column neighbour in `Q`);
* `|E₁| = |O₀|` (both are the active tags of odd parity).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {X Y A B : Finset (Lab d)}

open Classical in
lemma holes_le_ke (S : Finset (Lab d)) (hS : ∀ v ∈ S, C.Act v ∧ lpar v = 0) :
    ((S.filter fun v => ¬ C.Cov v).card : ℝ) ≤ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card := by
  exact_mod_cast card_le_card fun v hv => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, ⟨(hS v h1).1, h2⟩, (hS v h1).2⟩

open Classical in
lemma holes_le_ko (S : Finset (Lab d)) (hS : ∀ v ∈ S, C.Act v ∧ lpar v = 1) :
    ((S.filter fun v => ¬ C.Cov v).card : ℝ) ≤ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card := by
  exact_mod_cast card_le_card fun v hv => by
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_univ _, ⟨(hS v h1).1, h2⟩, (hS v h1).2⟩

open Classical in
/-- **`|G| ≤ |P| + |Q|`.** -/
lemma G_le_PQ (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((A.filter fun a => C.Good B a).card : ℝ) ≤ (A.filter fun v => v.1 = true).card +
      (B.filter fun v => v.1 = true).card := by
  set G := A.filter fun a => C.Good B a
  have h := card_filter_add_card_filter_not (s := G) (fun v => v.1 = true)
  have h1 : (G.filter fun v => v.1 = true).card ≤ (A.filter fun v => v.1 = true).card :=
    card_le_card fun v hv => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩
  have h2 : (G.filter fun v => ¬ v.1 = true).card ≤ (B.filter fun v => v.1 = true).card := by
    refine card_le_card_of_injOn cap ?_ (fun a _ b _ h => cap_inj h)
    intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq, G, mem_filter] at hv
    obtain ⟨⟨hA, hg⟩, hs⟩ := hv
    simp only [mem_coe, mem_filter]
    refine ⟨hN.close _ hA hg _ (cap_adj v) (cap_act (hN.hA v hA).1), ?_⟩
    simp only [cap, flipL_none]; simpa using hs
  have : (G.card : ℝ) = (G.filter fun v => v.1 = true).card + (G.filter fun v => ¬ v.1 = true).card := by
    exact_mod_cast h.symm
  have h1' : ((G.filter fun v => v.1 = true).card : ℝ) ≤ (A.filter fun v => v.1 = true).card := by exact_mod_cast h1
  have h2' : ((G.filter fun v => ¬ v.1 = true).card : ℝ) ≤ (B.filter fun v => v.1 = true).card := by exact_mod_cast h2
  linarith

open Classical in
/-- **`|E₁| = |O₀|`.** -/
lemma E1_eq_O0 : (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = true).card =
    (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false).card := by
  apply card_bij (fun v _ => cap v)
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact ⟨cap_act hv.1, lpar_one_of hv.2.1, by simp [cap, hv.2.2]⟩
  · intro a _ b _ h; exact cap_inj h
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    refine ⟨cap w, ?_, by simp [cap]⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨cap_act hw.1, lpar_zero_of hw.2.1, by simp [cap, hw.2.2]⟩

lemma card_sdiff_real {S T : Finset (Lab d)} (h : T ⊆ S) : ((S \ T).card : ℝ) = S.card - T.card := by
  have := card_sdiff_add_card_eq_card h
  have : ((S \ T).card : ℝ) + T.card = S.card := by exact_mod_cast this
  linarith

open Classical in
/-- **`|U| ≤ |U'| + (|X_cov| - |A_cov|) + k_e`.** -/
lemma U_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ A).card : ℝ) ≤
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ X).card +
      (((X.filter fun v => C.Cov v).card : ℝ) - (A.filter fun v => C.Cov v).card) +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card := by
  set E0 := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false
  have hsub : (A.filter fun v => C.Cov v) ⊆ X.filter fun v => C.Cov v :=
    fun a ha => mem_filter.mpr ⟨hN.normA a (mem_filter.mp ha).1 (mem_filter.mp ha).2, (mem_filter.mp ha).2⟩
  have hc : E0 \ A ⊆ ((E0 \ X) ∪ ((X.filter fun v => C.Cov v) \ (A.filter fun v => C.Cov v))) ∪
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0) := by
    intro v hv
    obtain ⟨hE, hA⟩ := mem_sdiff.mp hv
    have hE' := (mem_filter.mp hE).2
    simp only [mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
    by_cases hX : v ∈ X
    · by_cases hcv : C.Cov v
      · exact Or.inl (Or.inr ⟨⟨hX, hcv⟩, fun h => hA h.1⟩)
      · exact Or.inr ⟨⟨hE'.1, hcv⟩, hE'.2.1⟩
    · exact Or.inl (Or.inl ⟨hE, hX⟩)
  have h1 := card_le_card hc
  have h2 := card_union_le ((E0 \ X) ∪ ((X.filter fun v => C.Cov v) \ (A.filter fun v => C.Cov v)))
    (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0)
  have h3 := card_union_le (E0 \ X) ((X.filter fun v => C.Cov v) \ (A.filter fun v => C.Cov v))
  have h4 := card_sdiff_real hsub
  have : (E0 \ A).card ≤ (E0 \ X).card + ((X.filter fun v => C.Cov v) \ (A.filter fun v => C.Cov v)).card +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card := by omega
  have : ((E0 \ A).card : ℝ) ≤ (E0 \ X).card + ((X.filter fun v => C.Cov v) \ (A.filter fun v => C.Cov v)).card +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card := by exact_mod_cast this
  linarith

open Classical in
/-- **`|Q| ≤ |Q'| + (|B_cov| - |Y_cov|) + k_o`.** -/
lemma Q_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((B.filter fun v => v.1 = true).card : ℝ) ≤ (Y.filter fun v => v.1 = true).card +
      (((B.filter fun v => C.Cov v).card : ℝ) - (Y.filter fun v => C.Cov v).card) +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card := by
  have hsub : (Y.filter fun v => C.Cov v) ⊆ B.filter fun v => C.Cov v :=
    fun y hy => mem_filter.mpr ⟨hN.normY y (mem_filter.mp hy).1 (mem_filter.mp hy).2, (mem_filter.mp hy).2⟩
  have hc : (B.filter fun v => v.1 = true) ⊆ ((Y.filter fun v => v.1 = true) ∪
      ((B.filter fun v => C.Cov v) \ (Y.filter fun v => C.Cov v))) ∪
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1) := by
    intro v hv
    obtain ⟨hB, hs⟩ := mem_filter.mp hv
    simp only [mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
    by_cases hY : v ∈ Y
    · exact Or.inl (Or.inl ⟨hY, hs⟩)
    · by_cases hcv : C.Cov v
      · exact Or.inl (Or.inr ⟨⟨hB, hcv⟩, fun h => hY h.1⟩)
      · exact Or.inr ⟨⟨(hN.hB v hB).1, hcv⟩, (lpar_cases v).resolve_left (hN.hB v hB).2⟩
  have h1 := card_le_card hc
  have h2 := card_union_le ((Y.filter fun v => v.1 = true) ∪
      ((B.filter fun v => C.Cov v) \ (Y.filter fun v => C.Cov v))) (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1)
  have h3 := card_union_le (Y.filter fun v => v.1 = true) ((B.filter fun v => C.Cov v) \ (Y.filter fun v => C.Cov v))
  have h4 := card_sdiff_real hsub
  have : (B.filter fun v => v.1 = true).card ≤ (Y.filter fun v => v.1 = true).card +
      ((B.filter fun v => C.Cov v) \ (Y.filter fun v => C.Cov v)).card +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card := by omega
  have : ((B.filter fun v => v.1 = true).card : ℝ) ≤ (Y.filter fun v => v.1 = true).card +
      ((B.filter fun v => C.Cov v) \ (Y.filter fun v => C.Cov v)).card +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card := by exact_mod_cast this
  linarith

open Classical in
/-- **`|T| ≤ |T'| + k_o`.** -/
lemma T_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ B).card : ℝ) ≤
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ Y).card +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card := by
  set O0 := univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false
  have hc : O0 \ B ⊆ (O0 \ Y) ∪ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1) := by
    intro v hv
    obtain ⟨hO, hB⟩ := mem_sdiff.mp hv
    have hO' := (mem_filter.mp hO).2
    simp only [mem_union, mem_sdiff, mem_filter, mem_univ, true_and]
    by_cases hY : v ∈ Y
    · exact Or.inr ⟨⟨hO'.1, fun hc => hB (hN.normY v hY hc)⟩, hO'.2.1⟩
    · exact Or.inl ⟨hO, hY⟩
  have := (card_le_card hc).trans (card_union_le _ _)
  exact_mod_cast this

open Classical in
/-- **`|P| ≤ |P'| + k_e`.** -/
lemma P_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((A.filter fun v => v.1 = true).card : ℝ) ≤ (X.filter fun v => v.1 = true).card +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card := by
  have hc : (A.filter fun v => v.1 = true) ⊆ (X.filter fun v => v.1 = true) ∪
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0) := by
    intro v hv
    obtain ⟨hA, hs⟩ := mem_filter.mp hv
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hcv : C.Cov v
    · exact Or.inl ⟨hN.normA v hA hcv, hs⟩
    · exact Or.inr ⟨⟨(hN.hA v hA).1, hcv⟩, (hN.hA v hA).2⟩
  have := (card_le_card hc).trans (card_union_le _ _)
  exact_mod_cast this

open Classical in
/-- The holes of `A` are even holes. -/
lemma holeA_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((A.filter fun a => ¬ C.Cov a).card : ℝ) ≤ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card :=
  holes_le_ke A fun v hv => hN.hA v hv

open Classical in
lemma holeX_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((X.filter fun a => ¬ C.Cov a).card : ℝ) ≤ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card :=
  holes_le_ke X fun v hv => hN.hX v hv

open Classical in
lemma holeY_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((Y.filter fun a => ¬ C.Cov a).card : ℝ) ≤ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card :=
  holes_le_ko Y fun v hv => ⟨(hN.hY v hv).1, (lpar_cases v).resolve_left (hN.hY v hv).2⟩

open Classical in
/-- **The diffuse deviations of a nearly full slab zero** lie off its projection. -/
lemma slab0_compl (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    (((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ X).card : ℝ) +
      ((univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ Y).card ≤
      ((slab X false ∪ slab Y false).image Prod.snd)ᶜ.card := by
  set U' := (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ v.1 = false) \ X
  set T' := (univ.filter fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ v.1 = false) \ Y
  have hdisj : Disjoint U' T' := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (mem_filter.mp (mem_sdiff.mp h1).1).2.2.1
    have b := (mem_filter.mp (mem_sdiff.mp h2).1).2.2.1
    rw [a] at b; exact absurd b (by decide)
  have hs : ∀ v ∈ U' ∪ T', v.1 = false := by
    intro v hv
    rcases mem_union.mp hv with h | h <;> exact (mem_filter.mp (mem_sdiff.mp h).1).2.2.2
  have hmap : ((U' ∪ T').card) ≤ ((slab X false ∪ slab Y false).image Prod.snd)ᶜ.card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro v hv
      rw [mem_coe] at hv
      rw [mem_coe, mem_compl, mem_image]
      rintro ⟨w, hw, hwv⟩
      have hws : w.1 = false := by
        rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).2
      have hwv' : w = v := Prod.ext (by rw [hws, hs v hv]) hwv
      subst hwv'
      rcases mem_union.mp hv with h | h
      · obtain ⟨h0, hX⟩ := mem_sdiff.mp h
        rcases mem_union.mp hw with h' | h'
        · exact hX (mem_filter.mp h').1
        · exact (hN.hY w (mem_filter.mp h').1).2 (mem_filter.mp h0).2.2.1
      · obtain ⟨h0, hY⟩ := mem_sdiff.mp h
        rcases mem_union.mp hw with h' | h'
        · have := (hN.hX w (mem_filter.mp h').1).2
          rw [(mem_filter.mp h0).2.2.1] at this; exact absurd this (by decide)
        · exact hY (mem_filter.mp h').1
    · intro a ha b hb h
      exact Prod.ext (by rw [hs a ha, hs b hb]) h
  rw [card_union_of_disjoint hdisj] at hmap
  exact_mod_cast hmap

open Classical in
/-- **The diffuse deviations of a nearly empty slab one** are its projection. -/
lemma slab1_img (hN : C.NormCut (fun v => lpar v = 0) X Y A B) :
    ((X.filter fun v => v.1 = true).card : ℝ) + (Y.filter fun v => v.1 = true).card ≤
      ((slab X true ∪ slab Y true).image Prod.snd).card := by
  have hdisj : Disjoint (slab X true) (slab Y true) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    exact (hN.hY v (mem_filter.mp h2).1).2 (hN.hX v (mem_filter.mp h1).1).2
  have : (slab X true ∪ slab Y true).card = ((slab X true ∪ slab Y true).image Prod.snd).card := by
    rw [card_image_of_injOn]
    intro a ha b hb h
    have h1 : a.1 = true := by rcases mem_union.mp ha with h | h <;> exact (mem_filter.mp h).2
    have h2 : b.1 = true := by rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp h).2
    exact Prod.ext (by rw [h1, h2]) h
  rw [← this, card_union_of_disjoint hdisj]
  simp only [slab]; push_cast; rfl

open Classical in
/-- **`|X| - |Y| ≤ e_F/d + 2r`.** -/
lemma xy_le (hN : C.NormCut (fun v => lpar v = 0) X Y A B) (hd : 0 < d) :
    (X.card : ℝ) - Y.card ≤ eF C X Y / d + 2 * C.Om.card := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiff : ∀ t : Bool, ((slab X t).card : ℝ) - (slab Y t).card ≤ (C.eFs X Y t : ℝ) / d + C.Om.card := by
    intro t
    have h1 := C.slab_diff_le X Y t
    have h1' : ((d * (slab X t).card : ℕ) : ℝ) ≤ ((d * (slab Y t).card + C.eFs X Y t +
        ((slab X t ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1'
    have h2 := inS_le hN t
    unfold inS at h2
    have : d * (((slab X t).card : ℝ) - (slab Y t).card) ≤ d * ((C.eFs X Y t : ℝ) / d + C.Om.card) := by
      rw [mul_add, mul_div_cancel₀ _ hdr.ne']; linarith
    exact le_of_mul_le_mul_left this hdr
  have hfa : ((slab X false).card : ℝ) + (slab X true).card = X.card := card_slab_add X
  have hfb : ((slab Y false).card : ℝ) + (slab Y true).card = Y.card := card_slab_add Y
  have heF := C.eFs_add X Y
  have e : (C.eFs X Y false : ℝ) / d + (C.eFs X Y true : ℝ) / d = eF C X Y / d := by
    rw [← heF, add_div]
  linarith [hdiff false, hdiff true]

end ErasedChart

end X1362
