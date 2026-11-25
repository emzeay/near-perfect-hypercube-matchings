import X1362.T13Thr
import X1362.LayerCake

/-!
# Lemma 13: the small sets of a price vector

`X1362-proof.md` l. 2476–2511. Fix prices `ξ` on the labels and a bound
`m` for the smaller side of every slab at every threshold with unmet
demand (`thr_small` + `small_side`). At such a threshold a slab is *empty*
(`Esm`: its projection has at most `m` tags) or *full*. The even small set
`SE` collects the threshold sources in empty slabs and the missing sources in
full slabs, over all thresholds with unmet demand; `SO` does the same on the
odd side. Both are unions of four chains of sets of size `≤ m`, so
`|SE|, |SO| ≤ 4m` (**`card_SE_le`**, **`card_SO_le`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

section prices

variable (C)

open Classical in
noncomputable def St (ξ : Lab d → ℝ) (t : ℝ) : Finset (Lab d) := (lcThr ξ t).filter fun v => C.Act v ∧ lpar v = 0

open Classical in
noncomputable def Yt (ξ : Lab d → ℝ) (t : ℝ) : Finset (Lab d) := (lcThr ξ t).filter fun v => C.Act v ∧ lpar v = 1

open Classical in
noncomputable def MSt (ξ : Lab d → ℝ) (t : ℝ) : Finset (Lab d) :=
  univ.filter fun v => C.Act v ∧ lpar v = 0 ∧ ¬ t < ξ v

open Classical in
noncomputable def MYt (ξ : Lab d → ℝ) (t : ℝ) : Finset (Lab d) :=
  univ.filter fun v => C.Act v ∧ lpar v = 1 ∧ ¬ t < ξ v

open Classical in
noncomputable def Tt (ξ : Lab d → ℝ) (t : ℝ) (s : Bool) : Finset (Cube d) :=
  (slab (C.St ξ t) s ∪ slab (C.Yt ξ t) s).image Prod.snd

end prices

variable (W : C.PWit β pp) (ξ : Lab d → ℝ) (m : ℝ)

/-- The unmet demand at a threshold. -/
noncomputable def Lt (t : ℝ) : ℝ := ∑ v ∈ lcThr ξ t, reqB W v - 4 / d * eF C (C.St ξ t) (C.Yt ξ t)

open Classical in
/-- The even small set. -/
noncomputable def SE : Finset (Lab d) :=
  univ.filter fun x => ∃ t, 0 < Lt W ξ t ∧
    ((x ∈ C.St ξ t ∧ ((C.Tt ξ t x.1).card : ℝ) ≤ m) ∨ (x ∈ C.MSt ξ t ∧ ¬ ((C.Tt ξ t x.1).card : ℝ) ≤ m))

open Classical in
/-- The odd small set. -/
noncomputable def SO : Finset (Lab d) :=
  univ.filter fun y => ∃ t, 0 < Lt W ξ t ∧
    ((y ∈ C.Yt ξ t ∧ ((C.Tt ξ t y.1).card : ℝ) ≤ m) ∨ (y ∈ C.MYt ξ t ∧ ¬ ((C.Tt ξ t y.1).card : ℝ) ≤ m))

open Classical in
lemma St_anti {t t' : ℝ} (h : t ≤ t') : C.St ξ t' ⊆ C.St ξ t := by
  intro v hv
  simp only [St, lcThr, mem_filter, mem_univ, true_and] at hv ⊢
  exact ⟨by linarith [hv.1], hv.2⟩

open Classical in
lemma Yt_anti {t t' : ℝ} (h : t ≤ t') : C.Yt ξ t' ⊆ C.Yt ξ t := by
  intro v hv
  simp only [Yt, lcThr, mem_filter, mem_univ, true_and] at hv ⊢
  exact ⟨by linarith [hv.1], hv.2⟩

open Classical in
lemma MSt_mono {t t' : ℝ} (h : t ≤ t') : C.MSt ξ t ⊆ C.MSt ξ t' := by
  intro v hv
  simp only [MSt, mem_filter, mem_univ, true_and, not_lt] at hv ⊢
  exact ⟨hv.1, hv.2.1, by linarith [hv.2.2]⟩

open Classical in
lemma MYt_mono {t t' : ℝ} (h : t ≤ t') : C.MYt ξ t ⊆ C.MYt ξ t' := by
  intro v hv
  simp only [MYt, mem_filter, mem_univ, true_and, not_lt] at hv ⊢
  exact ⟨hv.1, hv.2.1, by linarith [hv.2.2]⟩

lemma slab_mono {A B : Finset (Lab d)} (h : A ⊆ B) (s : Bool) : slab A s ⊆ slab B s :=
  filter_subset_filter _ h

open Classical in
lemma card_slab_le_T (t : ℝ) (s : Bool) :
    (slab (C.St ξ t) s).card ≤ (C.Tt ξ t s).card ∧ (slab (C.Yt ξ t) s).card ≤ (C.Tt ξ t s).card := by
  have hinj : ∀ Z : Finset (Lab d), Z ⊆ slab (C.St ξ t) s ∪ slab (C.Yt ξ t) s → Z.card ≤ (C.Tt ξ t s).card := by
    intro Z hZ
    have : Z.card = (Z.image Prod.snd).card := by
      rw [card_image_of_injOn]
      intro a ha b hb h
      have h1 : a.1 = s := by
        rcases mem_union.mp (hZ ha) with h | h <;> exact (mem_filter.mp h).2
      have h2 : b.1 = s := by
        rcases mem_union.mp (hZ hb) with h | h <;> exact (mem_filter.mp h).2
      exact Prod.ext (by rw [h1, h2]) h
    rw [this]; exact card_le_card (image_subset_image hZ)
  exact ⟨hinj _ subset_union_left, hinj _ subset_union_right⟩

open Classical in
lemma card_slab_M_le (t : ℝ) (s : Bool) :
    (slab (C.MSt ξ t) s).card + (slab (C.MYt ξ t) s).card ≤ (C.Tt ξ t s)ᶜ.card := by
  have hdisj : Disjoint (slab (C.MSt ξ t) s) (slab (C.MYt ξ t) s) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [slab, MSt, MYt, mem_filter, mem_univ, true_and] at h1 h2
    rw [h1.1.2.1] at h2; exact absurd h2.1.2.1 (by decide)
  rw [← card_union_of_disjoint hdisj]
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro v hv
    rw [mem_coe] at hv
    rw [mem_coe, mem_compl]
    intro hT
    obtain ⟨w, hw, hwv⟩ := mem_image.mp hT
    have hvs : v.1 = s := by rcases mem_union.mp hv with h | h <;> exact (mem_filter.mp h).2
    have hws : w.1 = s := by rcases mem_union.mp hw with h | h <;> exact (mem_filter.mp h).2
    have hwv' : w = v := Prod.ext (by rw [hws, hvs]) hwv
    subst hwv'
    have hin : t < ξ w := by
      rcases mem_union.mp hw with h | h
      · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).2
    rcases mem_union.mp hv with h | h
    · exact (mem_filter.mp (mem_filter.mp h).1).2.2.2 hin
    · exact (mem_filter.mp (mem_filter.mp h).1).2.2.2 hin
  · intro a ha b hb h
    have h1 : a.1 = s := by rcases mem_union.mp ha with h | h <;> exact (mem_filter.mp h).2
    have h2 : b.1 = s := by rcases mem_union.mp hb with h | h <;> exact (mem_filter.mp h).2
    exact Prod.ext (by rw [h1, h2]) h

open Classical in
lemma not_le_compl {t : ℝ} {s : Bool} (hmin : (min (C.Tt ξ t s).card (C.Tt ξ t s)ᶜ.card : ℝ) ≤ m)
    (h : ¬ ((C.Tt ξ t s).card : ℝ) ≤ m) : ((C.Tt ξ t s)ᶜ.card : ℝ) ≤ m := by
  rcases min_le_iff.mp hmin with h' | h'
  · exact absurd h' h
  · exact h'

open Classical in
/-- **The even small set is small.** -/
theorem card_SE_le (hm : 0 ≤ m)
    (hsmall : ∀ t, 0 < Lt W ξ t → ∀ s, (min (C.Tt ξ t s).card (C.Tt ξ t s)ᶜ.card : ℝ) ≤ m) :
    ((SE W ξ m).card : ℝ) ≤ 4 * m := by
  set M := ⌊m⌋₊
  have hM : ∀ x : ℕ, (x : ℝ) ≤ m → x ≤ M := fun x h => Nat.le_floor h
  -- the four chains
  have c1 : ∀ s : Bool, ∃ U : Finset (Lab d), U.card ≤ M ∧ ∀ t ∈ {t | 0 < Lt W ξ t ∧ ((C.Tt ξ t s).card : ℝ) ≤ m},
      slab (C.St ξ t) s ⊆ U := fun s =>
    card_union_chain_le (fun t => slab (C.St ξ t) s) _
      (fun a _ b _ => (le_total a b).elim (fun h => Or.inr (slab_mono (St_anti ξ h) s))
        (fun h => Or.inl (slab_mono (St_anti ξ h) s)))
      (fun t ht => hM _ (le_trans (by exact_mod_cast (card_slab_le_T ξ t s).1) ht.2))
  have c2 : ∀ s : Bool, ∃ U : Finset (Lab d), U.card ≤ M ∧ ∀ t ∈ {t | 0 < Lt W ξ t ∧ ¬ ((C.Tt ξ t s).card : ℝ) ≤ m},
      slab (C.MSt ξ t) s ⊆ U := fun s =>
    card_union_chain_le (fun t => slab (C.MSt ξ t) s) _
      (fun a _ b _ => (le_total a b).elim (fun h => Or.inl (slab_mono (MSt_mono ξ h) s))
        (fun h => Or.inr (slab_mono (MSt_mono ξ h) s)))
      (fun t ht => hM _ (le_trans (by
        have := card_slab_M_le (C := C) ξ t s
        have h2 : (slab (C.MSt ξ t) s).card ≤ (C.Tt ξ t s)ᶜ.card := by omega
        exact_mod_cast h2) (not_le_compl ξ m (hsmall t ht.1 s) ht.2)))
  obtain ⟨U0, hU0, hU0s⟩ := c1 false
  obtain ⟨U1, hU1, hU1s⟩ := c1 true
  obtain ⟨V0, hV0, hV0s⟩ := c2 false
  obtain ⟨V1, hV1, hV1s⟩ := c2 true
  have hsub : SE W ξ m ⊆ U0 ∪ U1 ∪ V0 ∪ V1 := by
    intro x hx
    obtain ⟨t, hpos, hcase⟩ := (mem_filter.mp hx).2
    rcases hcase with ⟨hxS, hE⟩ | ⟨hxM, hF⟩
    · cases hs : x.1
      · rw [hs] at hE
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hU0s t ⟨hpos, hE⟩ (mem_filter.mpr ⟨hxS, hs⟩))))
      · rw [hs] at hE
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hU1s t ⟨hpos, hE⟩ (mem_filter.mpr ⟨hxS, hs⟩))))
    · cases hs : x.1
      · rw [hs] at hF
        exact mem_union_left _ (mem_union_right _ (hV0s t ⟨hpos, hF⟩ (mem_filter.mpr ⟨hxM, hs⟩)))
      · rw [hs] at hF
        exact mem_union_right _ (hV1s t ⟨hpos, hF⟩ (mem_filter.mpr ⟨hxM, hs⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (U0 ∪ U1 ∪ V0) V1
  have h3 := card_union_le (U0 ∪ U1) V0
  have h4 := card_union_le U0 U1
  have : (SE W ξ m).card ≤ 4 * M := by omega
  have hMm : (M : ℝ) ≤ m := Nat.floor_le hm
  calc ((SE W ξ m).card : ℝ) ≤ 4 * M := by exact_mod_cast this
    _ ≤ 4 * m := by linarith

open Classical in
/-- **The odd small set is small.** -/
theorem card_SO_le (hm : 0 ≤ m)
    (hsmall : ∀ t, 0 < Lt W ξ t → ∀ s, (min (C.Tt ξ t s).card (C.Tt ξ t s)ᶜ.card : ℝ) ≤ m) :
    ((SO W ξ m).card : ℝ) ≤ 4 * m := by
  set M := ⌊m⌋₊
  have hM : ∀ x : ℕ, (x : ℝ) ≤ m → x ≤ M := fun x h => Nat.le_floor h
  have c1 : ∀ s : Bool, ∃ U : Finset (Lab d), U.card ≤ M ∧ ∀ t ∈ {t | 0 < Lt W ξ t ∧ ((C.Tt ξ t s).card : ℝ) ≤ m},
      slab (C.Yt ξ t) s ⊆ U := fun s =>
    card_union_chain_le (fun t => slab (C.Yt ξ t) s) _
      (fun a _ b _ => (le_total a b).elim (fun h => Or.inr (slab_mono (Yt_anti ξ h) s))
        (fun h => Or.inl (slab_mono (Yt_anti ξ h) s)))
      (fun t ht => hM _ (le_trans (by exact_mod_cast (card_slab_le_T ξ t s).2) ht.2))
  have c2 : ∀ s : Bool, ∃ U : Finset (Lab d), U.card ≤ M ∧ ∀ t ∈ {t | 0 < Lt W ξ t ∧ ¬ ((C.Tt ξ t s).card : ℝ) ≤ m},
      slab (C.MYt ξ t) s ⊆ U := fun s =>
    card_union_chain_le (fun t => slab (C.MYt ξ t) s) _
      (fun a _ b _ => (le_total a b).elim (fun h => Or.inl (slab_mono (MYt_mono ξ h) s))
        (fun h => Or.inr (slab_mono (MYt_mono ξ h) s)))
      (fun t ht => hM _ (le_trans (by
        have := card_slab_M_le (C := C) ξ t s
        have h2 : (slab (C.MYt ξ t) s).card ≤ (C.Tt ξ t s)ᶜ.card := by omega
        exact_mod_cast h2) (not_le_compl ξ m (hsmall t ht.1 s) ht.2)))
  obtain ⟨U0, hU0, hU0s⟩ := c1 false
  obtain ⟨U1, hU1, hU1s⟩ := c1 true
  obtain ⟨V0, hV0, hV0s⟩ := c2 false
  obtain ⟨V1, hV1, hV1s⟩ := c2 true
  have hsub : SO W ξ m ⊆ U0 ∪ U1 ∪ V0 ∪ V1 := by
    intro x hx
    obtain ⟨t, hpos, hcase⟩ := (mem_filter.mp hx).2
    rcases hcase with ⟨hxS, hE⟩ | ⟨hxM, hF⟩
    · cases hs : x.1
      · rw [hs] at hE
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ (hU0s t ⟨hpos, hE⟩ (mem_filter.mpr ⟨hxS, hs⟩))))
      · rw [hs] at hE
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ (hU1s t ⟨hpos, hE⟩ (mem_filter.mpr ⟨hxS, hs⟩))))
    · cases hs : x.1
      · rw [hs] at hF
        exact mem_union_left _ (mem_union_right _ (hV0s t ⟨hpos, hF⟩ (mem_filter.mpr ⟨hxM, hs⟩)))
      · rw [hs] at hF
        exact mem_union_right _ (hV1s t ⟨hpos, hF⟩ (mem_filter.mpr ⟨hxM, hs⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (U0 ∪ U1 ∪ V0) V1
  have h3 := card_union_le (U0 ∪ U1) V0
  have h4 := card_union_le U0 U1
  have : (SO W ξ m).card ≤ 4 * M := by omega
  have hMm : (M : ℝ) ≤ m := Nat.floor_le hm
  calc ((SO W ξ m).card : ℝ) ≤ 4 * M := by exact_mod_cast this
    _ ≤ 4 * m := by linarith

end ErasedChart

end X1362
