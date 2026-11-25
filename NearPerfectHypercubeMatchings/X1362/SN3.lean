import X1362.SurvB3

/-!
# Survivor numerics, III: the global test on the touched labels only

`X1362-proof.md` l. 2660–2672 ("a signed phase test … involves at most `O(kq/δ)` seeds").
A copy with no forest edge (no parent and no children) is exposed in every outcome
(**`expo_of_isolated`**), with probability one (**`pPr_expo_isolated`**). Hence the global test
on `globN` and on its touched part `globN'` have the same deviation from the mean, and
`budget_active` holds with the global test on `globN'` (**`budget_active'`**). The touched part
has at most `4 |supp w'|` labels (**`card_globN'_le`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

/-- **An isolated vertex is exposed in every outcome.** -/
lemma expo_of_isolated {v : V} (hp : F.par v = none) (hc : F.ch v = ∅) (L : ℕ) (ω : V → Option V) :
    F.expo L ω v := by
  rw [F.expo_iff]
  rintro (h | ⟨w, hw, -⟩)
  · rw [F.sel_root hp] at h; exact absurd h (by simp)
  · have : w ∈ F.ch v := by simp [ch, hw]
    rw [hc] at this; simp at this

lemma pPr_expo_isolated (x : V → ℝ) {v : V} (hp : F.par v = none) (hc : F.ch v = ∅) (L : ℕ) :
    pPr (F.plaw x) (fun ω => F.expo L ω v) = 1 := by
  have : (fun ω => F.expo L ω v) = fun _ => True :=
    funext fun ω => propext ⟨fun _ => trivial, fun _ => F.expo_of_isolated hp hc L ω⟩
  rw [this]
  exact pPr_true (fun i => F.plaw_sum (x := x) i)

end RForest

open Classical in
/-- The touched global test set: active covered labels of slab `false` whose copy has a forest
edge. -/
noncomputable def globN' (C : ErasedChart d) (F : RForest (Lab d ⊕ Lab d)) : Finset (Lab d ⊕ Lab d) :=
  (univ.filter fun v : Lab d => C.Act v ∧ C.Cov v ∧ v.1 = false ∧
    ((F.par (ErasedChart.cp v)).isSome ∨ (F.ch (ErasedChart.cp v)).Nonempty)).map ErasedChart.cpE

lemma globN'_sub (C : ErasedChart d) (F : RForest (Lab d ⊕ Lab d)) : globN' C F ⊆ globN C := by
  intro z hz
  unfold globN' at hz; unfold globN
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
  simp only [Finset.mem_filter, mem_univ, true_and] at hv
  exact mem_map_of_mem _ (by simp [hv.1, hv.2.1, hv.2.2.1])

open Classical in
/-- The deviation of the global test is the same on `globN` and on `globN'`. -/
lemma glob_dev_eq (C : ErasedChart d) (F : RForest (Lab d ⊕ Lab d)) (x : Lab d ⊕ Lab d → ℝ) (L : ℕ) (ω) :
    F.test L (globN C) globA ω -
      ∑ v ∈ globN C, globA v * pPr (F.plaw x) (fun ω => F.expo L ω v) =
    F.test L (globN' C F) globA ω -
      ∑ v ∈ globN' C F, globA v * pPr (F.plaw x) (fun ω => F.expo L ω v) := by
  have key : ∀ N : Finset (Lab d ⊕ Lab d), F.test L N globA ω -
      ∑ v ∈ N, globA v * pPr (F.plaw x) (fun ω => F.expo L ω v) =
      ∑ v ∈ N, globA v * ((if F.expo L ω v then 1 else 0) - pPr (F.plaw x) (fun ω => F.expo L ω v)) := by
    intro N
    unfold RForest.test
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [key, key]
  symm
  apply sum_subset (globN'_sub C F)
  intro z hz hnz
  unfold globN at hz
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
  simp only [Finset.mem_filter, mem_univ, true_and] at hv
  have hiso : ¬ ((F.par (ErasedChart.cp v)).isSome ∨ (F.ch (ErasedChart.cp v)).Nonempty) := by
    intro h; apply hnz
    unfold globN'
    exact mem_map_of_mem _ (by simp only [Finset.mem_filter, mem_univ, true_and]; exact ⟨hv.1, hv.2.1, hv.2.2, h⟩)
  push Not at hiso
  have hp : F.par (ErasedChart.cp v) = none := by simpa using hiso.1
  have hc : F.ch (ErasedChart.cp v) = ∅ := hiso.2
  simp only [ErasedChart.cpE, Function.Embedding.coeFn_mk]
  rw [F.pPr_expo_isolated x hp hc L]
  simp [F.expo_of_isolated hp hc L ω]

open Classical in
/-- **The budget of the switching step**, with the global test on the touched labels. -/
theorem budget_active' {M : (cubeGraph (d + 1)).Subgraph} (hM : IsMaximalMatching M) (j : Fin (d + 1))
    (Om : Finset (Cube d)) (F : RForest (Lab d ⊕ Lab d)) (x : Lab d ⊕ Lab d → ℝ) (L : ℕ) (ω)
    {tg : ℝ} {q : ℕ}
    (hglob : |F.test L (globN' (chartOf M hM j Om) F) globA ω -
      ∑ v ∈ globN' (chartOf M hM j Om) F, globA v * pPr (F.plaw x) (fun ω => F.expo L ω v)| ≤ tg)
    (hph : |∑ v ∈ univ.filter (fun v : Lab d => v.1 = false),
        ((if (chartOf M hM j Om).Act v ∧ (chartOf M hM j Om).Cov v then (sg v : ℝ) *
          pPr (F.plaw x) (fun ω => F.expo L ω (ErasedChart.cp v)) else 0) +
        (if (chartOf M hM j Om).Hole v then (sg v : ℝ) else 0))| ≤ 2 / q) :
    ((|∑ x ∈ aslab j Om false, (if x ∈ holes M then cs j x else
        if F.covered L ω (ErasedChart.cp (labEquiv j x)) then 0 else cs j x)| : ℤ) : ℝ) ≤ tg + 2 / q := by
  refine budget_active hM j Om F x L ω ?_ hph
  rw [glob_dev_eq]
  exact hglob

/-- The vertices with a parent are at most twice the support of `w`. -/
lemma card_hasPar_le {A : Type} [Fintype A] [DecidableEq A] (w : A → A → ℝ)
    (par : A ⊕ A → Option (A ⊕ A)) (hpp : ∀ v u, par v = some u → 0 < pairW w v u) :
    (univ.filter fun z : A ⊕ A => (par z).isSome).card ≤
      2 * ((univ : Finset (A × A)).filter fun ab => w ab.1 ab.2 ≠ 0).card := by
  classical
  let f : A ⊕ A → (A × A) × Bool := fun z => match z with
    | Sum.inl a => ((a, match par (Sum.inl a) with | some (Sum.inr b) => b | _ => a), true)
    | Sum.inr b => ((match par (Sum.inr b) with | some (Sum.inl a) => a | _ => b, b), false)
  have hinj : Set.InjOn f (univ.filter fun z : A ⊕ A => (par z).isSome) := by
    intro z₁ _ z₂ _ h
    rcases z₁ with a₁ | b₁ <;> rcases z₂ with a₂ | b₂ <;> simp [f] at h
    · rw [h.1]
    · rw [h.2]
  have hmap : ∀ z ∈ (univ.filter fun z : A ⊕ A => (par z).isSome),
      f z ∈ ((univ : Finset (A × A)).filter fun ab => w ab.1 ab.2 ≠ 0) ×ˢ (univ : Finset Bool) := by
    intro z hz
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hz).2
    have hpos := hpp z u hu
    rcases z with a | b <;> rcases u with a' | b'
    · simp [pairW] at hpos
    · simp only [f, hu, mem_product, Finset.mem_filter, mem_univ, true_and, and_true]
      simp only [pairW] at hpos; exact hpos.ne'
    · simp only [f, hu, mem_product, Finset.mem_filter, mem_univ, true_and, and_true]
      simp only [pairW] at hpos; exact hpos.ne'
    · simp [pairW] at hpos
  have := card_le_card_of_injOn f hmap hinj
  rw [card_product, card_univ, Fintype.card_bool] at this
  omega

/-- **The touched vertices** are at most four times the support of `w`. -/
lemma card_touched_le {A : Type} [Fintype A] [DecidableEq A] (w : A → A → ℝ)
    (par : A ⊕ A → Option (A ⊕ A)) (dep : A ⊕ A → ℕ) (hdep : ∀ v u, par v = some u → dep u < dep v)
    (H : Finset (A ⊕ A)) (hpp : ∀ v u, par v = some u → 0 < pairW w v u) :
    (univ.filter fun z : A ⊕ A => ((rfOf par dep hdep H).par z).isSome ∨
      ((rfOf par dep hdep H).ch z).Nonempty).card ≤
      4 * ((univ : Finset (A × A)).filter fun ab => w ab.1 ab.2 ≠ 0).card := by
  classical
  set T1 := univ.filter fun z : A ⊕ A => (par z).isSome
  have hsub : (univ.filter fun z : A ⊕ A => ((rfOf par dep hdep H).par z).isSome ∨
      ((rfOf par dep hdep H).ch z).Nonempty) ⊆ T1 ∪ T1.image (fun z => (par z).getD z) := by
    intro z hz
    rcases (Finset.mem_filter.mp hz).2 with h | ⟨w', hw'⟩
    · exact mem_union_left _ (Finset.mem_filter.mpr ⟨mem_univ _, h⟩)
    · have hpw : par w' = some z := (Finset.mem_filter.mp hw').2
      refine mem_union_right _ (mem_image.mpr ⟨w', Finset.mem_filter.mpr ⟨mem_univ _, by simp [hpw]⟩, ?_⟩)
      simp [hpw]
  have h1 : T1.card ≤ 2 * ((univ : Finset (A × A)).filter fun ab => w ab.1 ab.2 ≠ 0).card := by
    convert card_hasPar_le w par hpp
  have h2 := card_union_le T1 (T1.image (fun z => (par z).getD z))
  have h3 := card_image_le (s := T1) (f := fun z => (par z).getD z)
  have := card_le_card hsub
  omega

/-- **The touched global test set** has at most `4 |supp w'|` labels. -/
lemma card_globN'_le (C : ErasedChart d) (w : Lab d → Lab d → ℝ)
    (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
    (hdep : ∀ v u, par v = some u → dep u < dep v) (H : Finset (Lab d ⊕ Lab d))
    (hpp : ∀ v u, par v = some u → 0 < pairW w v u) :
    (globN' C (rfOf par dep hdep H)).card ≤
      4 * ((univ : Finset (Lab d × Lab d)).filter fun ab => w ab.1 ab.2 ≠ 0).card := by
  classical
  refine le_trans (card_le_card ?_) (card_touched_le w par dep hdep H hpp)
  intro z hz
  unfold globN' at hz
  obtain ⟨v, hv, rfl⟩ := mem_map.mp hz
  simp only [Finset.mem_filter, mem_univ, true_and] at hv ⊢
  exact hv.2.2.2

end X1362
