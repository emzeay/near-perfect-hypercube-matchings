import X1362.RepairSub

/-!
# The forward-cut input on the live labels

`X1362-proof.md` l. 3242–3258. The repair runs on the subtype of live
labels `Lv = NR \ Int`. For a cut `(S, T)` of live labels whose smaller
combined side `s` exceeds `s₀`, with `Δ ≥ -(c₁/Nw) s`, the live forward count
is at least `c₂ s`. If `S ∪ T` is the smaller side this is `forward_cut`;
otherwise complement the cut and exchange the parities (`eB_swap`), and apply
`forward_cut` through `flipIso 0 ≫ ψ` with the colours negated. The phase
hypotheses transfer by `phase_card_flip`.
-/

namespace X1362

open Finset SimpleGraph

variable {N D R : ℕ}

open Classical in
/-- **`hfwd` on the live labels.** -/
theorem live_hfwd (hBB : BonamiBeckner) (ψ : cubeGraph N ≃g boxHost D R) (hN2 : 2 ≤ N)
    (F : Finset (Cube D)) {sF : ℕ} (hsF : ∀ b, (flagD F b).card ≤ sF) (hD : 10 * sF + 10 ≤ D)
    (P M : SimpleGraph (Cube D × Cube R)) (hP : IsMatchingGraph P) (col : Cube D × Cube R → Bool)
    (hbip : ∀ u v, (boxHost D R).Adj u v → col u ≠ col v) (hcol : ∀ x, col (ψ x) = true ↔ IsEven x)
    (Int' : Finset (Cube D × Cube R)) (hInt : Int' ⊆ univ.filter fun q : Cube D × Cube R => q.1 ∉ F)
    (w : Cube D × Cube R → Cube D × Cube R → ℝ) (Nw ω : ℝ) (hsymm : ∀ u v, w u v = w v u)
    (hsupp : ∀ u v, w u v ≠ 0 → u.1 ∉ F ∧ v.1 ∉ F ∧ (boxHost D R).Adj u v)
    (hw1 : ∀ u v, u.1 ∉ F → v.1 ∉ F → (boxHost D R).Adj u v → 1 ≤ w u v) (hwω : ∀ u v, w u v ≤ 1 + ω)
    (hω : 0 ≤ ω) (hdeg : ∀ v : Cube D × Cube R, v.1 ∉ F → ∑ u, w v u = Nw) (Δm : ℕ)
    (hΔm : ∀ v, (univ.filter fun u => (boxHost D R).Adj v u).card ≤ Δm)
    {s₀ c₁ c₂ κ η ηr ηi : ℝ} (hs₀ : 0 ≤ s₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hNw : 1 + ω ≤ Nw)
    (hκ : ∀ s : ℝ, s₀ < s → (1 + 30 * sF / D) * (1 + (ω + c₁ + 2 * (1 + ω) * c₂ +
      2 * (1 + ω) * Δm * Int'.card / s)) + 1 / (2 * s) ≤ 1 + κ)
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 10)
    (hnoweak : ∀ (i : Fin N) (c : Bool),
      (((phaseSet i c).filter fun x => M.Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤ 99 / 100 * (2 ^ N / 4))
    (hnew : ∀ (i : Fin N) (c : Bool),
      (((phaseSet i c).filter fun x => P.Adj (ψ x) (ψ (flip i x)) ∧ ¬ M.Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤
        η * 2 ^ N)
    (hres : ((univ.filter fun q : Cube D × Cube R => q.1 ∈ F).card : ℝ) ≤ ηr * 2 ^ N)
    (hIc : (Int'.card : ℝ) ≤ ηi * 2 ^ N)
    (hnum : 2 * (25 * κ ^ ((1 : ℝ) / 4) + ηr + ηi) + c₂ + η < 1 / 400)
    (hshores : (univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
        col v = true).card =
      (univ.filter fun v : {q // q ∈ (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'} =>
        col v = false).card) :
    let Lv := (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'
    let H := (liveG (boxHost D R) P Lv).comap (Function.Embedding.subtype fun q => q ∈ Lv)
    ∀ S T : Finset {q // q ∈ Lv}, (∀ v ∈ S, col v = true) → (∀ v ∈ T, col v = false) →
      ∀ s : ℝ, s ≤ (S.card : ℝ) + T.card →
        s ≤ ((univ.filter fun v : {q // q ∈ Lv} => col v = true) \ S).card +
          ((univ.filter fun v : {q // q ∈ Lv} => col v = false) \ T).card →
        s₀ < s → -(c₁ / Nw * s) ≤ (S.card : ℝ) - T.card → c₂ * s ≤ eB H S T := by
  intro Lv H S T hS hT s hs1 hs2 hss hΔ
  set NR := univ.filter fun q : Cube D × Cube R => q.1 ∉ F
  set emb := Function.Embedding.subtype fun q => q ∈ Lv
  have hNw0 : 0 < Nw := by linarith
  have hLvG : ∀ u v, (liveG (boxHost D R) P Lv).Adj u v → u ∈ Lv ∧ v ∈ Lv := fun u v h => ⟨h.1, h.2.1⟩
  have hHbip : ∀ u v : {q // q ∈ Lv}, H.Adj u v → col u ≠ col v := fun u v h => hbip _ _ h.2.2.1
  set E := univ.filter fun v : {q // q ∈ Lv} => col v = true
  set O := univ.filter fun v : {q // q ∈ Lv} => col v = false
  -- generic application of `forward_cut` to a cut of live labels
  have core : ∀ (ψ' : cubeGraph N ≃g boxHost D R) (col' : Cube D × Cube R → Bool),
      (∀ u v, (boxHost D R).Adj u v → col' u ≠ col' v) → (∀ x, col' (ψ' x) = true ↔ IsEven x) →
      (∀ (i : Fin N) (c : Bool),
        (((phaseSet i c).filter fun x => M.Adj (ψ' x) (ψ' (flip i x))).card : ℝ) ≤ 99 / 100 * (2 ^ N / 4)) →
      (∀ (i : Fin N) (c : Bool),
        (((phaseSet i c).filter fun x => P.Adj (ψ' x) (ψ' (flip i x)) ∧ ¬ M.Adj (ψ' x) (ψ' (flip i x))).card : ℝ) ≤
          η * 2 ^ N) →
      ∀ S' T' : Finset {q // q ∈ Lv}, (∀ v ∈ S', col' v = true) → (∀ v ∈ T', col' v = false) →
        s ≤ (S'.card : ℝ) + T'.card →
        (S'.card : ℝ) + T'.card ≤ ((NR \ (S'.map emb ∪ T'.map emb)).card : ℝ) →
        (S.card : ℝ) - T.card = (S'.card : ℝ) - T'.card →
        c₂ * s ≤ eB H S' T' := by
    intro ψ' col' hbip' hcol' hnw' hne' S' T' hS' hT' hs' hNR' hΔ'
    have hST' : Disjoint S' T' := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := hS' v h1; rw [hT' v h2] at this; exact absurd this (by simp)
    have hmapST : Disjoint (S'.map emb) (T'.map emb) := by
      rw [Finset.disjoint_map]; exact hST'
    have hcardU : (((S'.map emb) ∪ (T'.map emb)).card : ℝ) = (S'.card : ℝ) + T'.card := by
      rw [card_union_of_disjoint hmapST, card_map, card_map]; push_cast; ring
    have hmem : ∀ v ∈ S'.map emb ∪ T'.map emb, v ∈ Lv := by
      intro v hv
      rcases mem_union.mp hv with h | h <;> obtain ⟨u, -, rfl⟩ := mem_map.mp h <;> exact u.2
    have hLvNR : ∀ v ∈ Lv, (v.1 ∉ F ∧ v ∉ Int') := fun v hv => by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hv
      exact ⟨(mem_filter.mp h1).2, h2⟩
    have hS0 : ∀ v ∈ S'.map emb, (v.1 ∉ F ∧ v ∉ Int') ∧ col' v = true := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := mem_map.mp hv; exact ⟨hLvNR _ u.2, hS' u hu⟩
    have hT0 : ∀ v ∈ T'.map emb, (v.1 ∉ F ∧ v ∉ Int') ∧ col' v = false := by
      intro v hv; obtain ⟨u, hu, rfl⟩ := mem_map.mp hv; exact ⟨hLvNR _ u.2, hT' u hu⟩
    have hspos : s₀ < (S'.card : ℝ) + T'.card := lt_of_lt_of_le hss hs'
    have hs1' : 1 ≤ (S'.map emb ∪ T'.map emb).card := by
      have : (0 : ℝ) < ((S'.map emb ∪ T'.map emb).card : ℝ) := by rw [hcardU]; linarith
      exact_mod_cast this
    have hNRs : (S'.map emb ∪ T'.map emb).card ≤ (NR \ (S'.map emb ∪ T'.map emb)).card := by
      have : (((S'.map emb ∪ T'.map emb).card : ℕ) : ℝ) ≤ ((NR \ (S'.map emb ∪ T'.map emb)).card : ℝ) := by
        rw [hcardU]; exact hNR'
      exact_mod_cast this
    have hΔ0 : -(c₁ * (((S'.map emb).card : ℝ) + (T'.map emb).card) / Nw) ≤
        ((S'.map emb).card : ℝ) - (T'.map emb).card := by
      rw [card_map, card_map, ← hΔ']
      have : c₁ / Nw * s ≤ c₁ * ((S'.card : ℝ) + T'.card) / Nw := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs' hc₁) hNw0.le
      linarith
    have hκ' := hκ (((S'.map emb ∪ T'.map emb).card : ℝ)) (by rw [hcardU]; exact hspos)
    have hfc := forward_cut hBB ψ' hN2 F hsF hD P M hP col' hbip' hcol' Int' hInt w Nw ω hsymm hsupp hw1 hwω
      hω hdeg Δm hΔm (S'.map emb) (T'.map emb) hS0 hT0 hs1' hNRs hc₁ hc₂ hNw hΔ0 hκ' hκ0 hκ1 hnw' hne'
      hres hIc hnum
    rw [← eB_subtype Lv _ hLvG S' T', card_map, card_map] at hfc
    have : c₂ * s ≤ c₂ * ((S'.card : ℝ) + T'.card) := mul_le_mul_of_nonneg_left hs' hc₂
    change c₂ * s ≤ (eB H S' T' : ℝ)
    linarith
  -- the two orientations
  have hSE : S ⊆ E := fun v hv => mem_filter.mpr ⟨mem_univ _, hS v hv⟩
  have hTO : T ⊆ O := fun v hv => mem_filter.mpr ⟨mem_univ _, hT v hv⟩
  have hEO' : E.card = O.card := by convert hshores
  have hEO : (E.card : ℝ) = O.card := by exact_mod_cast hEO'
  have hA : ((E \ S).card : ℝ) = E.card - S.card := by
    rw [card_sdiff_of_subset hSE, Nat.cast_sub (card_le_card hSE)]
  have hB : ((O \ T).card : ℝ) = O.card - T.card := by
    rw [card_sdiff_of_subset hTO, Nat.cast_sub (card_le_card hTO)]
  -- the complement of a cut inside `NR`
  have hcompl : ∀ (X Y : Finset {q // q ∈ Lv}), Disjoint X Y →
      ∀ Z : Finset {q // q ∈ Lv}, Disjoint Z (X ∪ Y) →
        (Z.card : ℝ) ≤ ((NR \ (X.map emb ∪ Y.map emb)).card : ℝ) := by
    intro X Y _ Z hZ
    have hsub : Z.map emb ⊆ NR \ (X.map emb ∪ Y.map emb) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp u.2).1, ?_⟩
      intro h
      rw [← map_union] at h
      obtain ⟨u', hu', he⟩ := mem_map.mp h
      rw [Subtype.ext he] at hu'
      exact Finset.disjoint_left.mp hZ hu hu'
    have := card_le_card hsub
    rw [card_map] at this
    exact_mod_cast this
  have hdisjEO : ∀ (X Y : Finset {q // q ∈ Lv}), X ⊆ E → Y ⊆ O → Disjoint X Y := by
    intro X Y hX hY
    rw [Finset.disjoint_left]; intro v h1 h2
    have a := (mem_filter.mp (hX h1)).2; have b := (mem_filter.mp (hY h2)).2
    rw [a] at b; exact absurd b (by simp)
  have hcardEO : ∀ (X Y : Finset {q // q ∈ Lv}), X ⊆ E → Y ⊆ O →
      ((X ∪ Y).card : ℝ) = X.card + Y.card := by
    intro X Y hX hY
    rw [card_union_of_disjoint (hdisjEO X Y hX hY)]; push_cast; ring
  by_cases horient : (S.card : ℝ) + T.card ≤ ((E \ S).card : ℝ) + (O \ T).card
  · -- `S ∪ T` is the smaller side
    apply core ψ col hbip hcol hnoweak hnew S T hS hT hs1 _ rfl
    have h := hcompl S T (hdisjEO S T hSE hTO) ((E \ S) ∪ (O \ T)) (by
      rw [Finset.disjoint_left]; intro v hv hv'
      rcases mem_union.mp hv with h | h <;> rcases mem_union.mp hv' with h' | h'
      · exact (mem_sdiff.mp h).2 h'
      · exact absurd (mem_filter.mp (hTO h')).2 (by rw [(mem_filter.mp (mem_sdiff.mp h).1).2]; simp)
      · exact absurd (mem_filter.mp (hSE h')).2 (by rw [(mem_filter.mp (mem_sdiff.mp h).1).2]; simp)
      · exact (mem_sdiff.mp h).2 h')
    rw [hcardEO _ _ sdiff_subset sdiff_subset] at h
    linarith
  · -- complement and exchange parities
    push Not at horient
    have hswap := eB_swap (fun v : {q // q ∈ Lv} => col v) H hHbip S T hS
    rw [← hswap]
    set ψ' : cubeGraph N ≃g boxHost D R := (flipIso ⟨0, by omega⟩).trans ψ
    have hψ' : ∀ x, ψ' x = ψ (flip ⟨0, by omega⟩ x) := fun x => rfl
    have hbip' : ∀ u v, (boxHost D R).Adj u v → (!col u) ≠ (!col v) := by
      intro u v h hc; exact hbip u v h (by simpa using hc)
    have hcol' : ∀ x, (!col (ψ' x)) = true ↔ IsEven x := by
      intro x
      rw [hψ', Bool.not_eq_true', ← Bool.not_eq_true, hcol, isEven_flip, not_not]
    have hnw' : ∀ (i : Fin N) (c : Bool),
        (((phaseSet i c).filter fun x => M.Adj (ψ' x) (ψ' (flip i x))).card : ℝ) ≤ 99 / 100 * (2 ^ N / 4) := by
      intro i c
      have := phase_card_flip (fun x => ψ x) (fun a b => M.Adj a b) (fun a b h => h.symm) i ⟨0, by omega⟩ c
      simp only [hψ']
      rw [this]; exact hnoweak _ _
    have hne' : ∀ (i : Fin N) (c : Bool),
        (((phaseSet i c).filter fun x => P.Adj (ψ' x) (ψ' (flip i x)) ∧ ¬ M.Adj (ψ' x) (ψ' (flip i x))).card : ℝ) ≤
          η * 2 ^ N := by
      intro i c
      have := phase_card_flip (fun x => ψ x) (fun a b => P.Adj a b ∧ ¬ M.Adj a b)
        (fun a b h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩) i ⟨0, by omega⟩ c
      beta_reduce at this
      simp only [hψ']
      refine le_trans (le_of_eq ?_) (hnew i (if i = ⟨0, by omega⟩ then c else !c))
      norm_cast
      convert this using 2 <;> (ext; simp only [mem_filter])
    have hS'' : ∀ v ∈ O \ T, (!col v) = true := fun v hv => by
      simp [(mem_filter.mp (mem_sdiff.mp hv).1).2]
    have hT'' : ∀ v ∈ E \ S, (!col v) = false := fun v hv => by
      simp [(mem_filter.mp (mem_sdiff.mp hv).1).2]
    apply core ψ' (fun q => !col q) hbip' hcol' hnw' hne' (O \ T) (E \ S) hS'' hT''
    · linarith
    · have h := hcompl (O \ T) (E \ S) (Finset.disjoint_left.mpr fun v h1 h2 => by
          have a := (mem_filter.mp (mem_sdiff.mp h1).1).2; have b := (mem_filter.mp (mem_sdiff.mp h2).1).2
          rw [a] at b; exact absurd b (by simp)) (S ∪ T) (by
          rw [Finset.disjoint_left]; intro v hv hv'
          rcases mem_union.mp hv with h | h <;> rcases mem_union.mp hv' with h' | h'
          · exact absurd (mem_filter.mp (mem_sdiff.mp h').1).2 (by rw [hS v h]; simp)
          · exact (mem_sdiff.mp h').2 h
          · exact (mem_sdiff.mp h').2 h
          · exact absurd (mem_filter.mp (mem_sdiff.mp h').1).2 (by rw [hT v h]; simp))
      rw [hcardEO _ _ hSE hTO] at h
      linarith
    · rw [hA, hB]; linarith

end X1362
