import X1362.FinishSelect

/-!
# Directed finish: the requests and their simultaneous choice

Crossing requests come from the planned counts `c` on kept interfaces of the
surviving rows. Repair requests are `Rep` free inner rungs for every phase
of every unmarked axis of every surviving row. `choose_finish` selects
tags for all of them at once, with endpoints separated by more than `ρ`
in each row and no `P`-pair among different requests (`select_requests`).
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- Crossing request indices. -/
abbrev CrIdx (U : Finset (Cube d)) (c : ReqCntG (SurvRow U) m) :=
  Σ p : SurvRow U × SurvRow U × Cube m, Fin (c p.1 p.2.1 p.2.2)

/-- Repair request indices. -/
abbrev RpIdx (U : Finset (Cube d)) (m : ℕ) (mk : Cube d → Option (Fin m)) (Rep : ℕ) :=
  {q : SurvRow U × Fin m × Bool × Fin Rep // mk q.1.1 ≠ some q.2.1}

/-- All requests. -/
abbrev FRq (U : Finset (Cube d)) (c : ReqCntG (SurvRow U) m) (mk : Cube d → Option (Fin m)) (Rep : ℕ) :=
  CrIdx U c ⊕ RpIdx U m mk Rep

variable {U : Finset (Cube d)} {c : ReqCntG (SurvRow U) m} {mk : Cube d → Option (Fin m)} {Rep : ℕ}

/-- The endpoints of a request at a tag. -/
def fends : FRq U c mk Rep → Cube m → Finset (Cube d × Cube m)
  | Sum.inl r, w => {(r.1.1.1, w), (r.1.2.1.1, w)}
  | Sum.inr q, w => {(q.1.1.1, w), (q.1.1.1, flip q.1.2.1 w)}

/-- The rows of a request. -/
def frows : FRq U c mk Rep → Finset (Cube d)
  | Sum.inl r => {r.1.1.1, r.1.2.1.1}
  | Sum.inr q => {q.1.1.1}

/-- The candidates of a request. -/
noncomputable def fcand (P : SimpleGraph (Cube d × Cube m)) (A : Cube d → Finset (Cube m)) :
    FRq U c mk Rep → Finset (Cube m)
  | Sum.inl r => crossCand P mk A r.1.1.1 r.1.2.1.1 r.1.2.2
  | Sum.inr q => repCand P A q.1.1.1 q.1.2.1 q.1.2.2.1

lemma fends_card (r : FRq U c mk Rep) (w : Cube m) : (fends r w).card ≤ 2 := by
  cases r <;> exact card_le_two

lemma fends_rows (r : FRq U c mk Rep) (w : Cube m) : ∀ p ∈ fends r w, p.1 ∈ frows r := by
  intro p hp
  cases r with
  | inl r =>
    simp only [fends, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [frows]
  | inr q =>
    simp only [fends, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> simp [frows]

open Classical in
lemma card_crossTouch_le (x : SurvRow U) :
    (univ.filter fun r : CrIdx U c => r.1.1 = x ∨ r.1.2.1 = x).card ≤ loadG c x := by
  classical
  have h1 : (univ.filter fun r : CrIdx U c => r.1.1 = x ∨ r.1.2.1 = x).card =
      ∑ r : CrIdx U c, (if r.1.1 = x ∨ r.1.2.1 = x then 1 else 0) := by
    rw [card_eq_sum_ones, sum_filter]
  rw [h1, Fintype.sum_sigma]
  have hc : ∀ p : SurvRow U × SurvRow U × Cube m, ∑ _y : Fin (c p.1 p.2.1 p.2.2),
      (if p.1 = x ∨ p.2.1 = x then 1 else 0) = c p.1 p.2.1 p.2.2 * (if p.1 = x ∨ p.2.1 = x then 1 else 0) := by
    intro p; rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [sum_congr rfl fun p _ => hc p]
  have h2 : ∀ p : SurvRow U × SurvRow U × Cube m, c p.1 p.2.1 p.2.2 * (if p.1 = x ∨ p.2.1 = x then 1 else 0) ≤
      (if p.1 = x then c p.1 p.2.1 p.2.2 else 0) + (if p.2.1 = x then c p.1 p.2.1 p.2.2 else 0) := by
    intro p; split_ifs <;> simp_all
  refine (sum_le_sum fun p _ => h2 p).trans (le_of_eq ?_)
  rw [sum_add_distrib]
  have e1 : ∑ p : SurvRow U × SurvRow U × Cube m, (if p.1 = x then c p.1 p.2.1 p.2.2 else 0) =
      ∑ y, ∑ t, c x y t := by
    rw [Fintype.sum_prod_type]; simp only
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (by simp)]
    simp [Fintype.sum_prod_type]
  have e2 : ∑ p : SurvRow U × SurvRow U × Cube m, (if p.2.1 = x then c p.1 p.2.1 p.2.2 else 0) =
      ∑ y, ∑ t, c y x t := by
    rw [Fintype.sum_prod_type]; simp only
    apply sum_congr rfl; intro y _
    rw [Fintype.sum_prod_type]; simp only
    rw [Finset.sum_eq_single x (fun a _ ha => by simp [ha]) (by simp)]
    simp
  rw [e1, e2]; unfold loadG
  rw [← sum_add_distrib]; apply sum_congr rfl; intro y _; rw [sum_add_distrib]

open Classical in
/-- **Choosing all crossing and repair tags.** -/
theorem choose_finish (hHax : HaxellIT) (hm : 4 ≤ m) (hRep : 1 ≤ Rep) (P : SimpleGraph (Cube d × Cube m))
    (hP : IsMatchingGraph P) (A : Cube d → Finset (Cube m)) (hA : ∀ x, x ∉ U → (A x).card ≤ 2)
    (hmk : ∀ x, mk x = markAxis15 (P.comap (rowEmb x)))
    (hkept : ∀ x y t, 0 < c x y t → (keptG U (blockG P mk)).Adj x y) (L : ℕ)
    (hload : ∀ x, loadG c x ≤ L) (ρ : ℕ)
    (hroom : 64 * (16 * (L + 2 * m * Rep) * (hball (fun _ : Fin m => false) ρ).card + 4) ≤ 2 ^ m) :
    ∃ f : FRq U c mk Rep → Cube m, (∀ r, f r ∈ fcand P A r) ∧
      ∀ r r', r ≠ r' → ¬ conflict P ρ fends (r, f r) (r', f r') := by
  classical
  set V := (hball (fun _ : Fin m => false) ρ).card
  set Λ := L + 2 * m * Rep
  apply select_requests hHax P hP ρ fends frows (fcand P A) Λ V fends_card fends_rows
  · -- rows meet few requests
    intro x
    have hsub : (univ.filter fun r : FRq U c mk Rep => x ∈ frows r) ⊆
        ((univ.filter fun r : CrIdx U c => r.1.1.1 = x ∨ r.1.2.1.1 = x).map Function.Embedding.inl) ∪
        ((univ.filter fun q : RpIdx U m mk Rep => q.1.1.1 = x).map Function.Embedding.inr) := by
      intro r hr
      have hr' := (mem_filter.mp hr).2
      cases r with
      | inl r =>
        simp only [frows, mem_insert, mem_singleton] at hr'
        exact mem_union_left _ (mem_map.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, hr'.imp Eq.symm Eq.symm⟩, rfl⟩)
      | inr q =>
        simp only [frows, mem_singleton] at hr'
        exact mem_union_right _ (mem_map.mpr ⟨q, mem_filter.mpr ⟨mem_univ _, hr'.symm⟩, rfl⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [card_map, card_map]
    have h1 : (univ.filter fun r : CrIdx U c => r.1.1.1 = x ∨ r.1.2.1.1 = x).card ≤ L := by
      by_cases hx : x ∈ U
      · have : (univ.filter fun r : CrIdx U c => r.1.1.1 = x ∨ r.1.2.1.1 = x) = ∅ := by
          ext r
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_or]
          exact ⟨fun h => r.1.1.2 (by rw [h]; exact hx), fun h => r.1.2.1.2 (by rw [h]; exact hx)⟩
        rw [this]; simp
      · have e : (univ.filter fun r : CrIdx U c => r.1.1.1 = x ∨ r.1.2.1.1 = x) =
            univ.filter fun r : CrIdx U c => r.1.1 = ⟨x, hx⟩ ∨ r.1.2.1 = ⟨x, hx⟩ := by
          ext r; simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff]
        rw [e]; exact (card_crossTouch_le _).trans (hload _)
    have h2 : (univ.filter fun q : RpIdx U m mk Rep => q.1.1.1 = x).card ≤ 2 * m * Rep := by
      calc _ ≤ (univ : Finset (Fin m × Bool × Fin Rep)).card := by
            apply card_le_card_of_injOn (fun q => q.1.2)
            · intro _ _; exact mem_coe.mpr (mem_univ _)
            · intro a ha b hb h
              have ha' := (mem_filter.mp (mem_coe.mp ha)).2
              have hb' := (mem_filter.mp (mem_coe.mp hb)).2
              apply Subtype.ext; apply Prod.ext (Subtype.ext (ha'.trans hb'.symm)) h
        _ = 2 * m * Rep := by
            rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
              Fintype.card_fin]; ring
    omega
  · -- the ball counts
    intro r q
    have hb : (hball q.2 ρ).card = V := card_hball q.2 ρ
    cases r with
    | inl r =>
      have hsub : (univ.filter fun w' => ∃ p' ∈ fends (Sum.inl r : FRq U c mk Rep) w', p'.1 = q.1 ∧
          hammingDist p'.2 q.2 ≤ ρ) ⊆ hball q.2 ρ := by
        intro w hw
        obtain ⟨p', hp', -, hd⟩ := (mem_filter.mp hw).2
        simp only [fends, mem_insert, mem_singleton] at hp'
        unfold hball
        rcases hp' with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, hd⟩
      have := card_le_card hsub; omega
    | inr r =>
      have hsub : (univ.filter fun w' => ∃ p' ∈ fends (Sum.inr r : FRq U c mk Rep) w', p'.1 = q.1 ∧
          hammingDist p'.2 q.2 ≤ ρ) ⊆ hball q.2 ρ ∪ (hball q.2 ρ).image (flip r.1.2.1) := by
        intro w hw
        obtain ⟨p', hp', -, hd⟩ := (mem_filter.mp hw).2
        simp only [fends, mem_insert, mem_singleton] at hp'
        unfold hball
        rcases hp' with rfl | rfl
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hd⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hd⟩, flip_flip _ _⟩)
      have h1 := card_le_card hsub
      have h2 := card_union_le (hball q.2 ρ) ((hball q.2 ρ).image (flip r.1.2.1))
      have h3 := card_image_le (s := hball q.2 ρ) (f := flip r.1.2.1)
      omega
  · -- candidates are plentiful
    intro r
    cases r with
    | inl r =>
      have hpos : 0 < c r.1.1 r.1.2.1 r.1.2.2 := by have := r.2.isLt; omega
      obtain ⟨hadj, hnb⟩ := hkept _ _ _ hpos
      have hnb' : ¬ blockedArc P mk r.1.1.1 r.1.2.1.1 := fun h => hnb ⟨hadj, Or.inl h⟩
      have := card_cross_cand hm P mk A r.1.2.2 hnb' (hA _ r.1.1.2) (hA _ r.1.2.1.2)
      have h16 : 2 ^ m = 16 * 2 ^ (m - 4) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
      show 2 * (8 * Λ * V) ≤ (crossCand P mk A r.1.1.1 r.1.2.1.1 r.1.2.2).card
      nlinarith
    | inr q =>
      have hi : markAxis15 (P.comap (rowEmb q.1.1.1)) ≠ some q.1.2.1 := by rw [← hmk]; exact q.2
      have := card_repair_cand (by omega) hP A hi q.1.2.2.1 (hA _ q.1.1.2)
      show 2 * (8 * Λ * V) ≤ (repCand P A q.1.1.1 q.1.2.1 q.1.2.2.1).card
      nlinarith
  · -- the degree bound is positive
    have hV1 : 1 ≤ V := card_pos.mpr ⟨fun _ => false, by simp [hball]⟩
    have hΛ1 : 1 ≤ Λ := by simp only [Λ]; nlinarith
    nlinarith

end X1362
