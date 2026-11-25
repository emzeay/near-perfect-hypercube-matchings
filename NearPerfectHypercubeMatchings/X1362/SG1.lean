import X1362.SurvE2
import X1362.SurvReady
import X1362.SRBox

/-!
# Survivor assembly, stage G1: local counts for the final assignment

`X1362-proof.md` l. 3129–3153. Counting facts used to feed `final_classes`
and the loss lemmas `loss_out`, `loss_in`, `loss_new`:
* cube neighbours of a label whose chart tag is erased: at most one more than
  the erased tag flips (`card_flip_tag_le`);
* transverse inactive neighbours: at most the erased tag flips
  (`card_adjT_inact_le`); a label has exactly `d` transverse neighbours
  (`card_adjT_eq`);
* reserve neighbours through `nbrS` (`card_flip_res_le`) and at most one
  partner (`card_flip_partner_le`);
* the rows and columns of the normalized weights `gn` have total at most
  `d · (gmax/β²)` (`sum_gn_row_le`, `sum_gn_col_le`);
* the fixed-row contribution into a target is at most the inactive
  neighbour count times `cf/(Nmin β)` (`sum_fixedRow_col_le`).
-/

namespace X1362

open Finset

variable {d : ℕ}

open Classical in
/-- Cube neighbours with erased tag: at most one more than the erased tag flips. -/
lemma card_flip_tag_le (j : Fin (d + 1)) (Om : Finset (Cube d)) (x : Cube (d + 1)) :
    (univ.filter fun k : Fin (d + 1) => (labEquiv j (flip k x)).2 ∈ Om).card ≤
      (univ.filter fun i : Fin d => flip i (labEquiv j x).2 ∈ Om).card + 1 := by
  have hsub : (univ.filter fun k : Fin (d + 1) => (labEquiv j (flip k x)).2 ∈ Om) ⊆
      insert j ((univ.filter fun i : Fin d => flip i (labEquiv j x).2 ∈ Om).image j.succAbove) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).2
    rcases Fin.eq_self_or_eq_succAbove j k with h | ⟨i, rfl⟩
    · exact mem_insert.mpr (Or.inl h)
    · refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩))
      rw [labEquiv_flip_succAbove] at hk'
      simpa using hk'
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

open Classical in
/-- Transverse inactive neighbours: at most the erased tag flips. -/
lemma card_adjT_inact_le (C : ErasedChart d) (x : Lab d) :
    (univ.filter fun y => adjT x y ∧ ¬ C.Act y).card ≤
      (univ.filter fun i : Fin d => flip i x.2 ∈ C.Om).card := by
  have hsub : (univ.filter fun y => adjT x y ∧ ¬ C.Act y) ⊆
      (univ.filter fun i : Fin d => flip i x.2 ∈ C.Om).image fun i => flipL (some i) x := by
    intro y hy
    obtain ⟨⟨i, rfl⟩, hna⟩ := (Finset.mem_filter.mp hy).2
    refine mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    have : ¬ (flipL (some i) x).2 ∉ C.Om := hna
    simpa using this
  exact (card_le_card hsub).trans card_image_le

open Classical in
/-- A label has exactly `d` transverse neighbours. -/
lemma card_adjT_eq (x : Lab d) : (univ.filter fun y => adjT x y).card = d := by
  have he : (univ.filter fun y => adjT x y) = (univ : Finset (Fin d)).image fun i => flipL (some i) x := by
    ext y; rw [Finset.mem_filter, mem_image]; simp only [mem_univ, true_and, adjT]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  rw [he, card_image_of_injective _ (fun a b h => by
    have := congrArg Prod.snd h
    exact flip_inj_index this), card_univ, Fintype.card_fin]

open Classical in
/-- Reserve cube neighbours through `nbrS`. -/
lemma card_flip_res_le {n : ℕ} (Ob : Finset (Fin n)) (F : Finset (Cube Ob.card)) (h : Cube n) :
    (univ.filter fun k : Fin n => (splitO Ob (flip k h)).1 ∈ F).card ≤
      ((nbrS h).filter fun c => (splitO Ob c).1 ∈ F).card := by
  apply card_le_card_of_injOn (fun k => flip k h)
  · intro k hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, cubeGraph_adj_iff_flip.mpr ⟨k, rfl⟩⟩,
      (Finset.mem_filter.mp hk).2⟩
  · intro a _ b _ hab; exact flip_inj_index hab

open Classical in
/-- At most one partner among the cube neighbours. -/
lemma card_flip_partner_le {n : ℕ} {P : SimpleGraph (Cube n)} (hP : IsMatchingGraph P) (h : Cube n) :
    (univ.filter fun k : Fin n => P.Adj h (flip k h)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  exact flip_inj_index (hP _ _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

/-- `gn` vanishes off the support of `g`. -/
lemma gn_eq_zero (W : C.PWit β pp) {g : Lab d → Lab d → ℝ} {x y : Lab d} (h : g x y = 0) :
    W.gn g x y = 0 := by
  unfold PWit.gn; rw [h, zero_div]

open Classical in
/-- **Row totals of the normalized weights.** -/
lemma sum_gn_row_le (W : C.PWit β pp) {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) {gmax : ℝ}
    (hgm : ∀ x y, g x y ≤ gmax) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsupp : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y) (hadj : ∀ x y, g x y ≠ 0 → adjT x y) (x : Lab d) :
    ∑ y, W.gn g x y ≤ d * (gmax / β ^ 2) := by
  have hs : ∑ y, W.gn g x y = ∑ y ∈ univ.filter (fun y => adjT x y), W.gn g x y := by
    rw [sum_filter_of_ne]
    intro y _ hy
    by_contra hn
    exact hy (gn_eq_zero W (by by_contra h'; exact hn (hadj x y h')))
  rw [hs]
  calc _ ≤ ∑ _y ∈ univ.filter (fun y => adjT x y), gmax / β ^ 2 :=
        sum_le_sum fun y _ => gn_le W hg0 hgm hβ0 hβ1 hsupp x y
    _ = d * (gmax / β ^ 2) := by rw [sum_const, card_adjT_eq, nsmul_eq_mul]

open Classical in
/-- **Column totals of the normalized weights.** -/
lemma sum_gn_col_le (W : C.PWit β pp) {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) {gmax : ℝ}
    (hgm : ∀ x y, g x y ≤ gmax) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hsupp : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y) (hadj : ∀ x y, g x y ≠ 0 → adjT x y) (y : Lab d) :
    ∑ x, W.gn g x y ≤ d * (gmax / β ^ 2) := by
  have hs : ∑ x, W.gn g x y = ∑ x ∈ univ.filter (fun x => adjT y x), W.gn g x y := by
    rw [sum_filter_of_ne]
    intro x _ hx
    by_contra hn
    apply hx (gn_eq_zero W (by
      by_contra h'
      obtain ⟨i, hi⟩ := hadj x y h'
      exact hn ⟨i, by rw [hi, flipL_flipL]⟩))
  rw [hs]
  calc _ ≤ ∑ _x ∈ univ.filter (fun x => adjT y x), gmax / β ^ 2 :=
        sum_le_sum fun x _ => gn_le W hg0 hgm hβ0 hβ1 hsupp x y
    _ = d * (gmax / β ^ 2) := by rw [sum_const, card_adjT_eq, nsmul_eq_mul]

open Classical in
/-- **The fixed-row contribution into a target.** -/
lemma sum_fixedRow_col_le (W : C.PWit β pp) (hβ0 : 0 < β) (hβ1 : β ≤ 1) {Z : Finset (Lab d)}
    {cf : ℝ} (hcf : 0 ≤ cf) {Nmin : ℝ} (hN0 : 0 < Nmin)
    (hN : ∀ x ∈ Z, ¬ C.Act x → (C.actN x).Nonempty → Nmin ≤ (C.actN x).card) {Γf : ℕ}
    (hfix : ∀ y, (univ.filter fun x => adjT y x ∧ ¬ C.Act x).card ≤ Γf) (y0 : Lab d) :
    ∑ x' ∈ Z.filter (fun x => ¬ C.Act x), fixedRow (C.actN x') W.nomb cf y0 ≤
      Γf * (cf / (Nmin * β)) := by
  have hs : ∑ x' ∈ Z.filter (fun x => ¬ C.Act x), fixedRow (C.actN x') W.nomb cf y0 =
      ∑ x' ∈ (Z.filter (fun x => ¬ C.Act x)).filter (fun x' => y0 ∈ C.actN x'),
        fixedRow (C.actN x') W.nomb cf y0 := by
    refine (sum_filter_of_ne fun x' _ hx => ?_).symm
    by_contra hn
    exact hx (by unfold fixedRow; simp only [hn, ↓reduceIte])
  rw [hs]
  have hterm : ∀ x' ∈ (Z.filter (fun x => ¬ C.Act x)).filter (fun x' => y0 ∈ C.actN x'),
      fixedRow (C.actN x') W.nomb cf y0 ≤ cf / (Nmin * β) := by
    intro x' hx'
    obtain ⟨hx1, hy⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hz, ha⟩ := Finset.mem_filter.mp hx1
    have hNc := hN x' hz ha ⟨y0, hy⟩
    have hby : β ≤ W.nomb y0 := nomb_ge W hβ1 ((Finset.mem_filter.mp hy).2.2)
    unfold fixedRow; simp only [hy, ↓reduceIte]
    apply div_le_div_of_nonneg_left hcf (by positivity)
    exact mul_le_mul hNc hby hβ0.le (by linarith)
  have hcard : ((Z.filter (fun x => ¬ C.Act x)).filter (fun x' => y0 ∈ C.actN x')).card ≤ Γf := by
    refine le_trans (card_le_card ?_) (hfix y0)
    intro x' hx'
    obtain ⟨hx1, hy⟩ := Finset.mem_filter.mp hx'
    obtain ⟨-, ha⟩ := Finset.mem_filter.mp hx1
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hy).2.1
    exact Finset.mem_filter.mpr ⟨mem_univ _, ⟨i, by rw [hi, flipL_flipL]⟩, ha⟩
  have h0 : 0 ≤ cf / (Nmin * β) := by positivity
  calc _ ≤ ∑ _x' ∈ (Z.filter (fun x => ¬ C.Act x)).filter (fun x' => y0 ∈ C.actN x'), cf / (Nmin * β) :=
        sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Γf * (cf / (Nmin * β)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h0

end ErasedChart

end X1362
