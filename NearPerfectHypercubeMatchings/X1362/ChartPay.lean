import X1362.SA1
import X1362.CubeCap
import X1362.ErasedChart

/-!
# The intact transverse chart pays

`X1362-proof.md` l. 3050–3058. On one slab, the capped capacity `gT` of a
set `S` of labels of one slab and parity, with no deleted targets, equals
the capped cube capacity `capT` of its tags (**`gT_eq_capT`**); `capT` is
invariant under a flip (`capT_image_flip`), so `intact_pays` applies to
either tag parity (**`chart_pays`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

/-- Transverse adjacency on the labels: a tag flip. -/
def adjT (x y : Lab d) : Prop := ∃ i, y = flipL (some i) x

open Classical in
lemma count_adjT {S : Finset (Lab d)} {s : Bool} (hS : ∀ x ∈ S, x.1 = s) (y : Lab d) :
    (S.filter fun x => adjT x y).card = if y.1 = s then degS (S.image Prod.snd) y.2 else 0 := by
  split_ifs with hy
  · unfold degS
    symm
    apply card_bij (fun i _ => ((s, flip i y.2) : Lab d))
    · intro i hi
      obtain ⟨x, hx, hxe⟩ := mem_image.mp (Finset.mem_filter.mp hi).2
      have hx1 := hS x hx
      have : x = (s, flip i y.2) := Prod.ext hx1 hxe
      refine Finset.mem_filter.mpr ⟨this ▸ hx, i, ?_⟩
      show y = ((s, flip i y.2).1, flip i (s, flip i y.2).2)
      exact Prod.ext hy (flip_flip i y.2).symm
    · intro i _ i' _ h
      have := congrArg Prod.snd h
      exact flip_inj_index this
    · intro x hx
      obtain ⟨hxS, i, hi⟩ := Finset.mem_filter.mp hx
      refine ⟨i, Finset.mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨x, hxS, ?_⟩⟩, ?_⟩
      · rw [hi]; simp [flip_flip]
      · rw [hi]; simp only [flipL_some, flip_flip]; exact Prod.ext (hS x hxS).symm rfl
  · apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro x hx ⟨i, hi⟩
    apply hy; rw [hi]; exact hS x hx

open Classical in
/-- **The intact chart capacity is the cube capacity of the tags.** -/
theorem gT_eq_capT {S : Finset (Lab d)} {s : Bool} (hS : ∀ x ∈ S, x.1 = s) {κ u : ℝ} (hu : 0 ≤ u) :
    gT (adjT (d := d)) κ u ∅ S = capT κ u (S.image Prod.snd) := by
  unfold gT capT
  rw [compl_empty]
  simp only [count_adjT hS]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_bool]
  cases s
  · simp [min_eq_right hu]
  · simp [min_eq_right hu]

open Classical in
lemma capT_image_flip (i0 : Fin d) (T : Finset (Cube d)) (κ u : ℝ) :
    capT κ u (T.image (flip i0)) = capT κ u T := by
  unfold capT
  have hdeg : ∀ y, degS (T.image (flip i0)) y = degS T (flip i0 y) := by
    intro y; unfold degS
    congr 1; ext i
    simp only [Finset.mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨z, hz, he⟩
      have : z = flip i (flip i0 y) := by
        rw [flip_comm', ← he, flip_flip]
      exact this ▸ hz
    · intro h; exact ⟨flip i (flip i0 y), h, by rw [flip_comm', flip_flip]⟩
  simp only [hdeg]
  exact Fintype.sum_equiv (flipEquiv i0) _ _ (fun y => rfl)

open Classical in
/-- **The intact chart pays.** -/
theorem chart_pays (hd : 1 ≤ d) {S : Finset (Lab d)} {s : Bool} {p : ZMod 2}
    (hS : ∀ x ∈ S, x.1 = s ∧ lpar x = p) {κ u dem γ : ℝ} (hκ : 0 < κ) (hu : 0 < u) (hdem : 0 ≤ dem)
    (hlog : Real.logb 2 (S.card * (1 + dem / u)) ≤ d - γ)
    (hnum : dem ≤ κ * (d - (1 + dem / u) * (d - γ) / 2)) :
    dem * S.card ≤ gT (adjT (d := d)) κ u ∅ S := by
  rw [gT_eq_capT (fun x hx => (hS x hx).1) hu.le]
  have hinj : Set.InjOn Prod.snd (S : Set (Lab d)) := by
    intro x hx y hy h
    exact Prod.ext (((hS x hx).1).trans ((hS y hy).1).symm) h
  have hcard : (S.image Prod.snd).card = S.card := card_image_of_injOn hinj
  -- all tags have the same parity
  have htp : ∀ x ∈ S, parity x.2 = p - (if s then 1 else 0) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hS x hx
    unfold lpar at h2; rw [h1] at h2; rw [← h2]; ring
  by_cases he : p - (if s then 1 else 0) = 0
  · have hev : ∀ t ∈ S.image Prod.snd, IsEven t := by
      intro t ht; obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      show parity x.2 = 0; rw [htp x hx, he]
    have := intact_pays hev hκ hu hdem (by rw [hcard]; exact hlog) hnum
    rwa [hcard] at this
  · set i0 : Fin d := ⟨0, hd⟩
    have hev : ∀ t ∈ (S.image Prod.snd).image (flip i0), IsEven t := by
      intro t ht
      obtain ⟨t', ht', rfl⟩ := mem_image.mp ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht'
      show parity (flip i0 x.2) = 0
      rw [parity_flip, htp x hx]
      have : ∀ z : ZMod 2, z ≠ 0 → z + 1 = 0 := by decide
      exact this _ he
    have hc2 : ((S.image Prod.snd).image (flip i0)).card = S.card := by
      rw [card_image_of_injective _ (flip_injective i0), hcard]
    have := intact_pays hev hκ hu hdem (by rw [hc2]; exact hlog) hnum
    rwa [hc2, capT_image_flip] at this

end X1362
