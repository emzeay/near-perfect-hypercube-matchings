import X1362.NA1
import X1362.NA2
import X1362.T13Wit
import X1362.CubeCap

/-!
# Nominal assignments, III: the outward assignment through the active transverse cube

`X1362-proof.md` l. 2979–3006 ("Nominal assignments and the set that needs
random tests", first paragraph). For an erased chart `C`, a witness
`W : C.PWit β pp` with nominal exposure `b_v = deg_f(v)` (**`PWit.nomb`**),
a slab `s`, a source parity `p` and a source set `Z` of active labels of
parity `p` in slab `s` with `log₂(3|Z|) ≤ d - δd/2`, there is an outward
assignment `g` along active transverse arcs from `Z` with per-arc capacity
`8/d`, source sums `(1+16e) b_x` and target loads `≤ (1-16e) b_y`
(**`nominal_assign`**). Both source parities are handled uniformly via the
symmetrized diffuse weight **`PWit.F`**.

Constants: `0 ≤ e ≤ 1/32`, `0 ≤ β ≤ 1`, `0 < δ ≤ 1`, `0 ≤ ξ ≤ δ/8`,
`2560 e ≤ βδ`, `ρ(v) ≤ ξd` at active labels, `C₀ = 8`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

/-- Active transverse adjacency (symmetric). -/
def TAdj (C : ErasedChart d) (x y : Lab d) : Prop := C.Act x ∧ C.Act y ∧ ∃ i, y = flipL (some i) x

lemma TAdj.symm {x y : Lab d} (h : C.TAdj x y) : C.TAdj y x := by
  obtain ⟨hx, hy, i, rfl⟩ := h
  exact ⟨hy, hx, i, (flipL_flipL _ _).symm⟩

lemma tarc_tadj {x y : Lab d} (h : C.TArc x y) : C.TAdj x y := ⟨h.1, h.2.1, h.2.2.2⟩

lemma zmod2_ne {a : ZMod 2} (h : a ≠ 0) : a + 1 = 0 := by
  revert a; decide

/-- The nominal exposure `b_v = deg_f(v)`. -/
noncomputable def PWit.nomb (W : C.PWit β pp) (v : Lab d) : ℝ :=
  if lpar v = 0 then ∑ y, W.f v y else ∑ x, W.f x v

/-- The diffuse weight, symmetrized. -/
noncomputable def PWit.F (W : C.PWit β pp) (x y : Lab d) : ℝ := if lpar x = 0 then W.f x y else W.f y x

variable (W : C.PWit β pp)

lemma PWit.nomb_eq (v : Lab d) : W.nomb v = ∑ y, W.F v y := by
  unfold PWit.nomb PWit.F
  by_cases h : lpar v = 0
  · simp only [h, if_true]
  · simp only [h, if_false]

lemma PWit.f_zero_of {x y : Lab d} (h : ¬ C.TArc x y) : W.f x y = 0 := by
  by_contra h'; exact h (W.f_supp x y h')

lemma PWit.F_symm (x y : Lab d) : W.F x y = W.F y x := by
  unfold PWit.F
  by_cases hx : lpar x = 0 <;> by_cases hy : lpar y = 0
  · simp only [hx, hy, if_true]
    have z1 : W.f x y = 0 := W.f_zero_of fun h => by
      obtain ⟨-, -, -, i, hi⟩ := h
      have := lpar_one_of_tnbr hx hi; rw [hy] at this; exact one_ne_zero' this.symm
    have z2 : W.f y x = 0 := W.f_zero_of fun h => by
      obtain ⟨-, -, -, i, hi⟩ := h
      have := lpar_one_of_tnbr hy hi; rw [hx] at this; exact one_ne_zero' this.symm
    rw [z1, z2]
  · simp only [hx, hy, if_true, if_false]
  · simp only [hx, hy, if_true, if_false]
  · simp only [hx, hy, if_false]
    rw [W.f_zero_of fun h => hy h.2.2.1, W.f_zero_of fun h => hx h.2.2.1]

lemma PWit.f_nonneg (hd : 0 < d) (hβ : 0 ≤ β) (x y : Lab d) : 0 ≤ W.f x y := by
  by_cases h : C.TArc x y
  · exact le_trans (by positivity) (W.f_lo x y h)
  · rw [W.f_zero_of h]

lemma PWit.F_nonneg (hd : 0 < d) (hβ : 0 ≤ β) (x y : Lab d) : 0 ≤ W.F x y := by
  unfold PWit.F; split_ifs <;> exact W.f_nonneg hd hβ _ _

lemma PWit.F_supp {x y : Lab d} (h : W.F x y ≠ 0) : C.TAdj x y := by
  unfold PWit.F at h
  split_ifs at h
  · exact tarc_tadj (W.f_supp x y h)
  · exact (tarc_tadj (W.f_supp y x h)).symm

lemma tarc_of_tadj {x y : Lab d} (h : C.TAdj x y) :
    (lpar x = 0 → C.TArc x y) ∧ (lpar x ≠ 0 → C.TArc y x) := by
  obtain ⟨hx, hy, i, hi⟩ := h
  refine ⟨fun h0 => ⟨hx, hy, h0, i, hi⟩, fun h0 => ⟨hy, hx, ?_, i, by rw [hi, flipL_flipL]⟩⟩
  rw [hi, lpar_flipL]; exact zmod2_ne h0

open Classical in
lemma PWit.F_le (hd : 0 < d) (hβ : 0 ≤ β) (x y : Lab d) :
    W.F x y ≤ (4 + β) / d * (if C.TAdj x y then 1 else 0) := by
  by_cases h : C.TAdj x y
  · rw [if_pos h, mul_one]
    have ht := tarc_of_tadj h
    unfold PWit.F
    split_ifs with h0
    · exact W.f_hi x y (ht.1 h0)
    · exact W.f_hi y x (ht.2 h0)
  · rw [if_neg h, mul_zero]
    by_contra h'
    exact h (W.F_supp (by intro h0; rw [h0] at h'; exact h' le_rfl))

open Classical in
lemma PWit.F_ge (hd : 0 < d) (hβ : 0 ≤ β) (x y : Lab d) :
    β / d * (if C.TAdj x y then 1 else 0) ≤ W.F x y := by
  by_cases h : C.TAdj x y
  · rw [if_pos h, mul_one]
    have ht := tarc_of_tadj h
    unfold PWit.F
    split_ifs with h0
    · exact W.f_lo x y (ht.1 h0)
    · exact W.f_lo y x (ht.2 h0)
  · rw [if_neg h, mul_zero]; exact W.F_nonneg hd hβ x y

open Classical in
lemma row_tadj {x : Lab d} (hx : C.Act x) :
    ∑ y, (if C.TAdj x y then (1 : ℝ) else 0) = d - C.rho x := by
  have : ∀ y, (if C.TAdj x y then (1 : ℝ) else 0) =
      if ∃ i, y = flipL (some i) x then (if C.Act y then 1 else 0) else 0 := by
    intro y
    by_cases h1 : ∃ i, y = flipL (some i) x
    · by_cases h2 : C.Act y
      · rw [if_pos ⟨hx, h2, h1⟩, if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 h.2.1), if_pos h1, if_neg h2]
    · rw [if_neg (fun h => h1 h.2.2), if_neg h1]
  simp only [this]
  rw [sum_tnbr x (fun y => if C.Act y then (1 : ℝ) else 0), C.card_act_tnbr, one_mul]

open Classical in
lemma col_tadj {y : Lab d} (hy : C.Act y) :
    ∑ x, (if C.TAdj x y then (1 : ℝ) else 0) = d - C.rho y := by
  rw [← row_tadj hy]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : C.TAdj x y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

open Classical in
/-- Transverse arcs into `y` from `S` are at most the tag degree of `y.2` into the tags of `S`. -/
lemma col_le_degS (S : Finset (Lab d)) (y : Lab d) :
    ∑ x ∈ S, (if C.TAdj x y then (1 : ℝ) else 0) ≤ (degS (S.image Prod.snd) y.2 : ℝ) := by
  have h1 : ∑ x ∈ S, (if C.TAdj x y then (1 : ℝ) else 0) ≤
      ∑ x, (if ∃ i, x = flipL (some i) y then (if x ∈ S then (1 : ℝ) else 0) else 0) := by
    rw [← sum_filter_add_sum_filter_not univ (fun x => x ∈ S)]
    have : ∑ x ∈ S, (if C.TAdj x y then (1 : ℝ) else 0) =
        ∑ x ∈ univ.filter (fun x => x ∈ S), (if C.TAdj x y then (1 : ℝ) else 0) := by
      congr 1; ext; simp
    rw [this]
    have h0 : 0 ≤ ∑ x ∈ univ.filter (fun x => x ∉ S),
        (if ∃ i, x = flipL (some i) y then (if x ∈ S then (1 : ℝ) else 0) else 0) :=
      sum_nonneg fun x _ => by split_ifs <;> norm_num
    refine le_add_of_le_of_nonneg (sum_le_sum fun x hx => ?_) h0
    have hxS : x ∈ S := (Finset.mem_filter.mp hx).2
    by_cases h : C.TAdj x y
    · obtain ⟨-, -, i, hi⟩ := h.symm
      rw [if_pos h, if_pos ⟨i, hi⟩, if_pos hxS]
    · rw [if_neg h]; split_ifs <;> norm_num
  refine h1.trans ?_
  rw [sum_tnbr y (fun x => if x ∈ S then (1 : ℝ) else 0)]
  unfold degS
  rw [card_filter]; push_cast
  refine sum_le_sum fun i _ => ?_
  by_cases h : flipL (some i) y ∈ S
  · rw [if_pos h, if_pos]
    exact mem_image_of_mem Prod.snd h
  · rw [if_neg h]; split_ifs <;> norm_num

open Classical in
/-- The indicator of active transverse adjacency. -/
noncomputable def tind (C : ErasedChart d) (x y : Lab d) : ℝ := if C.TAdj x y then 1 else 0

lemma tind_nonneg (x y : Lab d) : 0 ≤ C.tind x y := by unfold tind; split_ifs <;> norm_num

/-- **The cube edge bound for a small cut.** -/
lemma na_cube {δ : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (s : Bool) (p : ZMod 2)
    (S Y Z : Finset (Lab d)) (hSZ : S ⊆ Z) (hS : ∀ x ∈ S, x.1 = s ∧ lpar x = p)
    (hY : ∀ y ∈ Y, y.1 = s ∧ lpar y = p + 1) (hlog : logb 2 (3 * Z.card) ≤ d - δ * d / 2)
    (hYS : (Y.card : ℝ) < 2 * S.card) :
    2 * ∑ x ∈ S, ∑ y ∈ Y, C.tind x y ≤ (d - δ * d / 2) * (S.card + Y.card) := by
  classical
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hinjS : Set.InjOn Prod.snd (S : Set (Lab d)) := fun a ha b hb hab =>
    Prod.ext ((hS a ha).1.trans (hS b hb).1.symm) hab
  have hinjY : Set.InjOn Prod.snd (Y : Set (Lab d)) := fun a ha b hb hab =>
    Prod.ext ((hY a ha).1.trans (hY b hb).1.symm) hab
  have hcS : (S.image Prod.snd).card = S.card := card_image_of_injOn hinjS
  have hcY : (Y.image Prod.snd).card = Y.card := card_image_of_injOn hinjY
  have hdisj : Disjoint (S.image Prod.snd) (Y.image Prod.snd) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp ht'
    have hxy' : y = x := Prod.ext ((hY y hy).1.trans (hS x hx).1.symm) hxy
    have h1 := (hY y hy).2
    rw [hxy', (hS x hx).2] at h1
    exact one_ne_zero' (by linear_combination -h1)
  have hE1 : ∑ x ∈ S, ∑ y ∈ Y, C.tind x y ≤ ∑ y ∈ Y.image Prod.snd, (degS (S.image Prod.snd) y : ℝ) := by
    rw [sum_comm, sum_image hinjY]
    exact sum_le_sum fun y _ => col_le_degS S y
  have hE2 := two_edges_le (S.image Prod.snd) (Y.image Prod.snd) hdisj
  set U := S.image Prod.snd ∪ Y.image Prod.snd with hUdef
  have hU : (U.card : ℝ) ≤ S.card + Y.card := by
    rw [← hcS, ← hcY]; exact_mod_cast card_union_le _ _
  have hL0 : 0 ≤ (d : ℝ) - δ * d / 2 := by nlinarith
  have hSY0 : (0 : ℝ) ≤ S.card + Y.card := by positivity
  have hID : (inDeg U : ℝ) ≤ (d - δ * d / 2) * (S.card + Y.card) := by
    have hlg := inDeg_log_le d U
    have hlog2 : 0 < log 2 := log_pos (by norm_num)
    rcases Nat.eq_zero_or_pos U.card with h0' | hpos
    · rw [h0'] at hlg
      simp only [Nat.cast_zero, Real.log_zero, mul_zero] at hlg
      have hI : (inDeg U : ℝ) ≤ 0 := by
        by_contra hc; push Not at hc; have := mul_pos hc hlog2; linarith
      exact hI.trans (mul_nonneg hL0 hSY0)
    · have hUp : (0 : ℝ) < U.card := by exact_mod_cast hpos
      have hSZc : (S.card : ℝ) ≤ Z.card := by exact_mod_cast card_le_card hSZ
      have hU3 : (U.card : ℝ) ≤ 3 * Z.card := by linarith
      have hlogU : logb 2 U.card ≤ d - δ * d / 2 :=
        (logb_le_logb_of_le (by norm_num) hUp hU3).trans hlog
      have h3 : (inDeg U : ℝ) ≤ U.card * logb 2 U.card := by
        rw [logb, mul_div_assoc', le_div_iff₀ hlog2]; exact hlg
      calc (inDeg U : ℝ) ≤ U.card * logb 2 U.card := h3
        _ ≤ U.card * (d - δ * d / 2) := mul_le_mul_of_nonneg_left hlogU hUp.le
        _ ≤ (S.card + Y.card) * (d - δ * d / 2) := mul_le_mul_of_nonneg_right hU hL0
        _ = (d - δ * d / 2) * (S.card + Y.card) := mul_comm _ _
  linarith

open Classical in
/-- **The cut inequality** for a source subset `S ⊆ Z` and a target set `Y`. -/
lemma na_cut (W : C.PWit β pp) {e δ ξ : ℝ} (hd : 0 < d) (he : 0 ≤ e) (he1 : e ≤ 1 / 32)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 ≤ ξ) (hξδ : ξ ≤ δ / 8)
    (heβ : 2560 * e ≤ β * δ) (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ ξ * d)
    (s : Bool) (p : ZMod 2) (Z : Finset (Lab d)) (hZ : ∀ x ∈ Z, C.Act x ∧ x.1 = s ∧ lpar x = p)
    (hlog : logb 2 (3 * Z.card) ≤ d - δ * d / 2) (S Y : Finset (Lab d)) (hSZ : S ⊆ Z)
    (hY : ∀ y ∈ Y, C.Act y ∧ y.1 = s ∧ lpar y = p + 1) :
    (1 + 16 * e) * ∑ x ∈ S, W.nomb x ≤
      (1 - 16 * e) * ∑ y ∈ Y, W.nomb y + 8 / d * ∑ x ∈ S, ∑ y ∈ Yᶜ, C.tind x y := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨P, hPd⟩ : ∃ P, P = ∑ x ∈ S, ∑ y ∈ Y, W.F x y := ⟨_, rfl⟩
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = ∑ x ∈ S, ∑ y ∈ Yᶜ, W.F x y := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = ∑ y ∈ Y, ∑ x ∈ Sᶜ, W.F x y := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = ∑ x ∈ S, ∑ y ∈ Y, C.tind x y := ⟨_, rfl⟩
  obtain ⟨Q', hQ'd⟩ : ∃ Q', Q' = ∑ x ∈ S, ∑ y ∈ Yᶜ, C.tind x y := ⟨_, rfl⟩
  obtain ⟨R', hR'd⟩ : ∃ R', R' = ∑ y ∈ Y, ∑ x ∈ Sᶜ, C.tind x y := ⟨_, rfl⟩
  have hbS : ∑ x ∈ S, W.nomb x = P + Q := by
    rw [hPd, hQd, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by rw [W.nomb_eq, sum_add_sum_compl]
  have hbY : ∑ y ∈ Y, W.nomb y = P + R := by
    have : P = ∑ y ∈ Y, ∑ x ∈ S, W.F x y := by rw [hPd]; exact sum_comm
    rw [this, hRd, ← sum_add_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [W.nomb_eq, sum_add_sum_compl]
    exact sum_congr rfl fun x _ => W.F_symm y x
  rw [hbS, hbY, ← hQ'd]
  have hP : P ≤ (4 + β) / d * E := by
    rw [hPd, hEd, mul_sum]
    exact sum_le_sum fun x _ => by rw [mul_sum]; exact sum_le_sum fun y _ => W.F_le hd hβ0 x y
  have hQ : Q ≤ (4 + β) / d * Q' := by
    rw [hQd, hQ'd, mul_sum]
    exact sum_le_sum fun x _ => by rw [mul_sum]; exact sum_le_sum fun y _ => W.F_le hd hβ0 x y
  have hR : β / d * R' ≤ R := by
    rw [hRd, hR'd, mul_sum]
    exact sum_le_sum fun y _ => by rw [mul_sum]; exact sum_le_sum fun x _ => W.F_ge hd hβ0 x y
  have hE0 : 0 ≤ E := hEd ▸ sum_nonneg fun x _ => sum_nonneg fun y _ => tind_nonneg x y
  have hQ0 : 0 ≤ Q' := hQ'd ▸ sum_nonneg fun x _ => sum_nonneg fun y _ => tind_nonneg x y
  have hR0 : 0 ≤ R' := hR'd ▸ sum_nonneg fun y _ => sum_nonneg fun x _ => tind_nonneg x y
  have hEQ : E + Q' = ∑ x ∈ S, ((d : ℝ) - C.rho x) := by
    rw [hEd, hQ'd, ← sum_add_distrib]
    exact sum_congr rfl fun x hx => by
      rw [sum_add_sum_compl]; exact row_tadj (hZ x (hSZ hx)).1
  have hER : E + R' = ∑ y ∈ Y, ((d : ℝ) - C.rho y) := by
    have : E = ∑ y ∈ Y, ∑ x ∈ S, C.tind x y := by rw [hEd]; exact sum_comm
    rw [this, hR'd, ← sum_add_distrib]
    exact sum_congr rfl fun y hy => by
      rw [sum_add_sum_compl]; exact col_tadj (hY y hy).1
  have hrow : (d : ℝ) * (1 - ξ) * S.card ≤ E + Q' := by
    rw [hEQ]
    have : (d : ℝ) * (1 - ξ) * S.card = ∑ x ∈ S, (d : ℝ) * (1 - ξ) := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [this]
    exact sum_le_sum fun x hx => by have := hρ x (hZ x (hSZ hx)).1; linarith
  have hrow' : E + Q' ≤ (d : ℝ) * S.card := by
    rw [hEQ]
    have : (d : ℝ) * S.card = ∑ x ∈ S, (d : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
    rw [this]
    exact sum_le_sum fun x _ => by have : (0 : ℝ) ≤ C.rho x := Nat.cast_nonneg _; linarith
  have hcol : (d : ℝ) * (1 - ξ) * Y.card ≤ E + R' := by
    rw [hER]
    have : (d : ℝ) * (1 - ξ) * Y.card = ∑ y ∈ Y, (d : ℝ) * (1 - ξ) := by
      rw [sum_const, nsmul_eq_mul]; ring
    rw [this]
    exact sum_le_sum fun y hy => by have := hρ y (hY y hy).1; linarith
  have hcube : (Y.card : ℝ) < 2 * S.card → Q' < δ * d * S.card / 8 →
      2 * E ≤ (d - δ * d / 2) * (S.card + Y.card) := fun hYS _ => by
    rw [hEd]
    exact na_cube hd hδ hδ1 s p S Y Z hSZ (fun x hx => (hZ x (hSZ hx)).2)
      (fun y hy => (hY y hy).2) hlog hYS
  exact na_alg hdr he he1 hβ0 hβ1 hδ hδ1 hξ hξδ heβ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hE0 hQ0 hR0 hrow hrow' hcol hcube hP hQ hR

open Classical in
/-- **Nominal assignments** (`X1362-proof.md` l. 2979–3006). An outward assignment through the
active transverse cube from a source set `Z` of one parity `p` in one slab `s`, with demands
`(1+16e) b_x`, target caps `(1-16e) b_y` and per-arc capacity `8/d`, where `b = deg_f`. -/
theorem nominal_assign (W : C.PWit β pp) {e δ ξ : ℝ} (hd : 0 < d) (he : 0 ≤ e) (he1 : e ≤ 1 / 32)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hξ : 0 ≤ ξ) (hξδ : ξ ≤ δ / 8)
    (heβ : 2560 * e ≤ β * δ) (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ ξ * d)
    (s : Bool) (p : ZMod 2) (Z : Finset (Lab d)) (hZ : ∀ x ∈ Z, C.Act x ∧ x.1 = s ∧ lpar x = p)
    (hlog : logb 2 (3 * Z.card) ≤ d - δ * d / 2) :
    ∃ g : Lab d → Lab d → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ (8 : ℝ) / d) ∧
      (∀ x y, g x y ≠ 0 → x ∈ Z ∧ C.Act y ∧ ∃ i, y = flipL (some i) x) ∧
      (∀ x ∈ Z, ∑ y, g x y = (1 + 16 * e) * W.nomb x) ∧
      (∀ y, ∑ x, g x y ≤ (1 - 16 * e) * W.nomb y) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hb0 : ∀ v, 0 ≤ W.nomb v := fun v => by
    rw [W.nomb_eq]; exact sum_nonneg fun y _ => W.F_nonneg hd hβ0 v y
  let Tgt : Lab d → Prop := fun y => C.Act y ∧ y.1 = s ∧ lpar y = p + 1
  let w : Lab d → Lab d → ℝ := fun x y => 8 / d * C.tind x y
  let u : Lab d → ℝ := fun y => if Tgt y then (1 - 16 * e) * W.nomb y else 0
  let dem : Lab d → ℝ := fun x => (1 + 16 * e) * W.nomb x
  have hw0 : ∀ x y, 0 ≤ w x y := fun x y => mul_nonneg (by positivity) (tind_nonneg x y)
  have hu0 : ∀ y, 0 ≤ u y := fun y => by
    show 0 ≤ if Tgt y then (1 - 16 * e) * W.nomb y else 0
    split_ifs
    · exact mul_nonneg (by linarith) (hb0 y)
    · exact le_rfl
  have hdem0 : ∀ x, 0 ≤ dem x := fun x => mul_nonneg (by linarith) (hb0 x)
  have htgt : ∀ x y, x ∈ Z → C.TAdj x y → Tgt y := by
    intro x y hx hxy
    obtain ⟨hxa, hxs, hxp⟩ := hZ x hx
    obtain ⟨-, hya, i, rfl⟩ := hxy
    exact ⟨hya, by simp [hxs], by rw [lpar_flipL, hxp]⟩
  have hwz : ∀ x y, ¬ C.TAdj x y → w x y = 0 := fun x y hn => by
    show 8 / d * C.tind x y = 0
    unfold tind; rw [if_neg hn, mul_zero]
  have hcut : ∀ S ⊆ Z, ∑ x ∈ S, dem x ≤ ∑ y, min (u y) (∑ x ∈ S, w x y) := by
    intro S hSZ
    let Y : Finset (Lab d) := univ.filter fun y => Tgt y ∧ u y ≤ ∑ x ∈ S, w x y
    have hYT : ∀ y ∈ Y, Tgt y := fun y hy => (Finset.mem_filter.mp hy).2.1
    have hcap : ∑ y, min (u y) (∑ x ∈ S, w x y) = ∑ y ∈ Y, u y + ∑ y ∈ Yᶜ, ∑ x ∈ S, w x y := by
      rw [← sum_add_sum_compl Y]
      congr 1
      · exact sum_congr rfl fun y hy => min_eq_left (Finset.mem_filter.mp hy).2.2
      · refine sum_congr rfl fun y hy => ?_
        have hy' : ¬ (Tgt y ∧ u y ≤ ∑ x ∈ S, w x y) := fun h' =>
          (Finset.mem_compl.mp hy) (Finset.mem_filter.mpr ⟨mem_univ _, h'⟩)
        by_cases ht : Tgt y
        · exact min_eq_right (le_of_lt (not_le.mp fun h' => hy' ⟨ht, h'⟩))
        · have hz : ∑ x ∈ S, w x y = 0 := sum_eq_zero fun x hx =>
            hwz x y (fun h' => ht (htgt x y (hSZ hx) h'))
          have hu' : u y = 0 := if_neg ht
          rw [hz, hu', min_self]
    rw [hcap]
    have hL : ∑ x ∈ S, dem x = (1 + 16 * e) * ∑ x ∈ S, W.nomb x := by rw [mul_sum]
    have hU : ∑ y ∈ Y, u y = (1 - 16 * e) * ∑ y ∈ Y, W.nomb y := by
      rw [mul_sum]
      exact sum_congr rfl fun y hy => if_pos (hYT y hy)
    have hWc : ∑ y ∈ Yᶜ, ∑ x ∈ S, w x y = 8 / d * ∑ x ∈ S, ∑ y ∈ Yᶜ, C.tind x y := by
      rw [sum_comm, mul_sum]
      exact sum_congr rfl fun x _ => by rw [mul_sum]
    rw [hL, hU, hWc]
    exact na_cut W hd he he1 hβ0 hβ1 hδ hδ1 hξ hξδ heβ hρ s p Z hZ hlog S Y hSZ hYT
  obtain ⟨g, hg0, hgw, hgX, hgd, hgu⟩ := na_assign w hw0 u hu0 dem hdem0 Z hcut
  refine ⟨g, hg0, fun x y => (hgw x y).trans ?_, fun x y hg => ?_, hgd, fun y => (hgu y).trans ?_⟩
  · show 8 / d * C.tind x y ≤ 8 / d
    have : C.tind x y ≤ 1 := by unfold tind; split_ifs <;> norm_num
    have h8 : (0 : ℝ) ≤ 8 / d := by positivity
    nlinarith
  · have hx := hgX x y hg
    have hadj : C.TAdj x y := by
      by_contra hn
      exact hg (le_antisymm (hwz x y hn ▸ hgw x y) (hg0 x y))
    exact ⟨hx, hadj.2.1, hadj.2.2⟩
  · show (if Tgt y then (1 - 16 * e) * W.nomb y else 0) ≤ _
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by linarith) (hb0 y)

end ErasedChart

end X1362
