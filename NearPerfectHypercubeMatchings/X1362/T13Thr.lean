import X1362.T13Sep
import X1362.T13Wit

/-!
# Lemma 13: the threshold algebra

`X1362-proof.md` l. 2435–2474. Fix a witness `W`. Its preparatory layer
splits into the fixed arms (at holes) and the optional covered-to-covered
part `optP`. With the diffuse excess `gD = f - β/d` on active transverse arcs,
the required signed demand is `B = div(gD + optP)`. For any label set `Q`:

* `Σ_Q B ≤ (4/d)·(forward transverse arcs) + optP(forward)` (`sumB_le`);
* at even labels `B = 1 - β + βρ/d - armsC`, at odd labels its negative, so
  `Σ_Q B ≤ (1-β)(|S| - |Y|) + βr + k_a` and `≥ (1-β)(|S| - |Y|) - βr - k_a`
  (`sumB_upper`, `sumB_lower`).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

lemma divg_eq_rdiv {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ℝ) : divg f = rdiv f := rfl

lemma sum_divg_set {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ℝ) (X : Finset V) :
    ∑ x ∈ X, divg f x = ∑ u ∈ X, ∑ v ∈ Xᶜ, f u v - ∑ u ∈ X, ∑ v ∈ Xᶜ, f v u :=
  sum_rdiv_set f X

variable (W : C.PWit β pp)

open Classical in
/-- The optional (covered-to-covered) preparatory weights. -/
noncomputable def optP (x y : Lab d) : ℝ := if C.Cov x ∧ C.Cov y then W.p x y else 0

open Classical in
/-- The fixed arms (preparatory weights at holes). -/
noncomputable def armP (x y : Lab d) : ℝ := if C.Hole x ∨ C.Hole y then W.p x y else 0

open Classical in
/-- The diffuse excess over the floor. -/
noncomputable def gD (x y : Lab d) : ℝ := if C.TArc x y then W.f x y - β / d else 0

/-- The required signed demand. -/
noncomputable def reqB (v : Lab d) : ℝ := divg (fun x y => gD W x y + optP W x y) v

lemma p_split (x y : Lab d) : W.p x y = armP W x y + optP W x y := by
  unfold armP optP
  by_cases h : W.p x y = 0
  · simp [h]
  · obtain ⟨hx, hy, -, hadj, -⟩ := W.p_supp x y h
    by_cases hx' : C.Cov x <;> by_cases hy' : C.Cov y
    · simp [hx', hy', Hole]
    · simp [hx', hy', Hole, hy]
    · simp [hx', hy', Hole, hx]
    · exact absurd hadj (C.holes_indep ⟨hx, hx'⟩ ⟨hy, hy'⟩)

lemma optP_nonneg (x y : Lab d) : 0 ≤ optP W x y := by
  unfold optP; split_ifs
  · exact W.p_nonneg x y
  · exact le_rfl

lemma optP_le (x y : Lab d) : optP W x y ≤ W.p x y := by
  unfold optP; split_ifs
  · exact le_rfl
  · exact W.p_nonneg x y

lemma gD_nonneg (x y : Lab d) : 0 ≤ gD W x y := by
  unfold gD; split_ifs with h
  · linarith [W.f_lo x y h]
  · exact le_rfl

open Classical in
lemma gD_le (x y : Lab d) : gD W x y ≤ if C.TArc x y then (4 : ℝ) / d else 0 := by
  unfold gD; split_ifs with h
  · have := W.f_hi x y h
    have e : (4 + β) / d = β / d + 4 / d := by ring
    linarith
  · exact le_rfl

open Classical in
/-- **The cut inequality for the required demand.** -/
lemma sumB_le (Q : Finset (Lab d)) :
    ∑ v ∈ Q, reqB W v ≤ ∑ u ∈ Q, ∑ v ∈ Qᶜ, ((if C.TArc u v then (4 : ℝ) / d else 0) + optP W u v) := by
  unfold reqB
  rw [sum_divg_set]
  have h1 : 0 ≤ ∑ u ∈ Q, ∑ v ∈ Qᶜ, (gD W v u + optP W v u) :=
    sum_nonneg fun u _ => sum_nonneg fun v _ => add_nonneg (gD_nonneg W v u) (optP_nonneg W v u)
  have h2 : ∑ u ∈ Q, ∑ v ∈ Qᶜ, (gD W u v + optP W u v) ≤
      ∑ u ∈ Q, ∑ v ∈ Qᶜ, ((if C.TArc u v then (4 : ℝ) / d else 0) + optP W u v) :=
    sum_le_sum fun u _ => sum_le_sum fun v _ => by linarith [gD_le W u v]
  linarith

open Classical in
/-- Covered arm load at an even label. -/
noncomputable def armC0 (x : Lab d) : ℝ := ∑ y, if C.Cov x ∧ C.Hole y then W.p x y else 0

open Classical in
/-- Covered arm load at an odd label. -/
noncomputable def armC1 (y : Lab d) : ℝ := ∑ x, if C.Hole x ∧ C.Cov y then W.p x y else 0

lemma lpar_tgt_one {x y : Lab d} (h : C.TArc x y) : lpar y = 1 := by
  obtain ⟨-, -, h0, i, hi⟩ := h
  rw [hi, lpar_flipL, h0]; rfl

lemma lpar_parc_one {x y : Lab d} (h : C.PArc x y) : lpar y = 1 := by
  obtain ⟨-, -, h0, hadj, -⟩ := h
  rw [lpar_adj hadj, h0]; rfl

lemma gD_zero_of {x y : Lab d} (h : ¬ C.TArc x y) : gD W x y = 0 := by unfold gD; rw [if_neg h]

lemma optP_zero_of {x y : Lab d} (h : ¬ C.PArc x y) : optP W x y = 0 := by
  unfold optP
  split_ifs
  · by_contra h'; exact h (W.p_supp x y h')
  · rfl

lemma p_zero_of {x y : Lab d} (h : ¬ C.PArc x y) : W.p x y = 0 := by
  by_contra h'; exact h (W.p_supp x y h')

lemma zmod_one_ne : (1 : ZMod 2) ≠ 0 := by decide

open Classical in
lemma sum_f0 {x : Lab d} (hx : C.Act x) (h0 : lpar x = 0) :
    ∑ y, W.f x y = β / d * (d - C.rho x) + ∑ y, gD W x y := by
  have : ∀ y, W.f x y = (if C.TArc x y then β / d else 0) + gD W x y := by
    intro y
    unfold gD
    by_cases h : C.TArc x y
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; by_contra h'; exact h (W.f_supp x y (by simpa using h'))
  rw [sum_congr rfl fun y _ => this y, sum_add_distrib, C.sum_TArc0 hx h0, C.card_act_tnbr]

open Classical in
lemma sum_f1 {y : Lab d} (hy : C.Act y) (h1 : lpar y = 1) :
    ∑ x, W.f x y = β / d * (d - C.rho y) + ∑ x, gD W x y := by
  have : ∀ x, W.f x y = (if C.TArc x y then β / d else 0) + gD W x y := by
    intro x
    unfold gD
    by_cases h : C.TArc x y
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; by_contra h'; exact h (W.f_supp x y (by simpa using h'))
  rw [sum_congr rfl fun x _ => this x, sum_add_distrib, C.sum_TArc1 hy h1, C.card_act_tnbr]

open Classical in
lemma arm_split0 {x : Lab d} (hx : C.Act x) :
    ∑ y, W.p x y = ∑ y, optP W x y + (if C.Hole x then ∑ y, W.p x y else armC0 W x) := by
  unfold armC0
  by_cases hh : C.Hole x
  · rw [if_pos hh]
    have : ∀ y, optP W x y = 0 := fun y => by unfold optP; rw [if_neg (fun h => hh.2 h.1)]
    simp [this]
  · rw [if_neg hh, ← sum_add_distrib]
    have hc : C.Cov x := by by_contra h; exact hh ⟨hx, h⟩
    refine sum_congr rfl fun y _ => ?_
    rw [p_split W x y]
    unfold armP optP
    by_cases hy : C.Hole y
    · simp [hy, hh, hc, show ¬ C.Cov y from hy.2]
    · simp [hy, hh, hc]

open Classical in
lemma arm_split1 {y : Lab d} (hy : C.Act y) :
    ∑ x, W.p x y = ∑ x, optP W x y + (if C.Hole y then ∑ x, W.p x y else armC1 W y) := by
  unfold armC1
  by_cases hh : C.Hole y
  · rw [if_pos hh]
    have : ∀ x, optP W x y = 0 := fun x => by unfold optP; rw [if_neg (fun h => hh.2 h.2)]
    simp [this]
  · rw [if_neg hh, ← sum_add_distrib]
    have hc : C.Cov y := by by_contra h; exact hh ⟨hy, h⟩
    refine sum_congr rfl fun x _ => ?_
    rw [p_split W x y]
    unfold armP optP
    by_cases hx : C.Hole x
    · simp [hx, hh, hc, show ¬ C.Cov x from hx.2]
    · simp [hx, hh, hc]

open Classical in
/-- The demand at an even active label. -/
lemma reqB_even {x : Lab d} (hx : C.Act x) (h0 : lpar x = 0) (hd : 0 < d) :
    reqB W x = 1 - β + β * C.rho x / d - (if C.Hole x then 0 else armC0 W x) := by
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold reqB divg
  have hin : ∑ u, (gD W u x + optP W u x) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    rw [gD_zero_of W (fun h => zmod_one_ne (by rw [← lpar_tgt_one h, h0])),
      optP_zero_of W (fun h => zmod_one_ne (by rw [← lpar_parc_one h, h0]))]; ring
  rw [hin, sub_zero, sum_add_distrib]
  have hdeg := W.deg0 x hx h0
  rw [sum_f0 W hx h0, arm_split0 W hx] at hdeg
  by_cases hh : C.Hole x
  · rw [if_pos hh] at hdeg ⊢
    have := W.phole0 x hh h0
    rw [if_pos hh] at hdeg
    have e : β / d * (d - C.rho x) = β - β * C.rho x / d := by field_simp
    linarith
  · rw [if_neg hh] at hdeg ⊢
    rw [if_neg hh] at hdeg
    have e : β / d * (d - C.rho x) = β - β * C.rho x / d := by field_simp
    linarith

open Classical in
/-- The demand at an odd active label. -/
lemma reqB_odd {y : Lab d} (hy : C.Act y) (h1 : lpar y = 1) (hd : 0 < d) :
    reqB W y = -(1 - β + β * C.rho y / d - (if C.Hole y then 0 else armC1 W y)) := by
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold reqB divg
  have hout : ∑ w, (gD W y w + optP W y w) = 0 := by
    refine sum_eq_zero fun w _ => ?_
    rw [gD_zero_of W (fun h => zmod_one_ne (by rw [← h1, h.2.2.1])),
      optP_zero_of W (fun h => zmod_one_ne (by rw [← h1, h.2.2.1]))]; ring
  rw [hout, zero_sub, sum_add_distrib]
  have hdeg := W.deg1 y hy h1
  rw [sum_f1 W hy h1, arm_split1 W hy] at hdeg
  by_cases hh : C.Hole y
  · rw [if_pos hh] at hdeg ⊢
    have := W.phole1 y hh h1
    rw [if_pos hh] at hdeg
    have e : β / d * (d - C.rho y) = β - β * C.rho y / d := by field_simp
    linarith
  · rw [if_neg hh] at hdeg ⊢
    rw [if_neg hh] at hdeg
    have e : β / d * (d - C.rho y) = β - β * C.rho y / d := by field_simp
    linarith

lemma reqB_inact {v : Lab d} (hv : ¬ C.Act v) : reqB W v = 0 := by
  unfold reqB divg
  have h1 : ∑ w, (gD W v w + optP W v w) = 0 := sum_eq_zero fun w _ => by
    rw [gD_zero_of W (fun h => hv h.1), optP_zero_of W (fun h => hv h.1)]; ring
  have h2 : ∑ u, (gD W u v + optP W u v) = 0 := sum_eq_zero fun u _ => by
    rw [gD_zero_of W (fun h => hv h.2.1), optP_zero_of W (fun h => hv h.2.1)]; ring
  rw [h1, h2]; ring

lemma armC0_nonneg (x : Lab d) : 0 ≤ armC0 W x :=
  sum_nonneg fun y _ => by split_ifs <;> first | exact W.p_nonneg x y | exact le_rfl

lemma armC1_nonneg (y : Lab d) : 0 ≤ armC1 W y :=
  sum_nonneg fun x _ => by split_ifs <;> first | exact W.p_nonneg x y | exact le_rfl

open Classical in
/-- The covered arm loads at even labels total the number of odd holes. -/
lemma sum_armC0_le (S : Finset (Lab d)) :
    ∑ x ∈ S, armC0 W x ≤ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card := by
  calc ∑ x ∈ S, armC0 W x ≤ ∑ x, armC0 W x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => armC0_nonneg W x
    _ = ∑ y, ∑ x, (if C.Cov x ∧ C.Hole y then W.p x y else 0) := by unfold armC0; rw [sum_comm]
    _ ≤ ∑ y, (if C.Hole y ∧ lpar y = 1 then (1 : ℝ) else 0) := by
        refine sum_le_sum fun y _ => ?_
        by_cases hy : C.Hole y
        · by_cases h1 : lpar y = 1
          · rw [if_pos ⟨hy, h1⟩, ← W.phole1 y hy h1]
            exact sum_le_sum fun x _ => by split_ifs <;> first | exact le_rfl | exact W.p_nonneg x y
          · rw [if_neg (fun h => h1 h.2)]
            exact le_of_eq (sum_eq_zero fun x _ => by
              split_ifs
              · exact p_zero_of W (fun h => h1 (lpar_parc_one h))
              · rfl)
        · rw [if_neg (fun h => hy h.1)]
          exact le_of_eq (sum_eq_zero fun x _ => by rw [if_neg (fun h => hy h.2)])
    _ = _ := by rw [← sum_filter]; simp

open Classical in
lemma sum_armC1_le (Y : Finset (Lab d)) :
    ∑ y ∈ Y, armC1 W y ≤ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card := by
  calc ∑ y ∈ Y, armC1 W y ≤ ∑ y, armC1 W y :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => armC1_nonneg W y
    _ = ∑ x, ∑ y, (if C.Hole x ∧ C.Cov y then W.p x y else 0) := by unfold armC1; rw [sum_comm]
    _ ≤ ∑ x, (if C.Hole x ∧ lpar x = 0 then (1 : ℝ) else 0) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : C.Hole x
        · by_cases h0 : lpar x = 0
          · rw [if_pos ⟨hx, h0⟩, ← W.phole0 x hx h0]
            exact sum_le_sum fun y _ => by split_ifs <;> first | exact le_rfl | exact W.p_nonneg x y
          · rw [if_neg (fun h => h0 h.2)]
            exact le_of_eq (sum_eq_zero fun y _ => by
              split_ifs
              · exact p_zero_of W (fun h => h0 h.2.2.1)
              · rfl)
        · rw [if_neg (fun h => hx h.1)]
          exact le_of_eq (sum_eq_zero fun y _ => by rw [if_neg (fun h => hx h.1)])
    _ = _ := by rw [← sum_filter]; simp

lemma eq_of_tag_lpar {v w : Lab d} (h1 : v.2 = w.2) (h2 : lpar v = lpar w) : v = w := by
  obtain ⟨a, t⟩ := v; obtain ⟨b, t'⟩ := w
  simp only at h1; subst h1
  simp only [lpar] at h2
  have : a = b := by cases a <;> cases b <;> simp_all <;> exact absurd h2 (by decide)
  rw [this]

open Classical in
/-- The erased incidences of a set of labels of one parity. -/
lemma rho_sum_par (S : Finset (Lab d)) (e : ZMod 2) (hS : ∀ v ∈ S, lpar v = e) :
    ∑ v ∈ S, (C.rho v : ℝ) ≤ d * C.Om.card := by
  have h1 : ∑ v ∈ S, (C.rho v : ℝ) = ((S ×ˢ (univ : Finset (Fin d))).filter fun p => flip p.2 p.1.2 ∈ C.Om).card := by
    rw [card_filter_prod]; push_cast; rfl
  rw [h1]
  have h2 : ((S ×ˢ (univ : Finset (Fin d))).filter fun p => flip p.2 p.1.2 ∈ C.Om).card ≤
      (C.Om ×ˢ (univ : Finset (Fin d))).card := by
    refine card_le_card_of_injOn (fun p => (flip p.2 p.1.2, p.2)) ?_ ?_
    · intro p hp
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_univ, and_true] at hp
      simp only [mem_coe, mem_product, mem_univ, and_true]; exact hp.2
    · intro p hp q hq h
      simp only [coe_filter, Set.mem_ofPred_eq, mem_product, mem_univ, and_true] at hp hq
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      have ht : p.1.2 = q.1.2 := by rw [← flip_flip q.2 p.1.2, h1, flip_flip]
      exact Prod.ext (eq_of_tag_lpar ht (by rw [hS _ hp.1, hS _ hq.1])) h2
  rw [card_product, card_univ, Fintype.card_fin] at h2
  have : (((S ×ˢ (univ : Finset (Fin d))).filter fun p => flip p.2 p.1.2 ∈ C.Om).card : ℝ) ≤
      C.Om.card * d := by exact_mod_cast h2
  linarith

open Classical in
/-- **The demand of a cut**, from above. -/
lemma sumB_upper (Q : Finset (Lab d)) (hd : 0 < d) (hβ0 : 0 ≤ β) :
    ∑ v ∈ Q, reqB W v ≤ (1 - β) * (((Q.filter fun v => C.Act v ∧ lpar v = 0).card : ℝ) -
      (Q.filter fun v => C.Act v ∧ lpar v = 1).card) + β * C.Om.card +
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set S := Q.filter fun v => C.Act v ∧ lpar v = 0
  set Y := Q.filter fun v => C.Act v ∧ lpar v = 1
  have hsplit : ∑ v ∈ Q, reqB W v = ∑ v ∈ S, reqB W v + ∑ v ∈ Y, reqB W v := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases ha : C.Act v
    · rcases lpar_cases v with h | h
      · rw [if_pos ⟨ha, h⟩, if_neg (fun h' => zmod_one_ne (by rw [← h'.2, h]))]; ring
      · rw [if_neg (fun h' => zmod_one_ne (by rw [← h, h'.2])), if_pos ⟨ha, h⟩]; ring
    · rw [if_neg (fun h => ha h.1), if_neg (fun h => ha h.1), reqB_inact W ha]; ring
  have hS : ∑ v ∈ S, reqB W v ≤ (1 - β) * S.card + β / d * ∑ v ∈ S, (C.rho v : ℝ) := by
    have : ∀ v ∈ S, reqB W v ≤ (1 - β) + β / d * C.rho v := by
      intro v hv
      obtain ⟨-, ha, h0⟩ := mem_filter.mp hv
      rw [reqB_even W ha h0 hd]
      have : 0 ≤ (if C.Hole v then 0 else armC0 W v) := by split_ifs <;> first | exact le_rfl | exact armC0_nonneg W v
      have e : β * C.rho v / d = β / d * C.rho v := by ring
      linarith
    calc _ ≤ ∑ v ∈ S, ((1 - β) + β / d * C.rho v) := sum_le_sum this
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]; ring
  have hY : ∑ v ∈ Y, reqB W v ≤ -((1 - β) * Y.card) + (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card := by
    have : ∀ v ∈ Y, reqB W v ≤ -(1 - β) + armC1 W v := by
      intro v hv
      obtain ⟨-, ha, h1⟩ := mem_filter.mp hv
      rw [reqB_odd W ha h1 hd]
      have : 0 ≤ β * C.rho v / d := by positivity
      have : (if C.Hole v then 0 else armC1 W v) ≤ armC1 W v := by
        split_ifs <;> first | exact armC1_nonneg W v | exact le_rfl
      linarith
    have h2 := sum_armC1_le W Y
    calc _ ≤ ∑ v ∈ Y, (-(1 - β) + armC1 W v) := sum_le_sum this
      _ = -((1 - β) * Y.card) + ∑ v ∈ Y, armC1 W v := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by linarith
  have hrho := C.rho_sum_par S 0 fun v hv => (mem_filter.mp hv).2.2
  have : β / d * ∑ v ∈ S, (C.rho v : ℝ) ≤ β * C.Om.card := by
    calc _ ≤ β / d * (d * C.Om.card) := mul_le_mul_of_nonneg_left hrho (by positivity)
      _ = _ := by field_simp
  rw [hsplit]; linarith

open Classical in
/-- The forward transverse arcs of a cut are counted by `e_F`. -/
lemma fwd_TArc (Q : Finset (Lab d)) :
    ∑ u ∈ Q, ∑ v ∈ Qᶜ, (if C.TArc u v then (4 : ℝ) / d else 0) =
      4 / d * eF C (Q.filter fun v => C.Act v ∧ lpar v = 0) (Q.filter fun v => C.Act v ∧ lpar v = 1) := by
  set S := Q.filter fun v => C.Act v ∧ lpar v = 0
  set Y := Q.filter fun v => C.Act v ∧ lpar v = 1
  have hc : Qᶜ = univ.filter fun v => v ∉ Q := by ext; simp
  have key : ∀ u ∈ Q, ∑ v ∈ Qᶜ, (if C.TArc u v then (4 : ℝ) / d else 0) =
      if C.Act u ∧ lpar u = 0 then (4 : ℝ) / d * ((univ.filter fun i : Fin d =>
        C.Act (tgt (u, i)) ∧ tgt (u, i) ∉ Y).card : ℝ) else 0 := by
    intro u hu
    rw [hc, sum_filter]
    by_cases hu' : C.Act u ∧ lpar u = 0
    · rw [if_pos hu']
      have : ∀ v, (if v ∉ Q then (if C.TArc u v then (4 : ℝ) / d else 0) else 0) =
          if C.TArc u v then (if v ∉ Q then (4 : ℝ) / d else 0) else 0 := fun v => by
        split_ifs <;> rfl
      have hset : ((univ.filter fun i : Fin d => C.Act (flipL (some i) u)).filter fun i => flipL (some i) u ∉ Q) =
          univ.filter fun i : Fin d => C.Act (tgt (u, i)) ∧ tgt (u, i) ∉ Y := by
        rw [filter_filter]
        refine filter_congr fun i _ => ?_
        show (C.Act (flipL (some i) u) ∧ flipL (some i) u ∉ Q) ↔
          (C.Act (flipL (some i) u) ∧ flipL (some i) u ∉ Y)
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h1, fun h => h2 (Finset.mem_filter.mp h).1⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun h => h2 (Finset.mem_filter.mpr ⟨h, h1, ?_⟩)⟩
          rw [lpar_flipL, hu'.2]; rfl
      rw [sum_congr rfl fun v _ => this v, C.sum_TArc0 hu'.1 hu'.2, ← sum_filter, ← sum_filter,
        sum_const, nsmul_eq_mul, hset]
      ring
    · rw [if_neg hu']
      exact sum_eq_zero fun v _ => by
        split_ifs with h1 h2 <;> first | rfl | exact absurd ⟨h2.1, h2.2.2.1⟩ hu'
  rw [sum_congr rfl key, ← sum_filter]
  unfold eF
  rw [card_filter_prod, Nat.cast_sum, mul_sum]

open Classical in
/-- The erased incidences of a slab. -/
lemma er_slab (S : Finset (Lab d)) (s : Bool) (hS : ∀ v ∈ S, lpar v = 0) :
    ((((slab S s) ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℝ) ≤ d * C.Om.card := by
  rw [card_filter_prod]
  have : ∀ a ∈ slab S s, (univ.filter fun i : Fin d => ¬ C.Act (tgt (a, i))).card = C.rho a := by
    intro a _; unfold rho; congr 1; ext i; simp [Act, tgt]
  rw [sum_congr rfl this]; push_cast
  exact C.rho_sum_par (slab S s) 0 fun v hv => hS v (mem_filter.mp hv).1

open Classical in
/-- **Unmet demand is at most `k₀ + 2r`.** -/
lemma L_le (Q : Finset (Lab d)) (hd : 0 < d) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∑ v ∈ Q, reqB W v - 4 / d * eF C (Q.filter fun v => C.Act v ∧ lpar v = 0)
      (Q.filter fun v => C.Act v ∧ lpar v = 1) ≤
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card + 2 * C.Om.card -
        3 / d * eF C (Q.filter fun v => C.Act v ∧ lpar v = 0) (Q.filter fun v => C.Act v ∧ lpar v = 1) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set S := Q.filter fun v => C.Act v ∧ lpar v = 0
  set Y := Q.filter fun v => C.Act v ∧ lpar v = 1
  have hU := sumB_upper W Q hd hβ0
  have hS0 : ∀ v ∈ S, lpar v = 0 := fun v hv => (mem_filter.mp hv).2.2
  -- the degree identity
  have hdeg : ∀ s : Bool, (d : ℝ) * (slab S s).card ≤ d * (slab Y s).card + C.eFs S Y s + d * C.Om.card := by
    intro s
    have h1 := C.slab_diff_le S Y s
    have h1' : ((d * (slab S s).card : ℕ) : ℝ) ≤ ((d * (slab Y s).card + C.eFs S Y s +
        ((slab S s ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1'
    have := C.er_slab S s hS0
    linarith
  have h0 := hdeg false
  have h1 := hdeg true
  have hfa := card_slab_add S
  have hfb := card_slab_add Y
  have heF := C.eFs_add S Y
  have hSY : (d : ℝ) * ((S.card : ℝ) - Y.card) ≤ eF C S Y + 2 * d * C.Om.card := by nlinarith
  have hSY' : ((S.card : ℝ) - Y.card) ≤ eF C S Y / d + 2 * C.Om.card := by
    rw [div_add' _ _ _ hdr.ne', le_div_iff₀ hdr]; nlinarith
  have hb : (1 - β) * ((S.card : ℝ) - Y.card) ≤ (1 - β) * (eF C S Y / d + 2 * C.Om.card) :=
    mul_le_mul_of_nonneg_left hSY' (by linarith)
  have heF0 : (0 : ℝ) ≤ eF C S Y := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ C.Om.card := Nat.cast_nonneg _
  have e1 : (1 - β) * (eF C S Y / d + 2 * C.Om.card) = eF C S Y / d - β * (eF C S Y / d) +
      2 * C.Om.card - 2 * β * C.Om.card := by ring
  have e2 : 4 / (d : ℝ) * eF C S Y = 4 * (eF C S Y / d) := by ring
  have e3 : 3 / (d : ℝ) * eF C S Y = 3 * (eF C S Y / d) := by ring
  have h4 : 0 ≤ β * (eF C S Y / d) := mul_nonneg hβ0 (div_nonneg heF0 hdr.le)
  have h5 : 0 ≤ β * C.Om.card := mul_nonneg hβ0 hr0
  linarith

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Localization of a threshold with unmet demand.** -/
theorem thr_small (Q : Finset (Lab d)) (hd : 0 < d) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (hL : 0 < ∑ v ∈ Q, reqB W v - 4 / d * eF C (Q.filter fun v => C.Act v ∧ lpar v = 0)
      (Q.filter fun v => C.Act v ∧ lpar v = 1)) (s : Bool) :
    (outDeg ((slab (Q.filter fun v => C.Act v ∧ lpar v = 0) s ∪
      slab (Q.filter fun v => C.Act v ∧ lpar v = 1) s).image Prod.snd) : ℝ) ≤
      d * (3 * (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card + 7 * C.Om.card) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set S := Q.filter fun v => C.Act v ∧ lpar v = 0
  set Y := Q.filter fun v => C.Act v ∧ lpar v = 1
  set k0 : ℝ := ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card : ℝ)
  set r : ℝ := (C.Om.card : ℝ)
  set e : ℝ := (eF C S Y : ℝ)
  have hLe := L_le W Q hd hβ0 (by linarith)
  have hU := sumB_upper W Q hd hβ0
  have he0 : 0 ≤ e := Nat.cast_nonneg _
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hS0 : ∀ v ∈ S, lpar v = 0 := fun v hv => (mem_filter.mp hv).2.2
  -- `e_F` is small
  have he : 3 / d * e < k0 + 2 * r := by linarith
  have he' : 3 * e < d * (k0 + 2 * r) := by
    have : 3 / (d : ℝ) * e = 3 * e / d := by ring
    rw [this, div_lt_iff₀ hdr] at he; linarith
  -- the total size difference is not very negative
  have hpos : 0 < ∑ v ∈ Q, reqB W v := by
    have : 0 ≤ 4 / (d : ℝ) * e := by positivity
    linarith
  have hlow : -(2 * (r + k0)) ≤ (S.card : ℝ) - Y.card := by
    by_contra h
    rw [not_le] at h
    have h1 : (1 - β) * ((S.card : ℝ) - Y.card) ≤ (1 - β) * (-(2 * (r + k0))) :=
      mul_le_mul_of_nonneg_left h.le (by linarith)
    have h2 : β * r ≤ r / 2 := by nlinarith
    nlinarith
  -- per slab
  have hdeg : ∀ s : Bool, (d : ℝ) * (slab S s).card ≤ d * (slab Y s).card + C.eFs S Y s + d * r := by
    intro s
    have h1 := C.slab_diff_le S Y s
    have h1' : ((d * (slab S s).card : ℕ) : ℝ) ≤ ((d * (slab Y s).card + C.eFs S Y s +
        ((slab S s ×ˢ (univ : Finset (Fin d))).filter fun p => ¬ C.Act (tgt p)).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1'
    have := C.er_slab S s hS0
    linarith
  have heF := C.eFs_add S Y
  have heFs : ∀ t, (0 : ℝ) ≤ C.eFs S Y t := fun t => Nat.cast_nonneg _
  have hfa := card_slab_add S
  have hfb := card_slab_add Y
  have hb := C.slab_bdry S Y s (fun x hx => ⟨(mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2⟩)
    (fun y hy => ⟨(mem_filter.mp hy).2.1, (mem_filter.mp hy).2.2⟩)
  have hb' : ((outDeg ((slab S s ∪ slab Y s).image Prod.snd) + d * (slab S s).card : ℕ) : ℝ) =
      ((2 * C.eFs S Y s + 2 * C.inS (slab S s) + d * (slab Y s).card : ℕ) : ℝ) := by rw [hb]
  push_cast at hb'
  have hin : (C.inS (slab S s) : ℝ) ≤ d * r := by unfold inS; exact C.er_slab S s hS0
  have hother := hdeg (!s)
  have hds : (d : ℝ) * (((slab Y s).card : ℝ) - (slab S s).card) ≤ d * (2 * (r + k0)) + e + d * r := by
    have hdl := mul_le_mul_of_nonneg_left hlow hdr.le
    cases s
    · simp only [Bool.not_false] at hother
      nlinarith
    · simp only [Bool.not_true] at hother
      nlinarith
  have hes : (C.eFs S Y s : ℝ) ≤ e := by
    cases s <;> linarith [heFs false, heFs true]
  nlinarith

end ErasedChart

end X1362
