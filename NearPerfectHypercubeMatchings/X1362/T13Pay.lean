import X1362.T13Trim

/-!
# Lemma 13: the trimmed optional vector

`X1362-proof.md` l. 2476–2516. For prices `ξ`, keep the optional weight on
every positive-drop arc meeting `SE` or `SO`. A forward arc at a threshold
with unmet demand that is not kept joins a full slab to an empty one, so it
is a column arc; the remaining column arcs of each direction (`jC`) are
forward at every threshold of their type, and are scaled to total
`k₀ + 2r` if heavier. The result `qT` is at most `optP`, lives on
positive-drop arcs, has mass `≤ |SE| + |SO| + 2(k₀ + 2r)` (`qT_mass`), and
pays the unmet demand at every threshold (**`qT_pays`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}
variable (W : C.PWit β pp) (ξ : Lab d → ℝ) (m : ℝ)

open Classical in
/-- The scale bound `k₀ + 2r`. -/
noncomputable def K1 : ℝ := (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card + 2 * C.Om.card

open Classical in
/-- The unkept column arcs leaving slab `b`. -/
def jC (b : Bool) (x y : Lab d) : Prop :=
  ξ y < ξ x ∧ ¬ (x ∈ SE W ξ m ∨ y ∈ SO W ξ m) ∧ y = cap x ∧ x.1 = b

open Classical in
noncomputable def massJ (b : Bool) : ℝ := ∑ x, ∑ y, if jC W ξ m b x y then optP W x y else 0

open Classical in
noncomputable def lam (b : Bool) : ℝ :=
  if massJ W ξ m b ≤ K1 (C := C) then 1 else K1 (C := C) / massJ W ξ m b

open Classical in
/-- **The trimmed optional vector.** -/
noncomputable def qT (x y : Lab d) : ℝ :=
  if ξ y < ξ x then
    (if x ∈ SE W ξ m ∨ y ∈ SO W ξ m then optP W x y else if y = cap x then lam W ξ m x.1 * optP W x y else 0)
  else 0

lemma K1_nonneg : 0 ≤ K1 (C := C) := by unfold K1; exact add_nonneg (Nat.cast_nonneg _) (by positivity)

lemma massJ_nonneg (b : Bool) : 0 ≤ massJ W ξ m b :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by
    split_ifs <;> first | exact optP_nonneg W x y | exact le_rfl

lemma lam_mem (b : Bool) : 0 ≤ lam W ξ m b ∧ lam W ξ m b ≤ 1 := by
  unfold lam
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · rw [not_le] at h
    have hpos : 0 < massJ W ξ m b := lt_of_le_of_lt K1_nonneg h
    exact ⟨div_nonneg K1_nonneg hpos.le, (div_le_one hpos).mpr h.le⟩

lemma lam_mass (b : Bool) : lam W ξ m b * massJ W ξ m b ≤ K1 (C := C) := by
  unfold lam
  split_ifs with h
  · linarith
  · rw [not_le] at h
    have hpos : 0 < massJ W ξ m b := lt_of_le_of_lt K1_nonneg h
    rw [div_mul_cancel₀ _ hpos.ne']

lemma lam_mass_eq (b : Bool) (h : lam W ξ m b < 1) : lam W ξ m b * massJ W ξ m b = K1 (C := C) := by
  unfold lam at h ⊢
  by_cases h' : massJ W ξ m b ≤ K1 (C := C)
  · rw [if_pos h'] at h; linarith
  · rw [if_neg h']
    rw [not_le] at h'
    have hpos : 0 < massJ W ξ m b := lt_of_le_of_lt K1_nonneg h'
    rw [div_mul_cancel₀ _ hpos.ne']

lemma qT_nonneg (x y : Lab d) : 0 ≤ qT W ξ m x y := by
  unfold qT
  split_ifs
  · exact optP_nonneg W x y
  · exact mul_nonneg (lam_mem W ξ m _).1 (optP_nonneg W x y)
  · exact le_rfl
  · exact le_rfl

lemma qT_le (x y : Lab d) : qT W ξ m x y ≤ optP W x y := by
  unfold qT
  split_ifs
  · exact le_rfl
  · exact mul_le_of_le_one_left (optP_nonneg W x y) (lam_mem W ξ m _).2
  · exact optP_nonneg W x y
  · exact optP_nonneg W x y

lemma qT_drop {x y : Lab d} (h : qT W ξ m x y ≠ 0) : ξ y < ξ x := by
  unfold qT at h
  by_contra h'
  rw [if_neg h'] at h; exact h rfl

/-- The optional out-load of a label is at most one. -/
lemma sum_optP_out (hβ0 : 0 ≤ β) (x : Lab d) : ∑ y, optP W x y ≤ 1 := by
  by_cases hx : C.Act x ∧ lpar x = 0
  · have h1 : ∑ y, optP W x y ≤ ∑ y, W.p x y := sum_le_sum fun y _ => optP_le W x y
    by_cases hc : C.Cov x
    · linarith [W.pcov0 x hx.1 hc hx.2]
    · have := W.phole0 x ⟨hx.1, hc⟩ hx.2; linarith
  · have : ∀ y, optP W x y = 0 := fun y => optP_zero_of W (fun h => hx ⟨h.1, h.2.2.1⟩)
    simp [this]

/-- The optional in-load of a label is at most one. -/
lemma sum_optP_in (hβ0 : 0 ≤ β) (y : Lab d) : ∑ x, optP W x y ≤ 1 := by
  by_cases hy : C.Act y ∧ lpar y = 1
  · have h1 : ∑ x, optP W x y ≤ ∑ x, W.p x y := sum_le_sum fun x _ => optP_le W x y
    by_cases hc : C.Cov y
    · linarith [W.pcov1 y hy.1 hc hy.2]
    · have := W.phole1 y ⟨hy.1, hc⟩ hy.2; linarith
  · have : ∀ x, optP W x y = 0 := fun x => optP_zero_of W (fun h => hy ⟨h.2.1, lpar_parc_one h⟩)
    simp [this]

open Classical in
lemma sum_cut_eq {V : Type*} [Fintype V] [DecidableEq V] (g : V → V → ℝ) (Q : Finset V) :
    ∑ u, ∑ v, (if u ∈ Q ∧ v ∉ Q then g u v else 0) = ∑ u ∈ Q, ∑ v ∈ Qᶜ, g u v := by
  have e1 : ∀ u, ∑ v, (if u ∈ Q ∧ v ∉ Q then g u v else 0) = if u ∈ Q then ∑ v ∈ Qᶜ, g u v else 0 := by
    intro u
    by_cases hu : u ∈ Q
    · rw [if_pos hu]
      have : Qᶜ = univ.filter fun v => v ∉ Q := by ext; simp
      rw [this, sum_filter]
      exact sum_congr rfl fun v _ => by simp [hu]
    · rw [if_neg hu]; exact sum_eq_zero fun v _ => by simp [hu]
  rw [sum_congr rfl fun u _ => e1 u, ← sum_filter]
  congr 1; ext; simp

open Classical in
/-- **The mass of the trimmed vector.** -/
theorem qT_mass (hβ0 : 0 ≤ β) :
    ∑ x, ∑ y, qT W ξ m x y ≤ (SE W ξ m).card + (SO W ξ m).card + 2 * K1 (C := C) := by
  have hpt : ∀ x y, qT W ξ m x y ≤ (if x ∈ SE W ξ m then optP W x y else 0) +
      (if y ∈ SO W ξ m then optP W x y else 0) +
      (if jC W ξ m false x y then lam W ξ m false * optP W x y else 0) +
      (if jC W ξ m true x y then lam W ξ m true * optP W x y else 0) := by
    intro x y
    have h0 := optP_nonneg W x y
    have hl0 := (lam_mem W ξ m false).1
    have hl1 := (lam_mem W ξ m true).1
    have n1 : 0 ≤ (if x ∈ SE W ξ m then optP W x y else 0) := by split_ifs <;> first | exact h0 | exact le_rfl
    have n2 : 0 ≤ (if y ∈ SO W ξ m then optP W x y else 0) := by split_ifs <;> first | exact h0 | exact le_rfl
    have n3 : 0 ≤ (if jC W ξ m false x y then lam W ξ m false * optP W x y else 0) := by
      split_ifs <;> first | exact mul_nonneg hl0 h0 | exact le_rfl
    have n4 : 0 ≤ (if jC W ξ m true x y then lam W ξ m true * optP W x y else 0) := by
      split_ifs <;> first | exact mul_nonneg hl1 h0 | exact le_rfl
    unfold qT
    by_cases hd : ξ y < ξ x
    · rw [if_pos hd]
      by_cases hk : x ∈ SE W ξ m ∨ y ∈ SO W ξ m
      · rw [if_pos hk]
        rcases hk with hk | hk
        · rw [if_pos hk]; linarith
        · rw [if_pos hk]; linarith
      · rw [if_neg hk]
        by_cases hc : y = cap x
        · rw [if_pos hc]
          cases hb : x.1
          · rw [if_pos (show jC W ξ m false x y from ⟨hd, hk, hc, hb⟩)]; linarith
          · rw [if_pos (show jC W ξ m true x y from ⟨hd, hk, hc, hb⟩)]; linarith
        · rw [if_neg hc]; linarith
    · rw [if_neg hd]; linarith
  have hs := sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => hpt x y
  simp only [sum_add_distrib] at hs
  have a1 : ∑ x, ∑ y, (if x ∈ SE W ξ m then optP W x y else 0) ≤ (SE W ξ m).card := by
    rw [show ∑ x, ∑ y, (if x ∈ SE W ξ m then optP W x y else 0) =
        ∑ x, (if x ∈ SE W ξ m then ∑ y, optP W x y else 0) from sum_congr rfl fun x _ => by
          split_ifs <;> simp, ← sum_filter]
    calc _ ≤ ∑ x ∈ univ.filter (fun x => x ∈ SE W ξ m), (1 : ℝ) := sum_le_sum fun x _ => sum_optP_out W hβ0 x
      _ = _ := by simp
  have a2 : ∑ x, ∑ y, (if y ∈ SO W ξ m then optP W x y else 0) ≤ (SO W ξ m).card := by
    rw [sum_comm]
    rw [show ∑ y, ∑ x, (if y ∈ SO W ξ m then optP W x y else 0) =
        ∑ y, (if y ∈ SO W ξ m then ∑ x, optP W x y else 0) from sum_congr rfl fun y _ => by
          split_ifs <;> simp, ← sum_filter]
    calc _ ≤ ∑ y ∈ univ.filter (fun y => y ∈ SO W ξ m), (1 : ℝ) := sum_le_sum fun y _ => sum_optP_in W hβ0 y
      _ = _ := by simp
  have a3 : ∀ b, ∑ x, ∑ y, (if jC W ξ m b x y then lam W ξ m b * optP W x y else 0) ≤ K1 (C := C) := by
    intro b
    have : ∑ x, ∑ y, (if jC W ξ m b x y then lam W ξ m b * optP W x y else 0) = lam W ξ m b * massJ W ξ m b := by
      unfold massJ; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun y _ => by split_ifs <;> simp
    rw [this]; exact lam_mass W ξ m b
  linarith [a3 false, a3 true]

open Classical in
lemma optP_arc {x y : Lab d} (h : optP W x y ≠ 0) :
    C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ lpar y = 1 ∧ C.Cov x ∧ C.Cov y ∧ (labG d).Adj x y := by
  have hp : W.p x y ≠ 0 := by
    unfold optP at h; split_ifs at h with h'
    · exact h
    · exact absurd rfl h
  have hc : C.Cov x ∧ C.Cov y := by
    unfold optP at h; split_ifs at h with h'
    · exact h'
    · exact absurd rfl h
  obtain ⟨h1, h2, h3, h4, h5⟩ := W.p_supp x y hp
  exact ⟨h1, h2, h3, lpar_parc_one ⟨h1, h2, h3, h4, h5⟩, hc.1, hc.2, h4⟩

lemma mem_lcThr {t : ℝ} {v : Lab d} : v ∈ lcThr ξ t ↔ t < ξ v := by
  classical
  simp [lcThr]

open Classical in
/-- A forward optional arc that is not kept is a column arc. -/
lemma fwd_column {t : ℝ} (hpos : 0 < Lt W ξ t) {u v : Lab d} (hu : t < ξ u) (hv : ¬ t < ξ v)
    (h : optP W u v ≠ 0) (hk : ¬ (u ∈ SE W ξ m ∨ v ∈ SO W ξ m)) :
    v = cap u ∧ ¬ ((C.Tt ξ t u.1).card : ℝ) ≤ m ∧ ((C.Tt ξ t v.1).card : ℝ) ≤ m := by
  obtain ⟨hua, hva, hu0, hv1, -, -, hadj⟩ := optP_arc W h
  have huS : u ∈ C.St ξ t := by simp [St, lcThr, hu, hua, hu0]
  have hvM : v ∈ C.MYt ξ t := by simp [MYt, hva, hv1, not_lt.mp hv]
  have hE : ¬ ((C.Tt ξ t u.1).card : ℝ) ≤ m := fun hE =>
    hk (Or.inl (mem_filter.mpr ⟨mem_univ _, t, hpos, Or.inl ⟨huS, hE⟩⟩))
  have hF : ((C.Tt ξ t v.1).card : ℝ) ≤ m := by
    by_contra hF
    exact hk (Or.inr (mem_filter.mpr ⟨mem_univ _, t, hpos, Or.inr ⟨hvM, hF⟩⟩))
  refine ⟨?_, hE, hF⟩
  obtain ⟨s, hs⟩ := hadj
  cases s with
  | none => exact hs
  | some i =>
    exfalso
    have : v.1 = u.1 := by rw [hs]; rfl
    rw [this] at hF; exact hE hF

open Classical in
/-- At a threshold where a column arc of slab `b` is forward and unkept, every such arc is forward. -/
lemma jC_all_fwd {t : ℝ} (hpos : 0 < Lt W ξ t) (b : Bool) {u v : Lab d} (hu : t < ξ u) (hv : ¬ t < ξ v)
    (h : optP W u v ≠ 0) (hj : jC W ξ m b u v) {a c : Lab d} (hj' : jC W ξ m b a c) (h' : optP W a c ≠ 0) :
    t < ξ a ∧ ¬ t < ξ c := by
  obtain ⟨-, hk, hvc, hub⟩ := hj
  obtain ⟨-, hE, hF⟩ := fwd_column W ξ m hpos hu hv h hk
  obtain ⟨-, hk', hca, hab⟩ := hj'
  obtain ⟨haa, hca', ha0, hc1, -, -, -⟩ := optP_arc W h'
  have hv1 : v.1 = !u.1 := by rw [hvc]; rfl
  have hc1' : c.1 = !a.1 := by rw [hca]; rfl
  constructor
  · by_contra ha
    have haM : a ∈ C.MSt ξ t := by simp [MSt, haa, ha0, not_lt.mp ha]
    refine hk' (Or.inl (mem_filter.mpr ⟨mem_univ _, t, hpos, Or.inr ⟨haM, ?_⟩⟩))
    rw [hab, ← hub]; exact hE
  · intro hc
    have hcY : c ∈ C.Yt ξ t := by simp [Yt, lcThr, hc, hca', hc1]
    refine hk' (Or.inr (mem_filter.mpr ⟨mem_univ _, t, hpos, Or.inl ⟨hcY, ?_⟩⟩))
    rw [hc1', hab, ← hub, ← hv1]; exact hF

open Classical in
lemma qT_jC {b : Bool} {x y : Lab d} (h : jC W ξ m b x y) : qT W ξ m x y = lam W ξ m b * optP W x y := by
  obtain ⟨hd, hk, hc, hb⟩ := h
  unfold qT; rw [if_pos hd, if_neg hk, if_pos hc, hb]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The trimmed vector pays every unmet demand.** -/
theorem qT_pays (hd : 0 < d) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {t : ℝ} (hpos : 0 < Lt W ξ t) :
    Lt W ξ t ≤ ∑ u ∈ lcThr ξ t, ∑ v ∈ (lcThr ξ t)ᶜ, qT W ξ m u v := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  set Q := lcThr ξ t
  -- the unmet demand is paid by the old optional weights, and is at most `K₁`
  have hL0 : Lt W ξ t ≤ ∑ u ∈ Q, ∑ v ∈ Qᶜ, optP W u v := by
    have h1 := sumB_le W Q
    have h2 := fwd_TArc (C := C) Q
    simp only [sum_add_distrib] at h1
    unfold Lt
    show ∑ v ∈ Q, reqB W v - 4 / d * eF C (Q.filter fun v => C.Act v ∧ lpar v = 0)
      (Q.filter fun v => C.Act v ∧ lpar v = 1) ≤ _
    linarith
  have hLK : Lt W ξ t ≤ K1 (C := C) := by
    have := L_le W Q hd hβ0 hβ1
    have h3 : 0 ≤ 3 / (d : ℝ) * eF C (Q.filter fun v => C.Act v ∧ lpar v = 0)
      (Q.filter fun v => C.Act v ∧ lpar v = 1) := by positivity
    unfold Lt K1
    show ∑ v ∈ Q, reqB W v - 4 / d * eF C (Q.filter fun v => C.Act v ∧ lpar v = 0)
      (Q.filter fun v => C.Act v ∧ lpar v = 1) ≤ _
    linarith
  have hq0 := qT_nonneg W ξ m
  -- the forward sum dominates the sum over `jC b`
  have hdom : ∀ b, (∃ u ∈ Q, ∃ v ∈ Qᶜ, jC W ξ m b u v ∧ optP W u v ≠ 0) →
      lam W ξ m b * massJ W ξ m b ≤ ∑ u ∈ Q, ∑ v ∈ Qᶜ, qT W ξ m u v := by
    rintro b ⟨u, hu, v, hv, hj, hne⟩
    rw [← sum_cut_eq]
    unfold massJ; rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun c _ => ?_
    by_cases hjc : jC W ξ m b a c
    · rw [if_pos hjc]
      by_cases hz : optP W a c = 0
      · rw [hz, mul_zero]; split_ifs <;> first | exact hq0 a c | exact le_rfl
      · obtain ⟨ha, hc⟩ := jC_all_fwd W ξ m hpos b ((mem_lcThr ξ).mp hu)
          (fun h => (mem_compl.mp hv) ((mem_lcThr ξ).mpr h)) hne hj hjc hz
        rw [if_pos ⟨(mem_lcThr ξ).mpr ha, fun h => hc ((mem_lcThr ξ).mp h)⟩, qT_jC W ξ m hjc]
    · rw [if_neg hjc, mul_zero]; split_ifs <;> first | exact hq0 a c | exact le_rfl
  by_cases hF : lam W ξ m false < 1 ∧ ∃ u ∈ Q, ∃ v ∈ Qᶜ, jC W ξ m false u v ∧ optP W u v ≠ 0
  · have := hdom false hF.2
    rw [lam_mass_eq W ξ m false hF.1] at this
    linarith
  by_cases hT : lam W ξ m true < 1 ∧ ∃ u ∈ Q, ∃ v ∈ Qᶜ, jC W ξ m true u v ∧ optP W u v ≠ 0
  · have := hdom true hT.2
    rw [lam_mass_eq W ξ m true hT.1] at this
    linarith
  -- otherwise the trimmed vector agrees with the old one on forward arcs
  have heq : ∀ u ∈ Q, ∀ v ∈ Qᶜ, qT W ξ m u v = optP W u v := by
    intro u hu v hv
    by_cases hz : optP W u v = 0
    · rw [hz]; exact le_antisymm (hz ▸ qT_le W ξ m u v) (hq0 u v)
    have hu' : t < ξ u := (mem_lcThr ξ).mp hu
    have hv' : ¬ t < ξ v := fun h => (mem_compl.mp hv) ((mem_lcThr ξ).mpr h)
    have hdrop : ξ v < ξ u := by linarith [not_lt.mp hv']
    by_cases hk : u ∈ SE W ξ m ∨ v ∈ SO W ξ m
    · unfold qT; rw [if_pos hdrop, if_pos hk]
    · obtain ⟨hc, -, -⟩ := fwd_column W ξ m hpos hu' hv' hz hk
      have hl : lam W ξ m u.1 = 1 := by
        have hle := (lam_mem W ξ m u.1).2
        by_contra hne
        have hlt : lam W ξ m u.1 < 1 := lt_of_le_of_ne hle hne
        cases hb : u.1
        · rw [hb] at hlt; exact hF ⟨hlt, u, hu, v, hv, ⟨hdrop, hk, hc, hb⟩, hz⟩
        · rw [hb] at hlt; exact hT ⟨hlt, u, hu, v, hv, ⟨hdrop, hk, hc, hb⟩, hz⟩
      unfold qT; rw [if_pos hdrop, if_neg hk, if_pos hc, hl, one_mul]
  rw [sum_congr rfl fun u hu => sum_congr rfl fun v hv => heq u hu v hv]
  exact hL0

end ErasedChart

end X1362
