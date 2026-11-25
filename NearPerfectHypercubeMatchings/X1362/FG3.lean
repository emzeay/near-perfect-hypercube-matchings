import X1362.FG2

/-!
# Fixed guards, part 3: the nominal slab imbalance of the fixed part

`X1362-proof.md` l. 2936–2942, 2963–2975, 3111–3121. Every old hole `u` in
an erased column (`fixedH`) carries an arm to a receiver `arm u` (its cap
receiver or its reflected receiver). The exposed flag of a fixed label is
`1 + 1_{hole} − (selected degree)`; the signed (even minus odd) sum of the
flags over the fixed labels of slab `s` is `imb C Om arm s`
(**`imb_eq_flag`**). Its definition separates the label part from one term
per hole, so

* it is additive over disjoint erased sets (**`imb_union`**);
* a fully covered padding column `t` adds `sg (false, t)` in slab `false`
  (**`imb_pad`**);
* the two slab imbalances sum to the signed fixed hole count
  (**`imb_sum`**), so they are opposite once the fixed holes are balanced;
* switching the arms of a set `A` of holes changes slab `false` by
  `∑_{u ∈ A} swEff` (**`imb_switch`**), where a switch from the cap to the
  reflected arm has effect `e u = ±1` and the reverse switch `−e u`
  (**`swEff_cap`**, **`swEff_rrcv`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

/-- The sign of a label: `+1` even, `−1` odd. -/
def sg (v : Lab d) : ℤ := if lpar v = 0 then 1 else -1

lemma sg_flipL (s : Option (Fin d)) (v : Lab d) : sg (flipL s v) = - sg v := by
  unfold sg; rw [lpar_flipL]
  rcases ZMod2_eq_zero_or_one (lpar v) with h | h <;> rw [h] <;> decide

lemma sg_cases (v : Lab d) : sg v = 1 ∨ sg v = -1 := by
  unfold sg; split_ifs <;> simp

lemma sg_col (t : Cube d) : sg ((true, t) : Lab d) = - sg ((false, t) : Lab d) := by
  have : ((true, t) : Lab d) = flipL none (false, t) := rfl
  rw [this, sg_flipL]

/-- The contribution of a hole with its arm to slab `s`. -/
def term (s : Bool) (u r : Lab d) : ℤ := (if u.1 = s then sg u else 0) + (if r.1 = s then sg r else 0)

/-- The signed switching effect of a hole: `+1` or `−1`. -/
def eS (u : Lab d) : ℤ := if u.1 = false then sg u else - sg u

lemma eS_cases (u : Lab d) : eS u = 1 ∨ eS u = -1 := by
  unfold eS; rcases sg_cases u with h | h <;> split_ifs <;> simp [h]

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
/-- The fixed labels of slab `s`. -/
noncomputable def flab (Om : Finset (Cube d)) (s : Bool) : Finset (Lab d) :=
  univ.filter fun v : Lab d => v.2 ∈ Om ∧ v.1 = s

open Classical in
/-- **The nominal slab imbalance of the fixed part.** -/
noncomputable def imb (Om : Finset (Cube d)) (arm : Lab d → Lab d) (s : Bool) : ℤ :=
  (∑ v ∈ flab Om s, sg v * (1 + if C.Cov v then 0 else 1)) - ∑ u ∈ C.fixedH Om, term s u (arm u)

open Classical in
/-- The selected degree of a label in the fixed arms. -/
noncomputable def selDeg (Om : Finset (Cube d)) (arm : Lab d → Lab d) (v : Lab d) : ℤ :=
  (if v ∈ C.fixedH Om then 1 else 0) + (((C.fixedH Om).filter fun u => arm u = v).card : ℤ)

lemma mem_flab {Om : Finset (Cube d)} {s : Bool} {v : Lab d} : v ∈ flab Om s ↔ v.2 ∈ Om ∧ v.1 = s := by
  classical simp [flab]

open Classical in
/-- **The imbalance is the signed sum of the exposed flags.** -/
theorem imb_eq_flag (Om : Finset (Cube d)) (arm : Lab d → Lab d) (s : Bool)
    (harm : ∀ u ∈ C.fixedH Om, (arm u).2 ∈ Om) :
    C.imb Om arm s = ∑ v ∈ flab Om s, sg v * (1 + (if C.Cov v then 0 else 1) - C.selDeg Om arm v) := by
  unfold imb selDeg
  have h1 : ∑ v ∈ flab Om s, sg v * (if v ∈ C.fixedH Om then 1 else 0) =
      ∑ u ∈ C.fixedH Om, (if u.1 = s then sg u else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, ← sum_filter]
    congr 1; ext v
    simp only [mem_filter, mem_flab, mem_fixedH]; tauto
  have h2 : ∑ v ∈ flab Om s, sg v * (((C.fixedH Om).filter fun u => arm u = v).card : ℤ) =
      ∑ u ∈ C.fixedH Om, (if (arm u).1 = s then sg (arm u) else 0) := by
    have : ∀ v, sg v * (((C.fixedH Om).filter fun u => arm u = v).card : ℤ) =
        ∑ u ∈ C.fixedH Om, if arm u = v then sg v else 0 := by
      intro v; rw [card_eq_sum_ones, Nat.cast_sum, mul_sum, sum_filter]
      refine sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun u hu => ?_
    rw [sum_ite_eq]
    have : arm u ∈ flab Om s ↔ (arm u).1 = s := by
      rw [mem_flab]; exact ⟨fun h => h.2, fun h => ⟨harm u hu, h⟩⟩
    by_cases h : (arm u).1 = s
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
  have e : ∀ v, sg v * (1 + (if C.Cov v then 0 else 1) -
      ((if v ∈ C.fixedH Om then 1 else 0) + (((C.fixedH Om).filter fun u => arm u = v).card : ℤ))) =
      sg v * (1 + if C.Cov v then 0 else 1) - sg v * (if v ∈ C.fixedH Om then 1 else 0) -
        sg v * (((C.fixedH Om).filter fun u => arm u = v).card : ℤ) := by intro v; ring
  simp only [e, sum_sub_distrib, h1, h2, term, sum_add_distrib]
  ring

open Classical in
/-- **Additivity** over disjoint erased sets. -/
theorem imb_union {A B : Finset (Cube d)} (hAB : Disjoint A B) (arm : Lab d → Lab d) (s : Bool) :
    C.imb (A ∪ B) arm s = C.imb A arm s + C.imb B arm s := by
  unfold imb
  have e1 : flab (A ∪ B) s = flab A s ∪ flab B s := by
    ext v; simp only [mem_union, mem_flab]; tauto
  have d1 : Disjoint (flab A s) (flab B s) := by
    rw [disjoint_left]; intro v h1 h2
    exact disjoint_left.mp hAB ((mem_flab).mp h1).1 ((mem_flab).mp h2).1
  have e2 : C.fixedH (A ∪ B) = C.fixedH A ∪ C.fixedH B := by
    ext v; simp only [mem_union, mem_fixedH]; tauto
  have d2 : Disjoint (C.fixedH A) (C.fixedH B) := by
    rw [disjoint_left]; intro v h1 h2
    exact disjoint_left.mp hAB ((C.mem_fixedH).mp h1).2 ((C.mem_fixedH).mp h2).2
  rw [e1, e2, sum_union d1, sum_union d2]
  ring

open Classical in
/-- **Padding columns.** -/
theorem imb_pad {P : Finset (Cube d)} (hP : ∀ t ∈ P, C.Cov (false, t) ∧ C.Cov (true, t))
    (arm : Lab d → Lab d) : C.imb P arm false = ∑ t ∈ P, sg ((false, t) : Lab d) := by
  unfold imb
  have e1 : C.fixedH P = ∅ := by
    ext v
    simp only [mem_fixedH, notMem_empty, iff_false, not_and]
    intro hc hv
    obtain ⟨b, t⟩ := v
    cases b
    · exact hc (hP t hv).1
    · exact hc (hP t hv).2
  have e2 : flab P false = P.image fun t => ((false, t) : Lab d) := by
    ext v
    simp only [mem_flab, mem_image]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨v.2, h1, Prod.ext h2.symm rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨ht, rfl⟩
  rw [e1, sum_empty, sub_zero, e2, sum_image (fun a _ b _ h => (Prod.ext_iff.mp h).2)]
  refine sum_congr rfl fun t ht => ?_
  rw [if_pos (hP t ht).1]; ring

open Classical in
/-- **The two slab imbalances sum to the signed fixed hole count.** -/
theorem imb_sum (Om : Finset (Cube d)) (arm : Lab d → Lab d)
    (harm : ∀ u ∈ C.fixedH Om, lpar (arm u) = lpar u + 1) :
    C.imb Om arm false + C.imb Om arm true = ∑ u ∈ C.fixedH Om, sg u := by
  unfold imb
  set L := univ.filter fun v : Lab d => v.2 ∈ Om
  set f : Lab d → ℤ := fun v => sg v * (1 + if C.Cov v then 0 else 1)
  have hsplit : ∑ v ∈ flab Om false, f v + ∑ v ∈ flab Om true, f v = ∑ v ∈ L, f v := by
    rw [← sum_filter_add_sum_filter_not L (fun v => v.1 = false)]
    congr 1
    · congr 1; ext v; simp [L, mem_flab]
    · congr 1; ext v; simp [L, mem_flab]
  have hL : L = (univ : Finset Bool) ×ˢ Om := by ext v; simp [L]
  have hlab : ∑ v ∈ L, sg v = 0 := by
    rw [hL, sum_product, Fintype.sum_bool, ← sum_add_distrib]
    exact sum_eq_zero fun t _ => by rw [sg_col]; ring
  have hhole : ∑ v ∈ L, sg v * (if C.Cov v then 0 else 1) = ∑ u ∈ C.fixedH Om, sg u := by
    have e : ∀ x, sg x * (if C.Cov x then 0 else 1) = if ¬ C.Cov x then sg x else 0 := fun x => by
      split_ifs <;> simp_all
    simp only [e]
    rw [← sum_filter]
    congr 1; ext v; simp [L, mem_fixedH, and_comm]
  have hf : ∑ v ∈ L, f v = ∑ u ∈ C.fixedH Om, sg u := by
    simp only [f, mul_add, mul_one, sum_add_distrib, hlab, hhole, zero_add]
  have hterm : ∀ u ∈ C.fixedH Om, term false u (arm u) + term true u (arm u) = 0 := by
    intro u hu
    have hs : sg (arm u) = - sg u := by
      unfold sg; rw [harm u hu]
      rcases ZMod2_eq_zero_or_one (lpar u) with h | h <;> rw [h] <;> decide
    unfold term
    rw [hs]
    cases u.1 <;> cases (arm u).1 <;> simp
  have : ∑ u ∈ C.fixedH Om, term false u (arm u) + ∑ u ∈ C.fixedH Om, term true u (arm u) = 0 := by
    rw [← sum_add_distrib]; exact sum_eq_zero hterm
  linarith

/-- The signed fixed hole count. -/
lemma sum_sg (s : Finset (Lab d)) :
    ∑ u ∈ s, sg u = ((s.filter fun u => lpar u = 0).card : ℤ) - (s.filter fun u => lpar u = 1).card := by
  classical
  rw [← sum_filter_add_sum_filter_not s (fun u => lpar u = 0)]
  have e : s.filter (fun u => ¬ lpar u = 0) = s.filter fun u => lpar u = 1 := by
    congr 1; ext u
    rcases ZMod2_eq_zero_or_one (lpar u) with h | h <;> rw [h] <;> decide
  have a1 : ∑ u ∈ s.filter (fun u => lpar u = 0), sg u = ∑ _u ∈ s.filter (fun u => lpar u = 0), (1 : ℤ) :=
    sum_congr rfl fun u hu => by simp [sg, (mem_filter.mp hu).2]
  have a2 : ∑ u ∈ s.filter (fun u => lpar u = 1), sg u = ∑ _u ∈ s.filter (fun u => lpar u = 1), (-1 : ℤ) :=
    sum_congr rfl fun u hu => by simp [sg, (mem_filter.mp hu).2]
  rw [e, a1, a2]
  simp; ring

/-! ## Switching -/

/-- The other arm of a hole. -/
noncomputable def oth (arm : Lab d → Lab d) (u : Lab d) : Lab d :=
  if arm u = cap u then C.rrcv u else cap u

/-- Switch the arms of the holes in `A`. -/
noncomputable def switchA (arm : Lab d → Lab d) (A : Finset (Lab d)) : Lab d → Lab d :=
  fun u => if u ∈ A then C.oth arm u else arm u

/-- The effect of switching one hole on slab `false`. -/
noncomputable def swEff (arm : Lab d → Lab d) (u : Lab d) : ℤ :=
  term false u (arm u) - term false u (C.oth arm u)

open Classical in
/-- **Switching changes the imbalance additively.** -/
theorem imb_switch {Om : Finset (Cube d)} (arm : Lab d → Lab d) {A : Finset (Lab d)}
    (hA : A ⊆ C.fixedH Om) (s : Bool) :
    C.imb Om (C.switchA arm A) s =
      C.imb Om arm s + ∑ u ∈ A, (term s u (arm u) - term s u (C.oth arm u)) := by
  unfold imb
  have : ∑ u ∈ C.fixedH Om, term s u (C.switchA arm A u) =
      ∑ u ∈ C.fixedH Om, term s u (arm u) -
        ∑ u ∈ C.fixedH Om, (if u ∈ A then term s u (arm u) - term s u (C.oth arm u) else 0) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold switchA; split_ifs <;> ring
  rw [this, sum_ite_mem, inter_eq_right.mpr hA]
  ring

lemma lpar_cap' (u : Lab d) : lpar (cap u) = lpar u + 1 := lpar_flipL _ _

lemma sg_cap (u : Lab d) : sg (cap u) = - sg u := sg_flipL _ _

lemma sg_rrcv {u : Lab d} (hu : ¬ C.Cov u) : sg (C.rrcv u) = - sg u := by
  obtain ⟨i, hi⟩ := C.rrcv_eq hu; rw [hi, sg_flipL]

lemma term_cap_sub {u : Lab d} (hu : ¬ C.Cov u) :
    term false u (cap u) - term false u (C.rrcv u) = eS u := by
  unfold term eS
  rw [sg_cap, C.sg_rrcv hu, C.rrcv_slab hu, cap_slab]
  cases u.1 <;> simp

lemma swEff_cap {arm : Lab d → Lab d} {u : Lab d} (hu : ¬ C.Cov u) (h : arm u = cap u) :
    C.swEff arm u = eS u := by
  unfold swEff oth; rw [if_pos h, h, C.term_cap_sub hu]

lemma swEff_rrcv {arm : Lab d → Lab d} {u : Lab d} (hu : ¬ C.Cov u) (h : arm u = C.rrcv u) :
    C.swEff arm u = - eS u := by
  unfold swEff oth
  rw [if_neg (by rw [h]; exact (C.cap_ne_rrcv hu hu).symm), h, ← C.term_cap_sub hu]; ring

lemma oth_cases {arm : Lab d → Lab d} (u : Lab d) : C.oth arm u = cap u ∨ C.oth arm u = C.rrcv u := by
  unfold oth; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The imbalance of a set of fixed holes is at most four per column. -/
theorem abs_imb_le (Om : Finset (Cube d)) (arm : Lab d → Lab d) (s : Bool) :
    |C.imb Om arm s| ≤ 4 * Om.card := by
  classical
  unfold imb
  have hfl : (flab Om s).card ≤ Om.card := by
    refine card_le_card_of_injOn Prod.snd (fun v hv => ((mem_flab).mp hv).1) ?_
    intro v hv w hw h
    exact Prod.ext (((mem_flab).mp hv).2.trans ((mem_flab).mp hw).2.symm) h
  have hfx := C.card_fixedH_le Om
  have h1 : |∑ v ∈ flab Om s, sg v * (1 + if C.Cov v then 0 else 1)| ≤ 2 * (flab Om s).card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ flab Om s, |sg v * (1 + if C.Cov v then 0 else 1)| ≤ ∑ _v ∈ flab Om s, (2 : ℤ) :=
          sum_le_sum fun v _ => by
            rcases sg_cases v with h | h <;> rw [h] <;> split_ifs <;> simp
      _ = 2 * (flab Om s).card := by rw [sum_const, nsmul_eq_mul]; ring
  have h2 : |∑ u ∈ C.fixedH Om, term s u (arm u)| ≤ 2 * (C.fixedH Om).card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ u ∈ C.fixedH Om, |term s u (arm u)| ≤ ∑ _u ∈ C.fixedH Om, (2 : ℤ) :=
          sum_le_sum fun u _ => by
            unfold term
            rcases sg_cases u with h | h <;> rcases sg_cases (arm u) with h' | h' <;>
              rw [h, h'] <;> split_ifs <;> simp
      _ = 2 * (C.fixedH Om).card := by rw [sum_const, nsmul_eq_mul]; ring
  have := abs_sub _ _ |>.trans (add_le_add h1 h2)
  have hfl' : ((flab Om s).card : ℤ) ≤ Om.card := by exact_mod_cast hfl
  have hfx' : ((C.fixedH Om).card : ℤ) ≤ Om.card := by exact_mod_cast hfx
  linarith

end ErasedChart

end X1362
