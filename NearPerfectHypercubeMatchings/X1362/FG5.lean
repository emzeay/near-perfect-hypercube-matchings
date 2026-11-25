import X1362.FG4

/-!
# Fixed guards, part 5: the exactly balanced fixed part

`X1362-proof.md` l. 2886–2977. From an erased chart `C` with `k` old holes of
each parity (only the matching of `C` is used), we construct the erased set
`Om = Om₁ ∪ Om₂ ∪ P`:

1. `Om₁`: the columns of `2m` guard groups chosen by `select_cols`
   (footprint load `≤ Θ₁` at every tag);
2. `Om₂`: individual hole columns of the larger shore, again by
   `select_cols` (load `≤ Θ₂`), equalizing the active hole counts;
3. `P`: fully covered padding columns of the needed projected sign, pairwise
   non-conflicting (load `≤ 3`), cancelling the slab imbalance.

Guard holes get arms chosen so that `m` switches of each sign are available;
the other fixed holes use their cap arm. The result **`fixed_part`** is
packaged as `FixedPart`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

open Classical in
/-- **The fixed part** (`X1362-proof.md` l. 2918–2977): the erased set `Om`,
the arms of the fixed holes, and the guard holes `Sw` available for switching. -/
structure FixedPart (m : ℕ) (θd : ℝ) (Om : Finset (Cube d)) (arm : Lab d → Lab d)
    (Sw : Finset (Lab d)) : Prop where
  card_le : Om.card ≤ 50 * m
  holes_eq : (univ.filter fun v => (C.withOm Om).Hole v ∧ lpar v = 0).card =
    (univ.filter fun v => (C.withOm Om).Hole v ∧ lpar v = 1).card
  nbr_le : ∀ v : Lab d,
    ((univ.filter fun i : Fin d => flip i v.2 ∈ Om ∪ (C.withOm Om).PO).card : ℝ) ≤ θd
  arm_mem : ∀ u ∈ C.fixedH Om, (arm u = cap u ∨ arm u = C.rrcv u) ∧ (arm u).2 ∈ Om ∧ C.Cov (arm u)
  arm_inj : Set.InjOn arm (C.fixedH Om)
  bal0 : C.imb Om arm false = 0
  bal1 : C.imb Om arm true = 0
  sw_sub : Sw ⊆ C.fixedH Om
  sw_mem : ∀ u ∈ Sw, (cap u).2 ∈ Om ∧ (C.rrcv u).2 ∈ Om
  sw_eff : ∀ A ⊆ Sw, C.imb Om (C.switchA arm A) false = ∑ u ∈ A, C.swEff arm u ∧
    C.imb Om (C.switchA arm A) true = - ∑ u ∈ A, C.swEff arm u
  sw_pos : m ≤ (Sw.filter fun u => C.swEff arm u = 1).card
  sw_neg : m ≤ (Sw.filter fun u => C.swEff arm u = -1).card

open Classical in
/-- Active holes plus fixed holes of a parity are all old holes of it. -/
lemma card_hole_add (Om : Finset (Cube d)) (e : ZMod 2) :
    (univ.filter fun v => (C.withOm Om).Hole v ∧ lpar v = e).card +
      ((C.fixedH Om).filter fun u => lpar u = e).card =
    (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = e).card := by
  rw [← card_filter_add_card_filter_not (s := univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = e)
    (fun v => v.2 ∉ Om)]
  congr 2
  · ext v; simp only [mem_filter, mem_univ, true_and, withOm_hole]; tauto
  · ext v; simp only [mem_filter, mem_univ, true_and, mem_fixedH]; tauto

open Classical in
/-- Stage 2: hole columns of one parity outside `Om₁`. -/
lemma stage2 (hd : 0 < d) (k : ℕ) (Om₁ : Finset (Cube d)) (e : ZMod 2)
    (hk : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = e).card = k)
    {ρ Θ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hs : 0 < Θ - 3 - ρ * (3 * d))
    (hX : 3 * d * exp (-2 * (Θ - 3 - ρ * (3 * d)) ^ 2 / (3 * (3 * d))) ≤ 1 / 2)
    (n : ℕ) (hn : (n : ℝ) ≤ ρ * (k - (C.fixedH Om₁).card) / 2) :
    ∃ S : Finset (Cube d), Disjoint S Om₁ ∧ S.card = n ∧
      (∀ t ∈ S, ∃ u, ¬ C.Cov u ∧ lpar u = e ∧ u.2 = t) ∧
      ∀ t, ((C.foot S ∩ nbr t).card : ℝ) ≤ Θ := by
  classical
  set L := univ.filter fun u : Lab d => ¬ C.Cov u ∧ lpar u = e ∧ u.2 ∉ Om₁
  set K := L.image Prod.snd
  have hL : k ≤ L.card + (C.fixedH Om₁).card := by
    rw [← hk]
    refine (card_le_card ?_).trans (card_union_le L (C.fixedH Om₁))
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    by_cases h : v.2 ∈ Om₁
    · exact mem_union_right _ ((C.mem_fixedH).mpr ⟨hv.1, h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hv.1, hv.2, h⟩)
  have hK : K.card = L.card := card_image_of_injOn fun u hu w hw h =>
    C.oh_same_tag (mem_filter.mp hu).2.1 (mem_filter.mp hw).2.1 h
  have hKr : (k : ℝ) - (C.fixedH Om₁).card ≤ K.card := by
    have : k ≤ K.card + (C.fixedH Om₁).card := by omega
    have : (k : ℝ) ≤ K.card + (C.fixedH Om₁).card := by exact_mod_cast this
    linarith
  obtain ⟨S, hSK, hSc, hload⟩ := C.select_cols K (fun t => {t}) (fun c _ c' _ h => by
      rw [disjoint_singleton]; exact h) (g := 1) (Θ := Θ) one_pos (fun c _ => by rw [card_singleton]) hd h0 h1
    (by push_cast; linarith) (by push_cast; linarith) n (by nlinarith)
  refine ⟨S, ?_, hSc, ?_, ?_⟩
  · rw [disjoint_left]; intro t ht htO
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (hSK ht)
    exact (mem_filter.mp hu).2.2.2 htO
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (hSK ht)
    exact ⟨u, (mem_filter.mp hu).2.1, (mem_filter.mp hu).2.2.1, rfl⟩
  · intro t
    have hS1 : S = S.biUnion fun c => ({c} : Finset (Cube d)) := by ext c; simp
    rw [hS1]
    exact (C.card_foot_biUnion_le S _ t).trans (hload t)

/-- The fixed holes of a set of hole columns of parity `e`. -/
lemma fixedH_stage2 {S : Finset (Cube d)} {e : ZMod 2}
    (hS : ∀ t ∈ S, ∃ u, ¬ C.Cov u ∧ lpar u = e ∧ u.2 = t) :
    (C.fixedH S).card = S.card ∧ ∀ u ∈ C.fixedH S, lpar u = e := by
  have hpar : ∀ u ∈ C.fixedH S, lpar u = e := by
    intro u hu
    obtain ⟨hc, ht⟩ := (C.mem_fixedH).mp hu
    obtain ⟨w, hw, hwe, hwt⟩ := hS _ ht
    rw [C.oh_same_tag hc hw hwt.symm]; exact hwe
  refine ⟨?_, hpar⟩
  refine card_nbij Prod.snd (fun u hu => ((C.mem_fixedH).mp hu).2) (fun u hu w hw h =>
    C.oh_same_tag ((C.mem_fixedH).mp hu).1 ((C.mem_fixedH).mp hw).1 h) ?_
  intro t ht
  obtain ⟨u, hu, -, rfl⟩ := hS t ht
  exact ⟨u, (C.mem_fixedH).mpr ⟨hu, ht⟩, rfl⟩

lemma fixedH_union (A B : Finset (Cube d)) : C.fixedH (A ∪ B) = C.fixedH A ∪ C.fixedH B := by
  ext v; simp only [mem_union, mem_fixedH]; tauto

lemma fixedH_pad {P : Finset (Cube d)} (hP : ∀ t ∈ P, C.Cov (false, t) ∧ C.Cov (true, t)) :
    C.fixedH P = ∅ := by
  ext v
  simp only [mem_fixedH, notMem_empty, iff_false, not_and]
  intro hc hv
  obtain ⟨b, t⟩ := v
  cases b
  · exact hc (hP t hv).1
  · exact hc (hP t hv).2

lemma swEff_cases {arm : Lab d → Lab d} {u : Lab d} (hu : ¬ C.Cov u)
    (h : arm u = cap u ∨ arm u = C.rrcv u) : C.swEff arm u = 1 ∨ C.swEff arm u = -1 := by
  rcases h with h | h
  · rw [C.swEff_cap hu h]; exact eS_cases u
  · rw [C.swEff_rrcv hu h]; rcases eS_cases u with h' | h' <;> rw [h'] <;> simp

set_option maxHeartbeats 2000000 in
open Classical in
/-- **Fixed guards and an exactly balanced fixed part.** -/
theorem fixed_part (hd : 1 ≤ d) (k : ℕ)
    (hk0 : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 0).card = k)
    (hk1 : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 1).card = k)
    (m : ℕ) (hmk : 4 * m ≤ k) {ρ₁ Θ₁ ρ₂ Θ₂ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₁' : ρ₁ ≤ 1) (hs₁ : 0 < Θ₁ - 9 - ρ₁ * (3 * d))
    (hX₁ : 9 * d * exp (-2 * (Θ₁ - 9 - ρ₁ * (3 * d)) ^ 2 / (9 * (3 * d))) ≤ 1 / 2)
    (hm₁ : (2 * m : ℝ) ≤ ρ₁ * k / 2)
    (hρ₂ : 0 ≤ ρ₂) (hρ₂' : ρ₂ ≤ 1) (hs₂ : 0 < Θ₂ - 3 - ρ₂ * (3 * d))
    (hX₂ : 3 * d * exp (-2 * (Θ₂ - 3 - ρ₂ * (3 * d)) ^ 2 / (3 * (3 * d))) ≤ 1 / 2)
    (hm₂ : (4 * m : ℝ) ≤ ρ₂ * (k - 4 * m) / 2)
    (hpad : 40 * m * (9 * d ^ 2 + 1) + 2 * k + 10 * m ≤ 2 ^ (d - 1)) :
    ∃ Om arm Sw, C.FixedPart m (Θ₁ + Θ₂ + 3) Om arm Sw := by
  have hd0 : 0 < d := hd
  have hk0' : ∀ e : ZMod 2, (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = e).card = k := by
    intro e; rcases ZMod2_eq_zero_or_one e with rfl | rfl
    · exact hk0
    · exact hk1
  /- Stage 1: guard groups. -/
  have hgK := C.card_gK_ge k hk0 hk1
  obtain ⟨S₁, hS₁K, hS₁c, hload₁⟩ := C.select_cols C.gK C.gcol C.gcol_disj (g := 3) (Θ := Θ₁) (by norm_num)
    (fun g _ => C.card_gcol_le g) hd0 hρ₁ hρ₁' (by push_cast; linarith) (by push_cast; norm_num at hX₁ ⊢; linarith)
    (2 * m) (by
      have : (k : ℝ) ≤ C.gK.card := by exact_mod_cast hgK
      push_cast; nlinarith)
  set Om₁ := S₁.biUnion C.gcol with hOm₁
  set H₁ := C.fixedH Om₁ with hH₁
  have hH₁lo : 2 * m ≤ H₁.card := by
    have h : S₁.card ≤ H₁.card := C.card_fixedH_groups_ge hS₁K
    omega
  have hH₁hi : H₁.card ≤ 4 * m := by
    have h : H₁.card ≤ 2 * S₁.card := C.card_fixedH_groups_le hS₁K
    omega
  have hOm₁c : Om₁.card ≤ 6 * m := by
    have h : Om₁.card ≤ 3 * S₁.card := C.card_gcols_le S₁
    omega
  obtain ⟨B, hBH, hBc⟩ := exists_subset_card_eq (show m ≤ H₁.card by omega)
  /- Stage 2: equalize hole parities. -/
  obtain ⟨e, he⟩ : ∃ e : ZMod 2, (H₁.filter fun u => lpar u = e).card ≤
      (H₁.filter fun u => lpar u = e + 1).card := by
    by_cases h : (H₁.filter fun u => lpar u = 0).card ≤ (H₁.filter fun u => lpar u = 0 + 1).card
    · exact ⟨0, h⟩
    · refine ⟨1, ?_⟩
      have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this]; simp only [zero_add] at h; omega
  set a := (H₁.filter fun u => lpar u = e).card
  set b := (H₁.filter fun u => lpar u = e + 1).card
  have hab : a + b = H₁.card := by
    have := card_filter_add_card_filter_not (s := H₁) (fun u => lpar u = e)
    have e1 : H₁.filter (fun u => ¬ lpar u = e) = H₁.filter fun u => lpar u = e + 1 := by
      congr 1; ext u
      rcases ZMod2_eq_zero_or_one (lpar u) with h | h <;> rcases ZMod2_eq_zero_or_one e with h' | h' <;>
        rw [h, h'] <;> decide
    rw [e1] at this; exact this
  obtain ⟨S₂, hS₂d, hS₂c, hS₂h, hload₂⟩ := C.stage2 hd0 k Om₁ e (hk0' e) hρ₂ hρ₂' hs₂ hX₂ (b - a) (by
      have h1 : ((b - a : ℕ) : ℝ) ≤ 4 * m := by
        have : b - a ≤ 4 * m := by omega
        exact_mod_cast this
      have h2 : (k : ℝ) - 4 * m ≤ k - H₁.card := by
        have : (H₁.card : ℝ) ≤ 4 * m := by exact_mod_cast hH₁hi
        linarith
      have h3 : (0 : ℝ) ≤ k - 4 * m := by
        have : ((4 * m : ℕ) : ℝ) ≤ k := by exact_mod_cast hmk
        push_cast at this; linarith
      nlinarith)
  obtain ⟨hH₂c, hH₂p⟩ := C.fixedH_stage2 hS₂h
  set Om₁₂ := Om₁ ∪ S₂ with hOm₁₂
  have hOm₁₂c : Om₁₂.card ≤ 10 * m := by
    have : Om₁₂.card ≤ Om₁.card + S₂.card := card_union_le _ _
    omega
  have hH₁₂ : C.fixedH Om₁₂ = H₁ ∪ C.fixedH S₂ := C.fixedH_union _ _
  have hdisj₁₂ : Disjoint H₁ (C.fixedH S₂) := by
    rw [disjoint_left]; intro u h1 h2
    exact disjoint_left.mp hS₂d ((C.mem_fixedH).mp h2).2 ((C.mem_fixedH).mp h1).2
  /- Arms. -/
  set arm : Lab d → Lab d := fun u =>
    if u ∈ H₁ then (if (u ∈ B ↔ eS u = 1) then cap u else C.rrcv u) else cap u with harm_def
  have harm_cases : ∀ u, arm u = cap u ∨ arm u = C.rrcv u := by
    intro u; simp only [harm_def]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hH₁mem : ∀ u ∈ H₁, ¬ C.Cov u ∧ (cap u).2 ∈ Om₁ ∧ (C.rrcv u).2 ∈ Om₁ := by
    intro u hu
    obtain ⟨hc, ht⟩ := (C.mem_fixedH).mp hu
    have hg : C.gtag u ∈ S₁ := (C.oh_mem_biUnion hS₁K hc).mp ht
    exact ⟨hc, ht, mem_biUnion.mpr ⟨_, hg, C.gtag_mem_gcol _⟩⟩
  have harm_tag : ∀ u ∈ C.fixedH Om₁₂, (arm u).2 ∈ Om₁₂ := by
    intro u hu
    by_cases h1 : u ∈ H₁
    · obtain ⟨-, h2, h3⟩ := hH₁mem u h1
      rcases harm_cases u with h | h <;> rw [h]
      · exact mem_union_left _ h2
      · exact mem_union_left _ h3
    · have : arm u = cap u := by simp only [harm_def, if_neg h1]
      rw [this]; exact ((C.mem_fixedH).mp hu).2
  /- Stage 3: padding. -/
  set I := C.imb Om₁₂ arm false
  have hI : |I| ≤ 40 * m := by
    have := C.abs_imb_le Om₁₂ arm false
    have h' : ((Om₁₂.card : ℕ) : ℤ) ≤ 10 * m := by exact_mod_cast hOm₁₂c
    linarith
  set σ : ℤ := if I ≤ 0 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by simp only [σ]; split_ifs <;> simp
  have hIn : I.natAbs ≤ 40 * m := by
    have : (I.natAbs : ℤ) ≤ 40 * m := by rw [Int.natCast_natAbs]; exact hI
    exact_mod_cast this
  have hOH : C.OH.card ≤ 2 * k := (C.card_OH k hk0 hk1).le
  obtain ⟨P, hPc, hPd, hPcov, hPsg, hload₃⟩ := C.exists_pad hd Om₁₂ k hOH hσ I.natAbs (by
    have : I.natAbs * (9 * d ^ 2 + 1) ≤ 40 * m * (9 * d ^ 2 + 1) := Nat.mul_le_mul_right _ hIn
    omega)
  set Om := Om₁₂ ∪ P with hOm
  have hfixed : C.fixedH Om = C.fixedH Om₁₂ := by
    rw [hOm, C.fixedH_union, C.fixedH_pad hPcov, union_empty]
  have hdP : Disjoint Om₁₂ P := hPd.symm
  -- fixed hole parity counts
  have hcnt : ∀ e' : ZMod 2, ((C.fixedH Om).filter fun u => lpar u = e').card =
      (H₁.filter fun u => lpar u = e').card + ((C.fixedH S₂).filter fun u => lpar u = e').card := by
    intro e'
    rw [hfixed, hH₁₂, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj₁₂)]
  have hS₂e : ((C.fixedH S₂).filter fun u => lpar u = e).card = b - a := by
    rw [filter_true_of_mem (fun u hu => hH₂p u hu), hH₂c, hS₂c]
  have hS₂e' : ((C.fixedH S₂).filter fun u => lpar u = e + 1).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu h
    rw [hH₂p u hu] at h
    have : e = e + 1 := h
    rcases ZMod2_eq_zero_or_one e with h' | h' <;> rw [h'] at this <;> exact absurd this (by decide)
  have hbal : ((C.fixedH Om).filter fun u => lpar u = e).card =
      ((C.fixedH Om).filter fun u => lpar u = e + 1).card := by
    rw [hcnt, hcnt, hS₂e, hS₂e']; omega
  have hbal01 : ((C.fixedH Om).filter fun u => lpar u = 0).card =
      ((C.fixedH Om).filter fun u => lpar u = 1).card := by
    rcases ZMod2_eq_zero_or_one e with rfl | rfl
    · exact hbal
    · have : (1 : ZMod 2) + 1 = 0 := by decide
      rw [this] at hbal; exact hbal.symm
  have hsg0 : ∑ u ∈ C.fixedH Om, sg u = 0 := by rw [sum_sg, hbal01]; ring
  -- arms on the final set
  have harm_tag' : ∀ u ∈ C.fixedH Om, (arm u).2 ∈ Om := fun u hu =>
    mem_union_left _ (harm_tag u (hfixed ▸ hu))
  have hlpar : ∀ u, ¬ C.Cov u → ∀ r, (r = cap u ∨ r = C.rrcv u) → lpar r = lpar u + 1 := by
    intro u hu r hr
    rcases hr with rfl | rfl
    · exact lpar_cap' u
    · exact C.lpar_rrcv hu
  have hcov : ∀ u, ¬ C.Cov u → ∀ r, (r = cap u ∨ r = C.rrcv u) → C.Cov r := by
    intro u hu r hr
    rcases hr with rfl | rfl
    · exact C.cov_cap_of_not_cov hu
    · exact C.cov_rrcv hu
  -- the balance
  have hb0 : C.imb Om arm false = 0 := by
    rw [hOm, C.imb_union hdP, C.imb_pad hPcov, sum_congr rfl hPsg, sum_const, hPc, nsmul_eq_mul]
    simp only [σ, I]
    split_ifs with h
    · have : ((C.imb Om₁₂ arm false).natAbs : ℤ) = - C.imb Om₁₂ arm false := by
        rw [Int.natCast_natAbs, abs_of_nonpos h]
      rw [this]; ring
    · have : ((C.imb Om₁₂ arm false).natAbs : ℤ) = C.imb Om₁₂ arm false := by
        rw [Int.natCast_natAbs, abs_of_pos (not_le.mp h)]
      rw [this]; ring
  have hsum := C.imb_sum Om arm (fun u hu => hlpar u ((C.mem_fixedH).mp hu).1 _ (harm_cases u))
  -- the switches
  have hSw : H₁ ⊆ C.fixedH Om := by rw [hfixed, hH₁₂]; exact subset_union_left
  have hswv : ∀ u ∈ H₁, C.swEff arm u = if u ∈ B then 1 else -1 := by
    intro u hu
    have hc := (hH₁mem u hu).1
    by_cases hB : u ∈ B <;> rcases eS_cases u with he1 | he1
    · rw [C.swEff_cap hc (by simp only [harm_def, if_pos hu]; rw [if_pos (by tauto)]), he1, if_pos hB]
    · rw [C.swEff_rrcv hc (by simp only [harm_def, if_pos hu]; rw [if_neg (by rw [he1]; tauto)]), he1,
        if_pos hB]; norm_num
    · rw [C.swEff_rrcv hc (by simp only [harm_def, if_pos hu]; rw [if_neg (by rw [he1]; tauto)]), he1,
        if_neg hB]
    · rw [C.swEff_cap hc (by simp only [harm_def, if_pos hu]; rw [if_pos (by rw [he1]; tauto)]), he1,
        if_neg hB]
  refine ⟨Om, arm, H₁, ?_⟩
  exact {
    card_le := by
      have h1 : Om.card ≤ Om₁₂.card + P.card := card_union_le _ _
      omega
    holes_eq := by
      have h0 := C.card_hole_add Om 0
      have h1 := C.card_hole_add Om 1
      rw [hk0] at h0; rw [hk1] at h1
      omega
    nbr_le := by
      intro v
      have h1 := C.card_flip_le_foot Om v.2
      have h2 : C.foot Om = (C.foot Om₁ ∪ C.foot S₂) ∪ C.foot P := by
        rw [hOm, hOm₁₂, C.foot_union, C.foot_union]
      have hA : ((C.foot Om₁ ∩ nbr v.2).card : ℝ) ≤ Θ₁ :=
        (C.card_foot_biUnion_le S₁ C.gcol v.2).trans (hload₁ v.2)
      have hB' := hload₂ v.2
      have hC : ((C.foot P ∩ nbr v.2).card : ℝ) ≤ 3 := by exact_mod_cast hload₃ v.2
      have h3 : (C.foot Om ∩ nbr v.2).card ≤
          (C.foot Om₁ ∩ nbr v.2).card + (C.foot S₂ ∩ nbr v.2).card + (C.foot P ∩ nbr v.2).card := by
        rw [h2, union_inter_distrib_right, union_inter_distrib_right]
        exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have h4 : ((univ.filter fun i : Fin d => flip i v.2 ∈ Om ∪ (C.withOm Om).PO).card : ℝ) ≤
          (C.foot Om₁ ∩ nbr v.2).card + (C.foot S₂ ∩ nbr v.2).card + (C.foot P ∩ nbr v.2).card := by
        exact_mod_cast h1.trans h3
      linarith
    arm_mem := by
      intro u hu
      have hc := ((C.mem_fixedH).mp hu).1
      exact ⟨harm_cases u, harm_tag' u hu, hcov u hc _ (harm_cases u)⟩
    arm_inj := by
      intro u hu w hw h
      exact C.recv_inj ((C.mem_fixedH).mp hu).1 ((C.mem_fixedH).mp hw).1 (harm_cases u)
        (h ▸ harm_cases w)
    bal0 := hb0
    bal1 := by rw [hsg0, hb0] at hsum; linarith
    sw_sub := hSw
    sw_mem := by
      intro u hu
      obtain ⟨-, h2, h3⟩ := hH₁mem u hu
      exact ⟨mem_union_left _ (mem_union_left _ h2), mem_union_left _ (mem_union_left _ h3)⟩
    sw_eff := by
      intro A hA
      have h1 := C.imb_switch arm (hA.trans hSw) false
      rw [hb0, zero_add] at h1
      have h2 := C.imb_sum Om (C.switchA arm A) (fun u hu => by
        have hc := ((C.mem_fixedH).mp hu).1
        refine hlpar u hc _ ?_
        unfold switchA; split_ifs
        · exact C.oth_cases u
        · exact harm_cases u)
      rw [hsg0] at h2
      have h1' : C.imb Om (C.switchA arm A) false = ∑ u ∈ A, C.swEff arm u := by
        rw [h1]; rfl
      exact ⟨h1', by linarith⟩
    sw_pos := by
      have : H₁.filter (fun u => C.swEff arm u = 1) = B := by
        ext u
        simp only [mem_filter]
        constructor
        · rintro ⟨hu, h⟩
          rw [hswv u hu] at h
          by_contra hB; rw [if_neg hB] at h; norm_num at h
        · intro hB; exact ⟨hBH hB, by rw [hswv u (hBH hB), if_pos hB]⟩
      rw [this, hBc]
    sw_neg := by
      have : H₁.filter (fun u => C.swEff arm u = -1) = H₁ \ B := by
        ext u
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨hu, h⟩
          rw [hswv u hu] at h
          refine ⟨hu, fun hB => ?_⟩; rw [if_pos hB] at h; norm_num at h
        · rintro ⟨hu, hB⟩; exact ⟨hu, by rw [hswv u hu, if_neg hB]⟩
      rw [this, card_sdiff_of_subset hBH, hBc]
      omega }

end ErasedChart

end X1362
