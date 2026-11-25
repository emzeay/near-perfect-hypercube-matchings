import X1362.FG1

/-!
# Fixed guards, part 2: guard groups

`X1362-proof.md` l. 2920–2936. For an old hole `u` (an uncovered label),
the cap receiver `cap u` is covered with a transverse old mate
`v = mate (cap u)`, and the reflected receiver `rrcv u = cap v` is covered.
All cap and reflected receivers are distinct (**`recv_inj`**). The column
`gtag u = v.2` contains no hole (**`gcol_no_hole`**). Grouping it with the
(one or two) hole columns attached to it gives the guard groups `gcol g`,
`g ∈ gK`: disjoint (**`gcol_disj`**), of at most three columns
(**`card_gcol_le`**), and at least `k` of them when there are `k` holes
per parity (**`card_gK_ge`**). Both arms of a hole lie in its group.
-/

namespace X1362

open Finset

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

/-- The reflected receiver of an old hole. -/
noncomputable def rrcv (u : Lab d) : Lab d := cap (C.mate (cap u))

/-- The group tag of an old hole: the column of the old mate of its cap receiver. -/
noncomputable def gtag (u : Lab d) : Cube d := (C.mate (cap u)).2

@[simp] lemma rrcv_tag (u : Lab d) : (C.rrcv u).2 = C.gtag u := rfl
@[simp] lemma cap_tag (u : Lab d) : (cap u).2 = u.2 := rfl
@[simp] lemma cap_slab (u : Lab d) : (cap u).1 = !u.1 := rfl

lemma rrcv_eq {u : Lab d} (h : ¬ C.Cov u) : ∃ i, C.rrcv u = flipL (some i) u := by
  obtain ⟨i, hi⟩ := C.mdir_cap_of_not_cov h
  refine ⟨i, ?_⟩
  rw [rrcv, C.mate_eq_flip (C.cov_cap_of_not_cov h), hi]; simp [cap]

lemma rrcv_slab {u : Lab d} (h : ¬ C.Cov u) : (C.rrcv u).1 = u.1 := by
  obtain ⟨i, hi⟩ := C.rrcv_eq h; rw [hi]; rfl

lemma lpar_rrcv {u : Lab d} (h : ¬ C.Cov u) : lpar (C.rrcv u) = lpar u + 1 := by
  obtain ⟨i, hi⟩ := C.rrcv_eq h; rw [hi, lpar_flipL]

lemma cov_rrcv {u : Lab d} (h : ¬ C.Cov u) : C.Cov (C.rrcv u) := C.cov_reflected_of_not_cov h

lemma rrcv_inj {u w : Lab d} (hu : ¬ C.Cov u) (hw : ¬ C.Cov w) (h : C.rrcv u = C.rrcv w) : u = w := by
  have h1 : C.mate (cap u) = C.mate (cap w) := cap_inj h
  have h2 := congrArg C.mate h1
  rw [C.mate_mate (C.cov_cap_of_not_cov hu), C.mate_mate (C.cov_cap_of_not_cov hw)] at h2
  exact cap_inj h2

lemma cap_ne_rrcv {u w : Lab d} (hu : ¬ C.Cov u) (hw : ¬ C.Cov w) : cap u ≠ C.rrcv w := by
  intro h
  have : u = C.mate (cap w) := cap_inj h
  exact hu (this ▸ C.cov_mate (C.cov_cap_of_not_cov hw))

/-- **Receivers are distinct**, within and between the two kinds. -/
lemma recv_inj {u w r : Lab d} (hu : ¬ C.Cov u) (hw : ¬ C.Cov w) (h1 : r = cap u ∨ r = C.rrcv u)
    (h2 : r = cap w ∨ r = C.rrcv w) : u = w := by
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact cap_inj h2
  · exact absurd h2 (C.cap_ne_rrcv hu hw)
  · exact absurd h2.symm (C.cap_ne_rrcv hw hu)
  · exact C.rrcv_inj hu hw h2

/-- **The group column contains no hole.** -/
lemma gcol_no_hole {w x : Lab d} (hw : ¬ C.Cov w) (hx : ¬ C.Cov x) (ht : x.2 = C.gtag w) : False := by
  set a := C.mate (cap w)
  have ha : C.Cov a := C.cov_mate (C.cov_cap_of_not_cov hw)
  by_cases hb : x.1 = a.1
  · exact hx ((Prod.ext hb ht : x = a) ▸ ha)
  · have : x = cap a := by
      refine Prod.ext ?_ ht
      simp only [cap_slab]
      cases h1 : x.1 <;> cases h2 : a.1 <;> simp_all
    exact hx (this ▸ C.cov_rrcv hw)

open Classical in
/-- Old holes. -/
noncomputable def OH : Finset (Lab d) := univ.filter fun u => ¬ C.Cov u

lemma mem_OH {u : Lab d} : u ∈ C.OH ↔ ¬ C.Cov u := by classical simp [OH]

open Classical in
/-- Group tags. -/
noncomputable def gK : Finset (Cube d) := C.OH.image C.gtag

open Classical in
/-- The holes of a group. -/
noncomputable def gholes (g : Cube d) : Finset (Lab d) := C.OH.filter fun u => C.gtag u = g

open Classical in
/-- The columns of a guard group. -/
noncomputable def gcol (g : Cube d) : Finset (Cube d) := insert g ((C.gholes g).image Prod.snd)

lemma card_gholes_le (g : Cube d) : (C.gholes g).card ≤ 2 := by
  classical
  have := card_le_card_of_injOn (s := C.gholes g) (t := univ.filter fun v : Lab d => v.2 = g)
    (fun u => C.mate (cap u)) (by
      intro u hu
      simp only [gholes, coe_filter, Set.mem_ofPred_eq] at hu
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]; exact hu.2) (by
      intro u hu w hw h
      simp only [gholes, coe_filter, Set.mem_ofPred_eq, mem_OH] at hu hw
      have h2 := congrArg C.mate h
      simp only at h2
      rw [C.mate_mate (C.cov_cap_of_not_cov hu.1), C.mate_mate (C.cov_cap_of_not_cov hw.1)] at h2
      exact cap_inj h2)
  rwa [card_column] at this

lemma card_gcol_le (g : Cube d) : (C.gcol g).card ≤ 3 := by
  classical
  unfold gcol
  have := card_insert_le g ((C.gholes g).image Prod.snd)
  have := card_image_le (s := C.gholes g) (f := Prod.snd)
  have := C.card_gholes_le g
  omega

lemma mem_gK {g : Cube d} : g ∈ C.gK ↔ ∃ u, ¬ C.Cov u ∧ C.gtag u = g := by
  classical simp [gK, mem_OH]

lemma mem_gcol {g y : Cube d} : y ∈ C.gcol g ↔ y = g ∨ ∃ u, ¬ C.Cov u ∧ C.gtag u = g ∧ u.2 = y := by
  classical
  simp only [gcol, mem_insert, mem_image, gholes, mem_filter, mem_OH]
  constructor
  · rintro (h | ⟨u, ⟨h1, h2⟩, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, h1, h2, h3⟩
  · rintro (h | ⟨u, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, ⟨h1, h2⟩, h3⟩

/-- An old hole lies in the group of its group tag. -/
lemma tag_mem_gcol {u : Lab d} (hu : ¬ C.Cov u) : u.2 ∈ C.gcol (C.gtag u) :=
  (C.mem_gcol).mpr (Or.inr ⟨u, hu, rfl, rfl⟩)

lemma gtag_mem_gcol (g : Cube d) : g ∈ C.gcol g := (C.mem_gcol).mpr (Or.inl rfl)

/-- An uncovered label in a group column is a hole of that group. -/
lemma oh_mem_gcol {g : Cube d} (hg : g ∈ C.gK) {x : Lab d} (hx : ¬ C.Cov x) (h : x.2 ∈ C.gcol g) :
    C.gtag x = g := by
  rcases (C.mem_gcol).mp h with h1 | ⟨u, hu, hug, hux⟩
  · obtain ⟨w, hw, rfl⟩ := (C.mem_gK).mp hg
    exact (C.gcol_no_hole hw hx h1).elim
  · rw [C.oh_same_tag hx hu hux.symm]; exact hug

/-- **Guard groups are disjoint.** -/
lemma gcol_disj : ∀ g ∈ C.gK, ∀ g' ∈ C.gK, g ≠ g' → Disjoint (C.gcol g) (C.gcol g') := by
  intro g hg g' hg' hne
  rw [disjoint_left]
  intro y h1 h2
  rcases (C.mem_gcol).mp h1 with rfl | ⟨u, hu, hug, rfl⟩
  · rcases (C.mem_gcol).mp h2 with h | ⟨w, hw, -, hwy⟩
    · exact hne h
    · obtain ⟨a, ha, rfl⟩ := (C.mem_gK).mp hg
      exact C.gcol_no_hole ha hw hwy
  · exact hne (hug.symm.trans (C.oh_mem_gcol hg' hu h2))

/-- Old holes with tag in a union of groups. -/
lemma oh_mem_biUnion {S : Finset (Cube d)} (hS : S ⊆ C.gK) {x : Lab d} (hx : ¬ C.Cov x) :
    x.2 ∈ S.biUnion C.gcol ↔ C.gtag x ∈ S := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨g, hg, h⟩; rw [C.oh_mem_gcol (hS hg) hx h]; exact hg
  · intro h; exact ⟨_, h, C.tag_mem_gcol hx⟩

open Classical in
/-- The old holes in erased columns (the fixed holes). -/
noncomputable def fixedH (Om : Finset (Cube d)) : Finset (Lab d) :=
  univ.filter fun u => ¬ C.Cov u ∧ u.2 ∈ Om

lemma mem_fixedH {Om : Finset (Cube d)} {u : Lab d} : u ∈ C.fixedH Om ↔ ¬ C.Cov u ∧ u.2 ∈ Om := by
  classical simp [fixedH]

/-- At most one fixed hole per erased column. -/
lemma card_fixedH_le (Om : Finset (Cube d)) : (C.fixedH Om).card ≤ Om.card := by
  refine card_le_card_of_injOn Prod.snd (fun u hu => ((C.mem_fixedH).mp hu).2) ?_
  intro u hu w hw h
  exact C.oh_same_tag ((C.mem_fixedH).mp hu).1 ((C.mem_fixedH).mp hw).1 h

lemma fixedH_groups {S : Finset (Cube d)} (hS : S ⊆ C.gK) :
    C.fixedH (S.biUnion C.gcol) = C.OH.filter fun u => C.gtag u ∈ S := by
  classical
  ext u
  rw [mem_fixedH, mem_filter, mem_OH]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, (C.oh_mem_biUnion hS h1).mp h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (C.oh_mem_biUnion hS h1).mpr h2⟩

/-- Every selected group has a hole. -/
lemma card_fixedH_groups_ge {S : Finset (Cube d)} (hS : S ⊆ C.gK) :
    S.card ≤ (C.fixedH (S.biUnion C.gcol)).card := by
  classical
  rw [C.fixedH_groups hS]
  refine le_trans (card_le_card (t := (C.OH.filter fun u => C.gtag u ∈ S).image C.gtag) ?_)
    card_image_le
  intro g hg
  obtain ⟨u, hu, rfl⟩ := (C.mem_gK).mp (hS hg)
  exact mem_image.mpr ⟨u, mem_filter.mpr ⟨(C.mem_OH).mpr hu, hg⟩, rfl⟩

/-- At most two holes per group. -/
lemma card_fixedH_groups_le {S : Finset (Cube d)} (hS : S ⊆ C.gK) :
    (C.fixedH (S.biUnion C.gcol)).card ≤ 2 * S.card := by
  classical
  rw [C.fixedH_groups hS]
  have := card_le_mul_card_image_of_maps_to (s := C.OH.filter fun u => C.gtag u ∈ S) (t := S)
    (f := C.gtag) (fun u hu => (mem_filter.mp hu).2) 2 (fun g _ => by
      refine le_trans (card_le_card ?_) (C.card_gholes_le g)
      intro u hu
      simp only [mem_filter] at hu
      simp only [gholes, mem_filter]; exact ⟨hu.1.1, hu.2⟩)
  exact this

lemma card_gcols_le (S : Finset (Cube d)) : (S.biUnion C.gcol).card ≤ 3 * S.card := by
  refine card_biUnion_le.trans ?_
  calc ∑ g ∈ S, (C.gcol g).card ≤ ∑ _g ∈ S, 3 := sum_le_sum fun g _ => C.card_gcol_le g
    _ = 3 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

open Classical in
/-- The old holes number `2k` if there are `k` of each parity. -/
lemma card_OH (k : ℕ) (hk0 : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 0).card = k)
    (hk1 : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 1).card = k) : C.OH.card = 2 * k := by
  have h := card_filter_add_card_filter_not (s := C.OH) (fun v => lpar v = 0)
  have e0 : C.OH.filter (fun v => lpar v = 0) = univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 0 := by
    ext v; simp [OH]
  have e1 : C.OH.filter (fun v => ¬ lpar v = 0) = univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 1 := by
    ext v
    simp only [OH, mem_filter, mem_univ, true_and]
    rcases ZMod2_eq_zero_or_one (lpar v) with h | h <;> rw [h] <;> simp
  rw [e0, e1, hk0, hk1] at h
  rw [← h]; ring

open Classical in
/-- **At least `k` guard groups.** -/
lemma card_gK_ge (k : ℕ) (hk0 : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 0).card = k)
    (hk1 : (univ.filter fun v : Lab d => ¬ C.Cov v ∧ lpar v = 1).card = k) : k ≤ C.gK.card := by
  classical
  have h1 := C.card_OH k hk0 hk1
  have h2 := card_le_mul_card_image (f := C.gtag) C.OH 2 (fun g _ => by
    refine le_trans (card_le_card ?_) (C.card_gholes_le g)
    intro u hu; simpa [gholes] using hu)
  unfold gK
  omega

end ErasedChart

end X1362
