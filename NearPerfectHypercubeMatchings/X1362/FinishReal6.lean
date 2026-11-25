import X1362.FinishReal5

/-!
# Directed finish: suppression of the realized rungs

The used crossing and repair rungs `J` have distinct, live, unpaired
endpoints. They give suppression data for `P`, the new live set is that of
`newDel`, each set of labels of diameter at most `ρ` in a row meets at most
two new labels, and each row gains at most `2(L + 2mRep)` labels.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ} {U : Finset (Cube d)} {c : ReqCntG (SurvRow U) m} {mk : Cube d → Option (Fin m)}
  {Rep : ℕ}

open Classical in
lemma card_touch_le {L : ℕ} (hload : ∀ x, loadG c x ≤ L) (x : Cube d) :
    (univ.filter fun r : FRq U c mk Rep => x ∈ frows r).card ≤ L + 2 * m * Rep := by
  classical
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


/-- The live labels of the surviving rows. -/
noncomputable def liveU (U : Finset (Cube d)) (A : Cube d → Finset (Cube m)) :
    Finset (Cube d × Cube m) := by
  classical exact univ.filter fun p => p.1 ∉ U ∧ p.2 ∉ A p.1

lemma mem_liveU {A : Cube d → Finset (Cube m)} {p : Cube d × Cube m} :
    p ∈ liveU U A ↔ p.1 ∉ U ∧ p.2 ∉ A p.1 := by
  classical simp [liveU]

/-- The realized rungs. -/
def realJ (A : Cube d → Finset (Cube m)) (f : FRq U c mk Rep → Cube m) : SimpleGraph (Cube d × Cube m) where
  Adj p q := p ≠ q ∧ ∃ r ∈ usedReq A f, p ∈ fends r (f r) ∧ q ∈ fends r (f r)
  symm := ⟨fun p q ⟨h, r, hr, h1, h2⟩ => ⟨h.symm, r, hr, h2, h1⟩⟩
  loopless := ⟨fun p h => h.1 rfl⟩

open Classical in
lemma fends_props {P : SimpleGraph (Cube d × Cube m)} {A : Cube d → Finset (Cube m)}
    (hkept : ∀ x y t, 0 < c x y t → (keptG U (blockG P mk)).Adj x y)
    {f : FRq U c mk Rep → Cube m} (hcand : ∀ r, f r ∈ fcand P A r) (r : FRq U c mk Rep) :
    ∃ a b, fends r (f r) = {a, b} ∧ a ≠ b ∧ (boxHost d m).Adj a b ∧ ¬ P.Adj a b ∧
      a ∈ liveU U A ∧ b ∈ liveU U A := by
  classical
  have hc := hcand r
  cases r with
  | inl r =>
    have hpos : 0 < c r.1.1 r.1.2.1 r.1.2.2 := by have := r.2.isLt; omega
    have hadj : (cubeGraph d).Adj r.1.1.1 r.1.2.1.1 := (hkept _ _ _ hpos).1
    simp only [fcand, crossCand, mem_filter, mem_univ, true_and] at hc
    obtain ⟨-, -, -, hA1, hA2, hP⟩ := hc
    refine ⟨(r.1.1.1, f (Sum.inl r)), (r.1.2.1.1, f (Sum.inl r)), rfl,
      fun h => hadj.ne (congrArg Prod.fst h), boxProd_adj.mpr (Or.inl ⟨hadj, rfl⟩), hP,
      mem_liveU.mpr ⟨r.1.1.2, hA1⟩, mem_liveU.mpr ⟨r.1.2.1.2, hA2⟩⟩
  | inr q =>
    simp only [fcand, repCand, mem_filter, mem_univ, true_and] at hc
    obtain ⟨-, -, hA1, hA2, hP⟩ := hc
    refine ⟨(q.1.1.1, f (Sum.inr q)), (q.1.1.1, flip q.1.2.1 (f (Sum.inr q))), rfl,
      fun h => flip_ne_self _ _ (congrArg Prod.snd h).symm,
      boxProd_adj.mpr (Or.inr ⟨adj_flip _ _, rfl⟩), hP,
      mem_liveU.mpr ⟨q.1.1.2, hA1⟩, mem_liveU.mpr ⟨q.1.1.2, hA2⟩⟩

lemma mem_newDel {A : Cube d → Finset (Cube m)} {f : FRq U c mk Rep → Cube m} {x : Cube d}
    {w : Cube m} : w ∈ newDel A f x ↔ w ∈ A x ∨ ∃ r ∈ usedReq A f, (x, w) ∈ fends r (f r) := by
  classical
  unfold newDel tagsAt
  simp only [mem_union, mem_biUnion, mem_filter, mem_univ, true_and]

open Classical in
/-- **Suppression of the realized rungs.** -/
theorem realize_supp {P : SimpleGraph (Cube d × Cube m)} {A : Cube d → Finset (Cube m)} {ρ : ℕ}
    (hP : IsPairingOn (liveU U A) P)
    (hkept : ∀ x y t, 0 < c x y t → (keptG U (blockG P mk)).Adj x y)
    {f : FRq U c mk Rep → Cube m} (hcand : ∀ r, f r ∈ fcand P A r)
    (hf : ∀ r r', r ≠ r' → ¬ conflict P ρ fends (r, f r) (r', f r')) :
    SuppData (boxHost d m) (liveU U A) P (realJ A f) ∧
      unmatchedBy (realJ A f) (liveU U A) = liveU U (newDel A f) ∧
      (∀ x (S : Finset (Cube m)), (∀ a ∈ S, ∀ b ∈ S, hammingDist a b ≤ ρ) →
        ((newDel A f x \ A x) ∩ S).card ≤ 2) := by
  classical
  have hmatched : ∀ p, (∃ q, (realJ A f).Adj p q) ↔ ∃ r ∈ usedReq A f, p ∈ fends r (f r) := by
    intro p
    constructor
    · rintro ⟨q, -, r, hr, hp, -⟩; exact ⟨r, hr, hp⟩
    · rintro ⟨r, hr, hp⟩
      obtain ⟨a, b, he, hab, -, -, -, -⟩ := fends_props hkept hcand r
      rw [he, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact ⟨b, hab, r, hr, by rw [he]; simp, by rw [he]; simp⟩
      · exact ⟨a, hab.symm, r, hr, by rw [he]; simp, by rw [he]; simp⟩
  -- two endpoints of a request determine it
  have hsame : ∀ {r r' : FRq U c mk Rep} {p : Cube d × Cube m}, p ∈ fends r (f r) →
      p ∈ fends r' (f r') → r = r' := by
    intro r r' p h1 h2
    by_contra hne
    exact (noconf_ne hf hne h1 h2).1 rfl
  refine ⟨⟨hP, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- `J` lies in the host
    rintro p q ⟨hpq, r, -, hp, hq⟩
    obtain ⟨a, b, he, -, hab, -, -, -⟩ := fends_props hkept hcand r
    rw [he, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact hab
    · exact hab.symm
    · exact absurd rfl hpq
  · -- `J` is a matching
    rintro p q q' ⟨hpq, r, -, hp, hq⟩ ⟨hpq', r', -, hp', hq'⟩
    have := hsame hp hp'; subst this
    obtain ⟨a, b, he, -, -, -, -, -⟩ := fends_props hkept hcand r
    rw [he, mem_insert, mem_singleton] at hp hq hq'
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hq' with rfl | rfl <;> tauto
  · -- endpoints are live
    rintro p q ⟨-, r, -, hp, -⟩
    obtain ⟨a, b, he, -, -, -, ha, hb⟩ := fends_props hkept hcand r
    rw [he, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact ha
    · exact hb
  · -- `J` avoids `P`
    rw [disjoint_iff_inf_le]
    rintro p q ⟨hPpq, hpq, r, -, hp, hq⟩
    obtain ⟨a, b, he, -, -, hPab, -, -⟩ := fends_props hkept hcand r
    rw [he, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hpq rfl
    · exact hPab hPpq
    · exact hPab hPpq.symm
    · exact hpq rfl
  · -- no pair of `P` has both ends matched
    apply ends_of_no_pair hP
    intro p q hPpq hp hq
    obtain ⟨r, hr, hp'⟩ := (hmatched p).mp hp
    obtain ⟨r', hr', hq'⟩ := (hmatched q).mp hq
    by_cases hrr : r = r'
    · subst hrr
      obtain ⟨a, b, he, -, -, hPab, -, -⟩ := fends_props hkept hcand r
      rw [he, mem_insert, mem_singleton] at hp' hq'
      rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact P.loopless.irrefl _ hPpq
      · exact hPab hPpq
      · exact hPab hPpq.symm
      · exact P.loopless.irrefl _ hPpq
    · exact (noconf_ne hf hrr hp' hq').2.1 hPpq
  · -- the new live set
    ext p
    rw [mem_unmatchedBy, hmatched, mem_liveU, mem_liveU, mem_newDel]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, ?_⟩
      rintro (h | ⟨r, hr, hp⟩)
      · exact h2 h
      · exact h3 ⟨r, hr, hp⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, fun h => h2 (Or.inl h)⟩, ?_⟩
      rintro ⟨r, hr, hp⟩
      exact h2 (Or.inr ⟨r, hr, hp⟩)
  · -- clusters are separated
    intro x S hS
    rcases ((newDel A f x \ A x) ∩ S).eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
    · rw [he]; simp
    obtain ⟨hw₀D, hw₀S⟩ := mem_inter.mp hw₀
    obtain ⟨hw₀n, hw₀A⟩ := mem_sdiff.mp hw₀D
    obtain ⟨r₀, hr₀, hp₀⟩ := (mem_newDel.mp hw₀n).resolve_left hw₀A
    have hsub : (newDel A f x \ A x) ∩ S ⊆ (fends r₀ (f r₀)).image Prod.snd := by
      intro w hw
      obtain ⟨hwD, hwS⟩ := mem_inter.mp hw
      obtain ⟨hwn, hwA⟩ := mem_sdiff.mp hwD
      obtain ⟨r, hr, hp⟩ := (mem_newDel.mp hwn).resolve_left hwA
      by_cases hrr : r = r₀
      · subst hrr; exact mem_image.mpr ⟨_, hp, rfl⟩
      · exfalso
        have h1 : ρ < hammingDist w w₀ := (noconf_ne hf hrr hp hp₀).2.2 rfl
        have := hS w hwS w₀ hw₀S
        omega
    exact (card_le_card hsub).trans (card_image_le.trans (fends_card r₀ _))

open Classical in
/-- **Each row gains few labels.** -/
theorem realize_card {A : Cube d → Finset (Cube m)} {f : FRq U c mk Rep → Cube m} {L : ℕ}
    (hload : ∀ x, loadG c x ≤ L) (x : Cube d) :
    (newDel A f x).card ≤ (A x).card + 2 * (L + 2 * m * Rep) := by
  classical
  have hsub : newDel A f x ⊆ A x ∪ (univ.filter fun r : FRq U c mk Rep => x ∈ frows r).biUnion
      fun r => (fends r (f r)).image Prod.snd := by
    intro w hw
    rcases mem_newDel.mp hw with h | ⟨r, -, hp⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨r, mem_filter.mpr ⟨mem_univ _, fends_rows r _ _ hp⟩,
        mem_image.mpr ⟨_, hp, rfl⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  calc ∑ r ∈ univ.filter (fun r : FRq U c mk Rep => x ∈ frows r), ((fends r (f r)).image Prod.snd).card
      ≤ ∑ _r ∈ univ.filter (fun r : FRq U c mk Rep => x ∈ frows r), 2 :=
        sum_le_sum fun r _ => card_image_le.trans (fends_card r _)
    _ = 2 * (univ.filter fun r : FRq U c mk Rep => x ∈ frows r).card := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (L + 2 * m * Rep) := Nat.mul_le_mul_left _ (card_touch_le hload x)

end X1362
