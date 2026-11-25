import X1362.RequestPlan3
import X1362.HitBound
import X1362.MomentBalance

/-!
# Realizing the requests by packets

`guarded-pure-deletions.md` l. 98–118 and `packet-transport.md` l. 178–222.
Each request becomes a packet request. Its forbidden labels are those of
`Fb` on its two rows, and its tag is `z` or a one-bit flip of `z`.
`simultaneous_choice` places all packets with distinct endpoints and no `P`
pair among them. `packet_suppData` suppresses them. Each row then has
deleted set `D₀ x = A x ∪ (packet labels)` with moments
`rowMoment A + netMom` (`packet3_moment`, `packet9_moment`,
`packet_moment_target`).
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- The index type of the requests. -/
abbrev ReqIdx (c : ReqCnt d m) := Σ p : Cube d × Cube d × Cube m, Fin (c p.1 p.2.1 p.2.2)

/-- The packet request of an index. -/
def mkReq (c : ReqCnt d m) (Fb : Cube d → Finset (Cube m)) (r : ReqIdx c) : PacketReq (Cube d) m :=
  { src := r.1.1, dst := r.1.2.1, z := r.1.2.2, neg := decide (psgn r.1.1 * psgn r.1.2.2 = -1),
    forb := Fb r.1.1 ∪ Fb r.1.2.1 }

lemma sum_reqIdx {c : ReqCnt d m} {β : Type*} [AddCommMonoid β] (F : Cube d × Cube d × Cube m → β) :
    ∑ r : ReqIdx c, F r.1 = ∑ p : Cube d × Cube d × Cube m, c p.1 p.2.1 p.2.2 • F p := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl; intro p _
  simp

lemma sum_triple {β : Type*} [AddCommMonoid β] (F : Cube d → Cube d → Cube m → β) :
    ∑ p : Cube d × Cube d × Cube m, F p.1 p.2.1 p.2.2 = ∑ x, ∑ y, ∑ t, F x y t := by
  rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro x _
  rw [Fintype.sum_prod_type]

lemma sum3_ite_fst {β : Type*} [AddCommMonoid β] (G : Cube d → Cube d → Cube m → β) (x : Cube d) :
    ∑ a, ∑ b, ∑ t, (if a = x then G a b t else 0) = ∑ b, ∑ t, G x b t := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ ha; simp [ha]
  · simp

lemma sum3_ite_snd {β : Type*} [AddCommMonoid β] (G : Cube d → Cube d → Cube m → β) (x : Cube d) :
    ∑ a, ∑ b, ∑ t, (if b = x then G a b t else 0) = ∑ a, ∑ t, G a x t := by
  apply sum_congr rfl; intro a _
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · simp

open Classical in
lemma card_req_at_le (c : ReqCnt d m) (x : Cube d) :
    (univ.filter fun r : ReqIdx c => r.1.1 = x ∨ r.1.2.1 = x).card ≤ load c x := by
  classical
  have h1 : (univ.filter fun r : ReqIdx c => r.1.1 = x ∨ r.1.2.1 = x).card =
      ∑ r : ReqIdx c, (if r.1.1 = x ∨ r.1.2.1 = x then 1 else 0) := by
    rw [card_eq_sum_ones, sum_filter]
  rw [h1, sum_reqIdx (fun p => if p.1 = x ∨ p.2.1 = x then 1 else 0)]
  have h2 : ∀ p : Cube d × Cube d × Cube m, c p.1 p.2.1 p.2.2 • (if p.1 = x ∨ p.2.1 = x then 1 else 0) ≤
      (if p.1 = x then c p.1 p.2.1 p.2.2 else 0) + (if p.2.1 = x then c p.1 p.2.1 p.2.2 else 0) := by
    intro p; split_ifs <;> simp_all
  refine (sum_le_sum fun p _ => h2 p).trans ?_
  rw [sum_add_distrib, sum_triple (fun a b t => if a = x then c a b t else 0),
    sum_triple (fun a b t => if b = x then c a b t else 0), sum3_ite_fst, sum3_ite_snd]
  unfold load
  rw [← sum_add_distrib]
  apply le_of_eq; apply sum_congr rfl; intro y _; rw [sum_add_distrib]

lemma psgn_mul_cases (x : Cube d) (w : Cube m) : psgn x * psgn w = 1 ∨ psgn x * psgn w = -1 := by
  rcases psgn_cases x with h | h <;> rcases psgn_cases w with h' | h' <;> simp [h, h']

open Classical in
/-- **Realizing the requests by packets.** -/
theorem packet_realize (hHax : HaxellIT) (hm : 128 ≤ m) {L F : ℕ}
    (h1 : 128 * (9 * F + 144) * 4 ^ m ≤ 5 ^ m) (h2 : 41472 * L * 4 ^ m ≤ 5 ^ m)
    (A : Cube d → Finset (Cube m)) (P : SimpleGraph (Cube d × Cube m))
    (hP : IsPairingOn (liveSet A univ) P) (c : ReqCnt d m) (z : Cube m)
    (hadj : ∀ x y t, 0 < c x y t → (cubeGraph d).Adj x y)
    (htag : ∀ x y t, 0 < c x y t → t = z ∨ ∃ i, t = flip i z)
    (hunb : ∀ x y t, 0 < c x y t → noiseSum (ind (univ.filter fun w => P.Adj (x, w) (y, w))) z < 1 / 4608)
    (hload : ∀ x, load c x ≤ L)
    (Fb : Cube d → Finset (Cube m)) (hFb : ∀ x, A x ⊆ Fb x) (hFbc : ∀ x, 2 * (Fb x).card ≤ F) :
    ∃ (D₀ : Cube d → Finset (Cube m)) (J : SimpleGraph (Cube d × Cube m)),
      SuppData (boxHost d m) (liveSet A univ) P J ∧
      unmatchedBy J (liveSet A univ) = liveSet D₀ univ ∧
      (∀ x, A x ⊆ D₀ x) ∧ (∀ x, Disjoint (D₀ x \ A x) (Fb x)) ∧
      (∀ x, (D₀ x).card ≤ (A x).card + 9 * load c x) ∧
      (∀ x k, rowMoment x (D₀ x) k = rowMoment x (A x) k + netMom c x k) ∧
      (∀ p q, J.Adj p q → p.2 ∈ D₀ p.1 \ A p.1) := by
  classical
  set req := mkReq c Fb
  have hP' := hP.isMatchingGraph
  have hpos : ∀ r : ReqIdx c, 0 < c r.1.1 r.1.2.1 r.1.2.2 := fun r => by
    have := r.2.isLt; omega
  have hadjr : ∀ r, (cubeGraph d).Adj (req r).src (req r).dst := fun r => hadj _ _ _ (hpos r)
  -- the simultaneous choice
  obtain ⟨f, hadm, hcross⟩ := simultaneous_choice hHax hm req P hP' (L := L) (F := F)
    (fun x => (card_req_at_le c x).trans (hload x))
    (fun r => by
      show (Fb r.1.1 ∪ Fb r.1.2.1).card ≤ F
      have := card_union_le (Fb r.1.1) (Fb r.1.2.1); have := hFbc r.1.1; have := hFbc r.1.2.1; omega)
    (fun r => by
      have hpr : (req r).presc P = univ.filter fun w => P.Adj (r.1.1, w) (r.1.2.1, w) := by
        unfold PacketReq.presc; congr 1
      rw [hpr]
      exact_mod_cast hit_bound (htag _ _ _ (hpos r)) le_rfl (hunb _ _ _ (hpos r)) _)
    h1 h2
  -- the labels at a row
  set Rx : Cube d → Finset (ReqIdx c) := fun x => univ.filter fun r => r.1.1 = x ∨ r.1.2.1 = x
  set D₀ : Cube d → Finset (Cube m) := fun x => A x ∪ (Rx x).biUnion fun r => (req r).labs (f r)
  have hlab : ∀ r ℓ, ℓ ∈ (req r).labs (f r) → ∃ J ∈ positions (req r).neg, labelOf (req r).z J (f r) = ℓ :=
    fun r ℓ h => by unfold PacketReq.labs at h; simpa using h
  have hlabF : ∀ r ℓ, ℓ ∈ (req r).labs (f r) → ℓ ∉ Fb r.1.1 ∧ ℓ ∉ Fb r.1.2.1 := by
    intro r ℓ h
    obtain ⟨J, hJ, rfl⟩ := hlab r ℓ h
    have := (hadm r).2.1 J hJ
    show _ ∉ _ ∧ _ ∉ _
    simp only [req, mkReq, mem_union, not_or] at this; exact this
  have hends : ∀ r ℓ, ℓ ∈ (req r).labs (f r) → ∀ x, (r.1.1 = x ∨ r.1.2.1 = x) → (x, ℓ) ∈ (req r).ends (f r) := by
    intro r ℓ h x hx
    unfold PacketReq.ends
    rcases hx with rfl | rfl
    · exact mem_union_left _ (mem_image_of_mem _ h)
    · exact mem_union_right _ (mem_image_of_mem _ h)
  have hW : ∀ r, ∀ p ∈ (req r).ends (f r), p ∈ liveSet A univ := by
    intro r p hp
    unfold PacketReq.ends at hp
    rw [mem_union, mem_image, mem_image] at hp
    rcases hp with ⟨ℓ, hℓ, rfl⟩ | ⟨ℓ, hℓ, rfl⟩
    · exact mem_liveSet.mpr ⟨mem_univ _, fun h => (hlabF r ℓ hℓ).1 (hFb _ h)⟩
    · exact mem_liveSet.mpr ⟨mem_univ _, fun h => (hlabF r ℓ hℓ).2 (hFb _ h)⟩
  have hS := packet_suppData req f hP hadjr hadm hcross hW
  -- `J`-matched labels are the packet ends
  have hJm : ∀ p : Cube d × Cube m, (∃ q, (rungG req f).Adj p q) ↔ p.2 ∈ (Rx p.1).biUnion fun r => (req r).labs (f r) := by
    intro p
    constructor
    · rintro ⟨q, -, r, J, hJ, h⟩
      have hl : labelOf (req r).z J (f r) ∈ (req r).labs (f r) := mem_image_of_mem _ hJ
      refine mem_biUnion.mpr ⟨r, ?_, ?_⟩
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact hl
    · intro h
      obtain ⟨r, hr, hℓ⟩ := mem_biUnion.mp h
      obtain ⟨J, hJ, he⟩ := hlab r _ hℓ
      have hne := (hadjr r).ne
      rcases (mem_filter.mp hr).2 with h1 | h1
      · refine ⟨((req r).dst, p.2), fun e => hne (by have h3 := (Prod.ext_iff.mp e).1; exact h1.trans h3), r, J, hJ,
          Or.inl ⟨Prod.ext h1.symm he.symm, Prod.ext rfl he.symm⟩⟩
      · refine ⟨((req r).src, p.2), fun e => hne (by have h3 := (Prod.ext_iff.mp e).1; exact h3.symm.trans h1.symm), r, J, hJ,
          Or.inr ⟨Prod.ext h1.symm he.symm, Prod.ext rfl he.symm⟩⟩
  have hunm : unmatchedBy (rungG req f) (liveSet A univ) = liveSet D₀ univ := by
    ext p
    rw [mem_unmatchedBy, hJm, mem_liveSet, mem_liveSet]
    simp only [D₀, mem_union, not_or, mem_univ, true_and]
  -- disjointness of the labels
  have hdisjA : ∀ x, Disjoint (A x) ((Rx x).biUnion fun r => (req r).labs (f r)) := by
    intro x
    rw [Finset.disjoint_left]
    intro ℓ hA hℓ
    obtain ⟨r, hr, hℓr⟩ := mem_biUnion.mp hℓ
    rcases (mem_filter.mp hr).2 with h | h
    · exact (hlabF r ℓ hℓr).1 (h ▸ hFb x hA)
    · exact (hlabF r ℓ hℓr).2 (h ▸ hFb x hA)
  have hdisjR : ∀ x, ((Rx x : Set (ReqIdx c))).PairwiseDisjoint fun r => (req r).labs (f r) := by
    intro x r hr r' hr' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ℓ h1 h2
    have e1 := hends r ℓ h1 x (mem_filter.mp hr).2
    have e2 := hends r' ℓ h2 x (mem_filter.mp hr').2
    exact (hcross r r' hne _ e1 _ e2).1 rfl
  refine ⟨D₀, rungG req f, hS, hunm, fun x => subset_union_left, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [Finset.disjoint_left]
    intro ℓ h hF
    obtain ⟨h1, h2⟩ := mem_sdiff.mp h
    rcases mem_union.mp h1 with h | h
    · exact h2 h
    · obtain ⟨r, hr, hℓr⟩ := mem_biUnion.mp h
      rcases (mem_filter.mp hr).2 with e | e
      · exact (hlabF r ℓ hℓr).1 (e ▸ hF)
      · exact (hlabF r ℓ hℓr).2 (e ▸ hF)
  · intro x
    refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
    calc ∑ r ∈ Rx x, ((req r).labs (f r)).card ≤ ∑ _r ∈ Rx x, 9 := by
          apply sum_le_sum; intro r _
          unfold PacketReq.labs
          exact card_image_le.trans (card_positions_le _)
      _ = 9 * (Rx x).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 9 * load c x := Nat.mul_le_mul_left _ (card_req_at_le c x)
  · intro x k
    unfold rowMoment
    rw [sum_union (hdisjA x), sum_biUnion (hdisjR x)]
    congr 1
    -- the moment of each packet at `x`
    have hpk : ∀ r ∈ Rx x, ∑ w ∈ (req r).labs (f r), moment x w k =
        (if r.1.1 = x then unitMom r.1.2.2 k else 0) - (if r.1.2.1 = x then unitMom r.1.2.2 k else 0) := by
      intro r hr
      have hinj := labelOf_injOn_positions (hadm r).1 (req r).z (req r).neg
      have hsum : ∑ w ∈ (req r).labs (f r), moment x w k =
          ∑ J ∈ positions (req r).neg, moment x (labelOf (req r).z J (f r)) k := by
        unfold PacketReq.labs; rw [sum_image hinj]
      have hsrc : ∑ J ∈ positions (req r).neg, moment r.1.1 (labelOf (req r).z J (f r)) k =
          unitMom r.1.2.2 k := by
        rcases psgn_mul_cases r.1.1 r.1.2.2 with h | h
        · have hn : (req r).neg = false := by
            simp only [req, mkReq, decide_eq_false_iff_not]; rw [h]; decide
          rw [hn]
          exact packet9_moment r.1.1 r.1.2.2 h (hadm r).1 k
        · have hn : (req r).neg = true := by simp only [req, mkReq, decide_eq_true_iff]; exact h
          rw [hn]
          exact packet3_moment r.1.1 r.1.2.2 h (hadm r).1 k
      have hne := (hadjr r).ne
      rcases (mem_filter.mp hr).2 with h | h
      · have h' : r.1.2.1 ≠ x := fun e => hne (h.trans e.symm)
        rw [if_pos h, if_neg h', sub_zero, hsum, ← h]; exact hsrc
      · have h' : r.1.1 ≠ x := fun e => hne (e.trans h.symm)
        have this' : ∑ J ∈ positions (req r).neg, moment r.1.2.1 (labelOf (req r).z J (f r)) k =
            - ∑ J ∈ positions (req r).neg, moment r.1.1 (labelOf (req r).z J (f r)) k := by
          have := packet_moment_target (hadjr r)
            ((positions (req r).neg).image fun J => labelOf (req r).z J (f r)) k
          rwa [sum_image hinj, sum_image hinj] at this
        rw [if_neg h', if_pos h, zero_sub, hsum, ← h, this', hsrc]
    rw [sum_congr rfl hpk]
    -- extend to all requests
    have hext : ∑ r ∈ Rx x, ((if r.1.1 = x then unitMom r.1.2.2 k else 0) -
        (if r.1.2.1 = x then unitMom r.1.2.2 k else 0)) =
        ∑ r : ReqIdx c, ((if r.1.1 = x then unitMom r.1.2.2 k else 0) -
          (if r.1.2.1 = x then unitMom r.1.2.2 k else 0)) := by
      apply sum_subset (subset_univ _)
      intro r _ hr
      simp only [Rx, mem_filter, mem_univ, true_and, not_or] at hr
      rw [if_neg hr.1, if_neg hr.2]; ring
    rw [hext, sum_reqIdx (fun p => (if p.1 = x then unitMom p.2.2 k else 0) -
      (if p.2.1 = x then unitMom p.2.2 k else 0))]
    rw [sum_triple (fun a b t => c a b t • ((if a = x then unitMom t k else 0) -
      (if b = x then unitMom t k else 0)))]
    have e1 : ∀ a b t, c a b t • ((if a = x then unitMom t k else 0) - (if b = x then unitMom t k else 0)) =
        (if a = x then (c a b t : ℤ) * unitMom t k else 0) - (if b = x then (c a b t : ℤ) * unitMom t k else 0) := by
      intro a b t; rw [nsmul_eq_mul]; split_ifs <;> ring
    simp_rw [e1, sum_sub_distrib]
    rw [sum3_ite_fst (fun a b t => (c a b t : ℤ) * unitMom t k),
      sum3_ite_snd (fun a b t => (c a b t : ℤ) * unitMom t k)]
    unfold netMom
    simp_rw [sub_mul, sum_sub_distrib]
  · intro p q h
    have hm := (hJm p).mp ⟨q, h⟩
    refine mem_sdiff.mpr ⟨mem_union_right _ hm, fun hA => ?_⟩
    obtain ⟨r, hr, hℓ⟩ := mem_biUnion.mp hm
    rcases (mem_filter.mp hr).2 with e | e
    · exact (hlabF r _ hℓ).1 (e ▸ hFb _ hA)
    · exact (hlabF r _ hℓ).2 (e ▸ hFb _ hA)

end X1362
