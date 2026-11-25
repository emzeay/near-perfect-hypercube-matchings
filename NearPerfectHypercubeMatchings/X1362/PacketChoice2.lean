import X1362.PacketChoice1

/-!
# Simultaneous physical choices, part 2: one request

`packet-transport.md` l. 192–211. A request keeps at least `5^m/64`
admissible placements. Good supports have conditioned probability at least
`1/32`. The prescribed rungs, the forbidden labels and the internal pairs of
`P` among the packet's endpoints reject at most `5^m/128 + (9F + 144) 4^m`.
-/

namespace X1362

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The prescribed rung columns of a request. -/
noncomputable def PacketReq.presc (q : PacketReq ι m) (P : SimpleGraph (ι × Cube m)) :
    Finset (Cube m) := by
  classical exact univ.filter fun w => P.Adj (q.src, w) (q.dst, w)

/-- The `P` mate label in row `v` of `(u, ℓ)`, if any. -/
noncomputable def mateLab (P : SimpleGraph (ι × Cube m)) (u v : ι) (ℓ : Cube m) : Cube m := by
  classical exact if h : ∃ w, P.Adj (u, ℓ) (v, w) then h.choose else ℓ

lemma mateLab_eq {P : SimpleGraph (ι × Cube m)} (hP : IsMatchingGraph P) {u v : ι}
    {ℓ ℓ' : Cube m} (h : P.Adj (u, ℓ) (v, ℓ')) : ℓ' = mateLab P u v ℓ := by
  classical
  have hex : ∃ w, P.Adj (u, ℓ) (v, w) := ⟨ℓ', h⟩
  unfold mateLab; rw [dif_pos hex]
  have := hP _ _ _ h hex.choose_spec
  exact (Prod.mk.inj this).2

open Classical in
/-- **One request** (l. 192–211). -/
theorem card_adm_ge (q : PacketReq ι m) (P : SimpleGraph (ι × Cube m)) (hP : IsMatchingGraph P)
    (hm : 128 ≤ m) {F : ℕ} (hF : q.forb.card ≤ F)
    (hhit : 128 * ∑ J ∈ positions q.neg,
      ((univ : Finset (Fin m → Fin 5)).filter fun f => labelOf q.z J f ∈ q.presc P).card ≤ 5 ^ m)
    (h1 : 128 * (9 * F + 144) * 4 ^ m ≤ 5 ^ m) :
    5 ^ m ≤ 64 * ((univ : Finset (Fin m → Fin 5)).filter fun f => q.Adm P f).card := by
  set pos := positions q.neg
  set good := (univ : Finset (Fin m → Fin 5)).filter fun f =>
    ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s
  set HIT := pos.biUnion fun J => (univ : Finset (Fin m → Fin 5)).filter fun f =>
    labelOf q.z J f ∈ q.presc P
  set FORB := pos.biUnion fun J => q.forb.biUnion fun w =>
    (univ : Finset (Fin m → Fin 5)).filter fun f => labelOf q.z J f = w
  set rows : Finset (ι × ι) := {(q.src, q.src), (q.src, q.dst), (q.dst, q.src), (q.dst, q.dst)}
  set OD := pos.sym2.filter fun e => ¬ e.IsDiag
  set INT := OD.biUnion fun e => rows.biUnion fun uv =>
    (univ : Finset (Fin m → Fin 5)).filter fun f =>
      labelOf q.z e.out.2 f = mateLab P uv.1 uv.2 (labelOf q.z e.out.1 f)
  -- the bad placements
  have hsub : good \ (HIT ∪ FORB ∪ INT) ⊆ (univ : Finset (Fin m → Fin 5)).filter
      fun f => q.Adm P f := by
    intro f hf
    obtain ⟨hgood, hbad⟩ := mem_sdiff.mp hf
    simp only [mem_union, not_or] at hbad
    obtain ⟨⟨hH, hFo⟩, hI⟩ := hbad
    refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hgood).2, ?_, ?_⟩
    · intro J hJ hw
      exact hFo (mem_biUnion.mpr ⟨J, hJ, mem_biUnion.mpr ⟨_, hw, mem_filter.mpr
        ⟨mem_univ _, rfl⟩⟩⟩)
    · intro p hp p' hp' hpp
      -- unpack the two endpoints
      have hend : ∀ p ∈ q.ends f, ∃ J ∈ pos, ∃ u, (u = q.src ∨ u = q.dst) ∧
          p = (u, labelOf q.z J f) := by
        intro p hp
        unfold PacketReq.ends PacketReq.labs at hp
        rcases mem_union.mp hp with h | h <;> obtain ⟨w, hw, rfl⟩ := mem_image.mp h <;>
          obtain ⟨J, hJ, rfl⟩ := mem_image.mp hw
        · exact ⟨J, hJ, q.src, Or.inl rfl, rfl⟩
        · exact ⟨J, hJ, q.dst, Or.inr rfl, rfl⟩
      obtain ⟨J, hJ, u, hu, rfl⟩ := hend p hp
      obtain ⟨J', hJ', v, hv, rfl⟩ := hend p' hp'
      by_cases hℓ : labelOf q.z J f = labelOf q.z J' f
      · -- a rung of the packet would be prescribed
        rw [← hℓ] at hpp
        have huv : u ≠ v := fun h => hpp.ne (by rw [h])
        apply hH
        refine mem_biUnion.mpr ⟨J, hJ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        simp only [PacketReq.presc, mem_filter, mem_univ, true_and]
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact hpp
        · exact hpp.symm
        · exact absurd rfl huv
      · -- an internal pair
        have hJJ : J ≠ J' := fun h => hℓ (h ▸ rfl)
        apply hI
        have he : s(J, J') ∈ OD := mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hJ, hJ'⟩,
          by simpa using hJJ⟩
        refine mem_biUnion.mpr ⟨s(J, J'), he, ?_⟩
        have hout := Sym2.mk_fst_out_snd_out (s(J, J'))
        have huv : (u, v) ∈ rows ∧ (v, u) ∈ rows := by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [rows]
        rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine mem_biUnion.mpr ⟨(u, v), huv.1, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          rw [h1, h2]; exact mateLab_eq hP hpp
        · refine mem_biUnion.mpr ⟨(v, u), huv.2, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
          rw [h1, h2]; exact mateLab_eq hP hpp.symm
  -- the counts
  have hgood : 5 ^ m ≤ 32 * good.card := good_supports hm
  have hHIT : 128 * HIT.card ≤ 5 ^ m := (Nat.mul_le_mul_left 128 card_biUnion_le).trans hhit
  have hpos := card_positions_le q.neg
  have hFORB : FORB.card ≤ 9 * F * 4 ^ m := by
    refine card_biUnion_le.trans ?_
    calc ∑ J ∈ pos, (q.forb.biUnion fun w => (univ : Finset (Fin m → Fin 5)).filter
          fun f => labelOf q.z J f = w).card ≤ ∑ _J ∈ pos, F * 4 ^ m := by
          apply sum_le_sum; intro J hJ
          refine card_biUnion_le.trans ?_
          obtain ⟨-, -, h1, h4⟩ := positions_ok q.neg J hJ
          calc ∑ w ∈ q.forb, ((univ : Finset (Fin m → Fin 5)).filter
                fun f => labelOf q.z J f = w).card ≤ ∑ _w ∈ q.forb, 4 ^ m :=
                sum_le_sum fun w _ => card_label_le q.z w h1 h4
            _ ≤ F * 4 ^ m := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hF
      _ ≤ 9 * F * 4 ^ m := by
          rw [sum_const, smul_eq_mul]
          calc pos.card * (F * 4 ^ m) ≤ 9 * (F * 4 ^ m) := Nat.mul_le_mul_right _ hpos
            _ = 9 * F * 4 ^ m := by ring
  have hrows : rows.card ≤ 4 := card_le_four
  have hINT : INT.card ≤ 144 * 4 ^ m := by
    refine card_biUnion_le.trans ?_
    calc ∑ e ∈ OD, (rows.biUnion fun uv => (univ : Finset (Fin m → Fin 5)).filter fun f =>
          labelOf q.z e.out.2 f = mateLab P uv.1 uv.2 (labelOf q.z e.out.1 f)).card
        ≤ ∑ _e ∈ OD, 4 * 4 ^ m := by
          apply sum_le_sum; intro e he
          obtain ⟨he1, he2⟩ := mem_filter.mp he
          have hout := Sym2.mk_fst_out_snd_out e
          have hmem : (Quot.out e).1 ∈ pos ∧ (Quot.out e).2 ∈ pos := by
            rw [← hout] at he1; exact Finset.mk_mem_sym2_iff.mp he1
          have hne : (Quot.out e).1 ≠ (Quot.out e).2 := by
            intro h; apply he2; rw [← hout]; exact Sym2.mk_isDiag_iff.mpr h
          obtain ⟨n1, z1, -, -⟩ := positions_ok q.neg _ hmem.1
          obtain ⟨n2, z2, -, -⟩ := positions_ok q.neg _ hmem.2
          refine card_biUnion_le.trans ?_
          calc ∑ uv ∈ rows, ((univ : Finset (Fin m → Fin 5)).filter fun f =>
                labelOf q.z (Quot.out e).2 f =
                  mateLab P uv.1 uv.2 (labelOf q.z (Quot.out e).1 f)).card
              ≤ ∑ _uv ∈ rows, 4 ^ m :=
                sum_le_sum fun uv _ => card_joint_le q.z hne z1 z2 n1 n2 _
            _ ≤ 4 * 4 ^ m := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hrows
      _ ≤ 144 * 4 ^ m := by
          rw [sum_const, smul_eq_mul]
          have := card_offDiag_sym2_le q.neg
          calc OD.card * (4 * 4 ^ m) ≤ 36 * (4 * 4 ^ m) := Nat.mul_le_mul_right _ this
            _ = 144 * 4 ^ m := by ring
  have hU : (HIT ∪ FORB ∪ INT).card ≤ HIT.card + FORB.card + INT.card := by
    calc _ ≤ (HIT ∪ FORB).card + INT.card := card_union_le _ _
      _ ≤ HIT.card + FORB.card + INT.card := by
          have := card_union_le HIT FORB; omega
  have hdiff : good.card ≤ (good \ (HIT ∪ FORB ∪ INT)).card + (HIT ∪ FORB ∪ INT).card := by
    have := card_sdiff_add_card_inter good (HIT ∪ FORB ∪ INT)
    have := card_le_card (inter_subset_right (s₁ := good) (s₂ := HIT ∪ FORB ∪ INT))
    omega
  have hfin := card_le_card hsub
  have h1' : 128 * (FORB.card + INT.card) ≤ 5 ^ m := by
    calc 128 * (FORB.card + INT.card) ≤ 128 * (9 * F * 4 ^ m + 144 * 4 ^ m) :=
          Nat.mul_le_mul_left _ (add_le_add hFORB hINT)
      _ = 128 * (9 * F + 144) * 4 ^ m := by ring
      _ ≤ 5 ^ m := h1
  omega

end X1362
