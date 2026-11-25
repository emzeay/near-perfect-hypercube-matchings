import X1362.RowRouting

/-!
# Lemma 6 (realizing both base matchings by rungs)

`signed-row-routing.md` l. 48–133.

**Proof deviation (bit constraints, l. 81–100).**  The manuscript orients the
requests and propagates bits along runs of two-layer rows.  We use a simpler
assignment with the same effect: every prescribed bit is `0`.  At a full row
whose dangerous half-layers lie on axis `j`, the port of buffer parity `p` is
required to have `j`-th bit `0` exactly when the half-layer `(j, p)` is
dangerous; such a port then meets `(j, p)`.  All prescribed bits are equal, so
no request receives contradictory bits, and at most two bits are prescribed on
any request (one per end row, by `dangerous_axis`).
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- The crossing graph `𝒬` on rows: rows joined by a crossing pair of `P`. -/
def rowCross (P : SimpleGraph (Cube d × Cube m)) : SimpleGraph (Cube d) where
  Adj r r' := r ≠ r' ∧ ∃ a a', P.Adj (r, a) (r', a')
  symm := ⟨fun _ _ ⟨h, a, a', hp⟩ => ⟨h.symm, a', a, hp.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A free rung at the interface `r r'` with buffer label `a`: both ends live and
absent from `P` (l. 68–69). -/
def FreeRung (L : Finset (Cube d × Cube m)) (P : SimpleGraph (Cube d × Cube m))
    (r r' : Cube d) (a : Cube m) : Prop :=
  (r, a) ∈ L ∧ (r', a) ∈ L ∧ ¬ P.Adj (r, a) (r', a)

open Classical in
/-- The hypotheses of Lemma 6 (`signed-row-routing.md` l. 23–31, 50–70).
`Full` are the full rows; a punctured row `r` misses exactly the label `mis r`,
of buffer parity `q` (`IsEven (mis r) ↔ q = true`). `F₁` requests rungs of
buffer parity `q`, `F₀` of parity `1 - q`. -/
structure Lemma6Hyp (L : Finset (Cube d × Cube m)) (Full : Finset (Cube d))
    (mis : Cube d → Cube m) (q : Bool) (P : SimpleGraph (Cube d × Cube m))
    (F₁ F₀ : SimpleGraph (Cube d)) (D : ℕ) : Prop where
  hm : 5 ≤ m
  live : ∀ r a, (r, a) ∈ L ↔ (r ∈ Full ∨ a ≠ mis r)
  misPar : ∀ r, r ∉ Full → (IsEven (mis r) ↔ q = true)
  pairing : IsPairingOn L P
  f₁le : F₁ ≤ cubeGraph d
  f₁ : IsPairingOn Full F₁
  f₀le : F₀ ≤ cubeGraph d
  f₀ : IsPairing F₀
  conn : (rowCross P ⊔ F₁ ⊔ F₀).Connected
  noDang : ∀ r, r ∉ Full → ∀ j e, ¬ Dangerous L P D r j e
  hD : D = (2 * m - 1) * ((2 ^ d - 1) * (m + 1) + 2) + 2 ^ d
  hW : 4 * (D + 4 * 2 ^ d + 1) < 2 ^ (m - 1)
  stock₁ : ∀ r r', F₁.Adj r r' → 4 * 2 ^ d <
    (univ.filter fun a => (IsEven a ↔ q = true) ∧ FreeRung L P r r' a).card
  stock₀ : ∀ r r', F₀.Adj r r' → 4 * 2 ^ d <
    (univ.filter fun a => (IsEven a ↔ q = false) ∧ FreeRung L P r r' a).card

/-! ## Helpers -/

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A pairing on `W` has `|W| / 2` edges. -/
lemma IsPairingOn.two_mul_card_edgeFinset {W : Finset α} {P : SimpleGraph α}
    [DecidableRel P.Adj] (h : IsPairingOn W P) : 2 * P.edgeFinset.card = W.card := by
  classical
  have hsum := P.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v, P.degree v = if v ∈ W then 1 else 0 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    split_ifs with hv
    · obtain ⟨y, hy, hyu⟩ := h.unique v hv
      rw [card_eq_one]; refine ⟨y, ?_⟩
      ext z; simp only [mem_neighborFinset, mem_singleton]
      exact ⟨fun hz => hyu z hz, fun hz => hz ▸ hy⟩
    · rw [card_eq_zero]; ext z; simp only [mem_neighborFinset, notMem_empty, iff_false]
      exact h.not_adj hv
  simp_rw [hdeg, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, mul_one] at hsum
  convert hsum.symm

/-- Two edges of a pairing sharing a vertex are equal. -/
lemma IsPairingOn.edge_eq {W : Finset α} {P : SimpleGraph α} (h : IsPairingOn W P)
    {e e' : Sym2 α} (he : e ∈ P.edgeSet) (he' : e' ∈ P.edgeSet) {x : α} (hx : x ∈ e)
    (hx' : x ∈ e') : e = e' := by
  induction e using Sym2.ind with
  | h a b =>
  induction e' using Sym2.ind with
  | h c d =>
  rw [mem_edgeSet] at he he'
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hx' with h1 | h1
  · subst h1; rw [h.eq he he']
  · subst h1; rw [h.eq he he'.symm, Sym2.eq_swap]
  · subst h1; rw [h.eq he.symm he', Sym2.eq_swap]
  · subst h1; rw [h.eq he.symm he'.symm]

end Helpers

/-! ## Candidate labels -/

section Cand

variable {L : Finset (Cube d × Cube m)} {Full : Finset (Cube d)} {mis : Cube d → Cube m}
  {q : Bool} {P : SimpleGraph (Cube d × Cube m)} {F₁ F₀ : SimpleGraph (Cube d)} {D : ℕ}

/-- Labels of parity `p` with `0` at two given coordinates: at least `2^{m-3}`. -/
lemma card_zero_bits (hm : 3 ≤ m) (p : Bool) (j j' : Fin m) :
    2 ^ m ≤ 8 * (univ.filter fun a : Cube m => (IsEven a ↔ p = true) ∧ a j = false ∧
      a j' = false).card := by
  classical
  have hrw : (univ.filter fun a : Cube m => (IsEven a ↔ p = true) ∧ a j = false ∧ a j' = false) =
      univ.filter fun a => a j = false ∧ a j' = false ∧ oddCol a = !p := by
    ext a; simp only [mem_filter, mem_univ, true_and, oddCol]
    cases p <;> by_cases h : IsEven a <;> simp [h]
  rw [hrw]
  by_cases hjj : j = j'
  · subst hjj
    have := card_half_colour (isProper_oddCol (d := m)) j false (!p) (by omega)
    have e : (univ.filter fun a : Cube m => a j = false ∧ a j = false ∧ oddCol a = !p) =
        univ.filter fun a => a j = false ∧ oddCol a = !p := by ext a; simp
    rw [e]; omega
  · have := card_quarter_colour (isProper_oddCol (d := m)) hjj false false (!p) hm
    omega

open Classical in
/-- **Constrained candidates** (l. 109–116): if `(j, p)` is dangerous in row `x`,
then more than `4·2^d` labels of parity `p` give free rungs at `x y` and meet
the bit constraints of both rows. -/
lemma cand_bound_dangerous (h : Lemma6Hyp L Full mis q P F₁ F₀ D) {x y : Cube d} (hxy : x ≠ y)
    {j : Fin m} {p : Bool} (hdx : Dangerous L P D x j p) :
    4 * 2 ^ d < (univ.filter fun a => (IsEven a ↔ p = true) ∧ FreeRung L P x y a ∧
      (∀ j', Dangerous L P D x j' p → a j' = false) ∧
      (∀ j', Dangerous L P D y j' p → a j' = false)).card := by
  classical
  have hm := h.hm
  have hD4 : 4 * D < 2 ^ (m - 1) := by have := h.hW; omega
  have hPm : IsMatchingGraph P := h.pairing.isMatchingGraph
  have hxF : x ∈ Full := by
    by_contra hx; exact h.noDang x hx j p hdx
  -- the second constraint coordinate
  obtain ⟨j', hj'⟩ : ∃ j' : Fin m, ∀ j'', Dangerous L P D y j'' p → j'' = j' := by
    by_cases hy : ∃ j'', Dangerous L P D y j'' p
    · obtain ⟨j'', hj''⟩ := hy
      exact ⟨j'', fun k hk => dangerous_axis (by omega) hPm hD4 hk hj''⟩
    · push Not at hy; exact ⟨j, fun k hk => absurd hk (hy k)⟩
  set Z := univ.filter fun a : Cube m => (IsEven a ↔ p = true) ∧ a j = false ∧ a j' = false
  have hZ : 2 ^ m ≤ 8 * Z.card := card_zero_bits (by omega) p j j'
  set Bad₁ := Z.filter fun a => ¬ P.Adj (x, a) (x, flip j a)
  set Bad₂ := Z.filter fun a => (y, a) ∉ L
  have hB₁ : Bad₁.card ≤ D := by
    refine le_trans (card_le_card ?_) hdx.2
    intro a ha
    simp only [Bad₁, Z, mem_filter, mem_univ, true_and] at ha
    simp only [missCount, mem_filter, mem_univ, true_and]
    exact ⟨ha.1.2.1, ha.1.1, ha.2⟩
  have hB₂ : Bad₂.card ≤ 1 := by
    refine le_trans (card_le_card (t := {mis y}) ?_) (by simp)
    intro a ha
    simp only [Bad₂, mem_filter] at ha
    have := ha.2; rw [h.live] at this; push Not at this
    exact mem_singleton.mpr this.2
  have hsub : Z \ (Bad₁ ∪ Bad₂) ⊆ univ.filter fun a => (IsEven a ↔ p = true) ∧ FreeRung L P x y a ∧
      (∀ j'', Dangerous L P D x j'' p → a j'' = false) ∧
      (∀ j'', Dangerous L P D y j'' p → a j'' = false) := by
    intro a ha
    obtain ⟨haZ, hnot⟩ := mem_sdiff.mp ha
    have hP : P.Adj (x, a) (x, flip j a) := by
      by_contra hc; exact hnot (mem_union_left _ (mem_filter.mpr ⟨haZ, hc⟩))
    have hyL : (y, a) ∈ L := by
      by_contra hc; exact hnot (mem_union_right _ (mem_filter.mpr ⟨haZ, hc⟩))
    obtain ⟨hp, hj, hj'a⟩ := (mem_filter.mp haZ).2
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨hp, ⟨(h.live x a).mpr (Or.inl hxF), hyL, fun hxy' => ?_⟩, ?_, ?_⟩
    · have := hPm _ _ _ hP hxy'
      exact hxy (Prod.ext_iff.mp this).1
    · intro k hk; rw [dangerous_axis (by omega) hPm hD4 hk hdx]; exact hj
    · intro k hk; rw [hj' k hk]; exact hj'a
  have h1 := card_le_card hsub
  have h2 := card_union_le Bad₁ Bad₂
  have h3 := le_card_sdiff (Bad₁ ∪ Bad₂) Z
  have hW := h.hW
  have : (2 : ℕ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  omega

end Cand

/-! ## The proof of Lemma 6 -/

section Main

variable {L : Finset (Cube d × Cube m)} {Full : Finset (Cube d)} {mis : Cube d → Cube m}
  {q : Bool} {P : SimpleGraph (Cube d × Cube m)} {F₁ F₀ : SimpleGraph (Cube d)} {D : ℕ}

/-- The two ends of a request `t = (e, p)` at label `a`. -/
noncomputable def reqEnds (t : Sym2 (Cube d) × Bool) (a : Cube m) : Finset (Cube d × Cube m) := by
  classical exact (univ.filter fun r => r ∈ t.1).image fun r => (r, a)

lemma mem_reqEnds {t : Sym2 (Cube d) × Bool} {a : Cube m} {z : Cube d × Cube m} :
    z ∈ reqEnds t a ↔ z.1 ∈ t.1 ∧ z.2 = a := by
  classical
  simp only [reqEnds, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨hr, rfl⟩
  · rintro ⟨hr, ha⟩; exact ⟨z.1, hr, by rw [← ha]⟩

lemma card_reqEnds_le (t : Sym2 (Cube d) × Bool) (a : Cube m) : (reqEnds t a).card ≤ 2 := by
  classical
  refine card_image_le.trans ?_
  obtain ⟨e, p⟩ := t
  induction e using Sym2.ind with
  | h r r' =>
  refine (card_le_card (t := {r, r'}) ?_).trans card_le_two
  intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl <;> simp

open Classical in
/-- Candidate labels of a request: parity, a free rung, and the bit constraints
of both end rows. -/
noncomputable def reqCand (L : Finset (Cube d × Cube m)) (P : SimpleGraph (Cube d × Cube m))
    (D : ℕ) (t : Sym2 (Cube d) × Bool) : Finset (Cube m) :=
  univ.filter fun a => (IsEven a ↔ t.2 = true) ∧
    (∀ r ∈ t.1, ∀ r' ∈ t.1, r ≠ r' → FreeRung L P r r' a) ∧
    (∀ x ∈ t.1, ∀ j, Dangerous L P D x j t.2 → a j = false)

open Classical in
/-- The requests: `F₁` edges in parity `q`, `F₀` edges in parity `1 - q`. -/
noncomputable def requests (F₁ F₀ : SimpleGraph (Cube d)) (q : Bool) :
    Finset (Sym2 (Cube d) × Bool) :=
  (F₁.edgeFinset ×ˢ {q}) ∪ (F₀.edgeFinset ×ˢ {!q})

open Classical in
lemma mem_requests {t : Sym2 (Cube d) × Bool} :
    t ∈ requests F₁ F₀ q ↔ (t.1 ∈ F₁.edgeSet ∧ t.2 = q) ∨ (t.1 ∈ F₀.edgeSet ∧ t.2 = !q) := by
  obtain ⟨e, p⟩ := t
  simp only [requests, mem_union, mem_product, mem_edgeFinset, mem_singleton]

lemma freeRung_symm {r r' : Cube d} {a : Cube m} (h : FreeRung L P r r' a) : FreeRung L P r' r a :=
  ⟨h.2.1, h.1, fun h' => h.2.2 h'.symm⟩

open Classical in
/-- Every request has more than `4·2^d` candidates (l. 108–116). -/
lemma reqCand_card (h : Lemma6Hyp L Full mis q P F₁ F₀ D) {t : Sym2 (Cube d) × Bool}
    (ht : t ∈ requests F₁ F₀ q) : 4 * 2 ^ d < (reqCand L P D t).card := by
  obtain ⟨e, p⟩ := t
  induction e using Sym2.ind with
  | h r r' =>
  have hedge : (cubeGraph d).Adj r r' ∧
      ((F₁.Adj r r' ∧ p = q) ∨ (F₀.Adj r r' ∧ p = !q)) := by
    rcases mem_requests.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [mem_edgeSet] at h1; exact ⟨h.f₁le h1, Or.inl ⟨h1, h2⟩⟩
    · rw [mem_edgeSet] at h1; exact ⟨h.f₀le h1, Or.inr ⟨h1, h2⟩⟩
  have hrr : r ≠ r' := hedge.1.ne
  have hcand : reqCand L P D (s(r, r'), p) = univ.filter fun a => (IsEven a ↔ p = true) ∧
      FreeRung L P r r' a ∧ (∀ j, Dangerous L P D r j p → a j = false) ∧
      (∀ j, Dangerous L P D r' j p → a j = false) := by
    ext a
    simp only [reqCand, mem_filter, mem_univ, true_and, Sym2.mem_iff]
    constructor
    · rintro ⟨hp, hf, hc⟩
      exact ⟨hp, hf r (Or.inl rfl) r' (Or.inr rfl) hrr, hc r (Or.inl rfl), hc r' (Or.inr rfl)⟩
    · rintro ⟨hp, hf, hc, hc'⟩
      refine ⟨hp, ?_, ?_⟩
      · rintro x (rfl | rfl) y (rfl | rfl) hxy
        · exact absurd rfl hxy
        · exact hf
        · exact freeRung_symm hf
        · exact absurd rfl hxy
      · rintro x (rfl | rfl)
        · exact hc
        · exact hc'
  rw [hcand]
  by_cases hd1 : ∃ j, Dangerous L P D r j p
  · obtain ⟨j, hj⟩ := hd1
    exact cand_bound_dangerous h hrr hj
  by_cases hd2 : ∃ j, Dangerous L P D r' j p
  · obtain ⟨j, hj⟩ := hd2
    have := cand_bound_dangerous h hrr.symm hj
    refine lt_of_lt_of_le this (card_le_card ?_)
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, freeRung_symm ha.2.1, ha.2.2.2, ha.2.2.1⟩
  push Not at hd1 hd2
  rcases hedge.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
  · refine lt_of_lt_of_le (h.stock₁ r r' h1) (card_le_card ?_)
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    exact ⟨ha.1, ha.2, fun j hj => absurd hj (hd1 j), fun j hj => absurd hj (hd2 j)⟩
  · refine lt_of_lt_of_le (h.stock₀ r r' h1) (card_le_card ?_)
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    refine ⟨?_, ha.2, fun j hj => absurd hj (hd1 j), fun j hj => absurd hj (hd2 j)⟩
    rw [ha.1]; cases q <;> simp

end Main


section Theorem

variable {L : Finset (Cube d × Cube m)} {Full : Finset (Cube d)} {mis : Cube d → Cube m}
  {q : Bool} {P : SimpleGraph (Cube d × Cube m)} {F₁ F₀ : SimpleGraph (Cube d)} {D : ℕ}

lemma sym2_out_eq {α : Type*} (e : Sym2 α) : s(e.out.1, e.out.2) = e := Quot.out_eq e

lemma isEven_iff_bool_eq {a : Cube m} {b b' : Bool} (h : IsEven a ↔ b = true)
    (h' : IsEven a ↔ b' = true) : b = b' := by
  cases b <;> cases b' <;> simp_all

lemma rowHalfLayer_matching (r : Cube d) (j : Fin m) (e : Bool) :
    IsMatchingSet (rowHalfLayer r j e) := by
  intro e₁ h₁ e₂ h₂ hne z hz₁ hz₂
  obtain ⟨v, hv, -, rfl⟩ := mem_rowHalfLayer.mp h₁
  obtain ⟨w, hw, -, rfl⟩ := mem_rowHalfLayer.mp h₂
  apply hne
  rcases Sym2.mem_iff.mp hz₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hz₂ with h | h <;>
    obtain ⟨-, h⟩ := Prod.mk.inj h
  · rw [h]
  · have := congrFun h j; rw [flip_apply_self, hv, hw] at this; simp at this
  · have := congrFun h j; rw [flip_apply_self, hv, hw] at this; simp at this
  · rw [flip_injective j h]

lemma mem_rowCell {r r' : Cube d} {x y a : Cube m} :
    (r', a) ∈ rowCell r x y ↔ r' = r ∧ a ≠ x ∧ a ≠ y := by
  simp only [rowCell, mem_map, mem_punctured, rowEmb]
  constructor
  · rintro ⟨b, hb, he⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact ⟨rfl, hb⟩
  · rintro ⟨rfl, hb⟩; exact ⟨a, hb, rfl⟩

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Lemma 6** (`signed-row-routing.md` l. 71–133), assuming the Fink–Mütze
two-fault theorem: under the hypotheses `Lemma6Hyp`, `P` has a companion in
the prepared host `Q_d □ Q_m`. -/
theorem lemma6 (hFM : FinkMutzeTwoFault) (h : Lemma6Hyp L Full mis q P F₁ F₀ D) :
    ∃ F, IsCompanionOn (boxHost d m) L P F := by
  have hm := h.hm
  have hPm : IsMatchingGraph P := h.pairing.isMatchingGraph
  have : Nonempty (Cube m) := ⟨fun _ => false⟩
  set T := requests F₁ F₀ q with hT
  -- number of requests
  have hTcard : T.card ≤ 2 ^ d := by
    have h1 := h.f₁.two_mul_card_edgeFinset
    have h0 := (isPairingOn_univ_iff.mpr h.f₀).two_mul_card_edgeFinset
    have hF : Full.card ≤ 2 ^ d := (card_le_univ _).trans (by
      rw [← card_univ, card_cube])
    rw [card_cube] at h0
    have := card_union_le (F₁.edgeFinset ×ˢ ({q} : Finset Bool)) (F₀.edgeFinset ×ˢ {!q})
    rw [card_product, card_product, card_singleton, card_singleton] at this
    simp only [hT, requests]
    omega
  -- the requests are cube edges
  have hreq : ∀ t ∈ T, ∀ x ∈ t.1, ∀ y ∈ t.1, x ≠ y →
      (cubeGraph d).Adj x y ∧ ((F₁.Adj x y ∧ t.2 = q) ∨ (F₀.Adj x y ∧ t.2 = !q)) := by
    intro t ht x hx y hy hxy
    have he : t.1 = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
    rcases mem_requests.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [he, mem_edgeSet] at h1; exact ⟨h.f₁le h1, Or.inl ⟨h1, h2⟩⟩
    · rw [he, mem_edgeSet] at h1; exact ⟨h.f₀le h1, Or.inr ⟨h1, h2⟩⟩
  have hnd : ∀ t ∈ T, ¬ t.1.IsDiag := by
    intro t ht hd
    rcases mem_requests.mp ht with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact (SimpleGraph.not_isDiag_of_mem_edgeSet _ h1) hd
    · exact (SimpleGraph.not_isDiag_of_mem_edgeSet _ h1) hd
  -- every member of a request edge has a partner in it
  have hother : ∀ t ∈ T, ∀ x ∈ t.1, ∃ y ∈ t.1, y ≠ x := by
    intro t ht x hx
    exact ⟨Sym2.Mem.other hx, Sym2.other_mem hx, Sym2.other_ne (hnd t ht) hx⟩
  -- the protected spanning forest of `𝒬`
  obtain ⟨T₀, hT₀le, hT₀ac, hT₀reach⟩ := (rowCross P).exists_isAcyclic_reachable_eq_le
  have : Nonempty (Cube d) := ⟨fun _ => false⟩
  have hT₀card : T₀.edgeFinset.card + 1 ≤ 2 ^ d := by
    have := hT₀ac.ncard_edgeSet_add_one_le_card
    rwa [← coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card,
      ← card_univ, card_cube] at this
  choose! rp rp' hrp using fun (p : Cube d × Cube d) (hp : T₀.Adj p.1 p.2) => (hT₀le hp).2
  set Prot : Finset (Cube d × Cube m) := T₀.edgeFinset.biUnion fun e =>
    {(e.out.1, rp e.out), (e.out.2, rp' e.out)}
  have hProt : Prot.card ≤ 2 * T₀.edgeFinset.card := by
    refine card_biUnion_le.trans ?_
    calc ∑ e ∈ T₀.edgeFinset, ({(e.out.1, rp e.out), (e.out.2, rp' e.out)} :
          Finset (Cube d × Cube m)).card ≤ ∑ _e ∈ T₀.edgeFinset, 2 :=
          sum_le_sum fun e _ => card_le_two
      _ = 2 * T₀.edgeFinset.card := by rw [sum_const, smul_eq_mul, mul_comm]
  -- sequential selection of the requested rungs
  obtain ⟨ℓ, hℓ⟩ := sequential_select P hPm Prot (reqCand L P D) reqEnds
    (by
      intro t z
      refine (card_le_card (t := {z.2}) ?_).trans (by simp)
      intro a ha
      exact mem_singleton.mpr ((mem_reqEnds.mp (mem_filter.mp ha).2).2).symm)
    card_reqEnds_le T (by
      intro t ht
      have := reqCand_card h ht
      omega)
  have hcand : ∀ t ∈ T, ℓ t ∈ reqCand L P D t := fun t ht => (hℓ t ht).1
  have hparity : ∀ t ∈ T, (IsEven (ℓ t) ↔ t.2 = true) := fun t ht =>
    ((mem_filter.mp (hcand t ht)).2).1
  have hfree : ∀ t ∈ T, ∀ r ∈ t.1, ∀ r' ∈ t.1, r ≠ r' → FreeRung L P r r' (ℓ t) := fun t ht =>
    ((mem_filter.mp (hcand t ht)).2).2.1
  have hbits : ∀ t ∈ T, ∀ x ∈ t.1, ∀ j, Dangerous L P D x j t.2 → (ℓ t) j = false :=
    fun t ht => ((mem_filter.mp (hcand t ht)).2).2.2
  -- distinct requests have disjoint ends
  have hends_uniq : ∀ t ∈ T, ∀ t' ∈ T, ∀ z, z ∈ reqEnds t (ℓ t) → z ∈ reqEnds t' (ℓ t') →
      t = t' := by
    intro t ht t' ht' z hz hz'
    obtain ⟨hz1, hz2⟩ := mem_reqEnds.mp hz
    obtain ⟨hz1', hz2'⟩ := mem_reqEnds.mp hz'
    have hpar : t.2 = t'.2 := isEven_iff_bool_eq (hz2 ▸ hparity t ht) (hz2' ▸ hparity t' ht')
    obtain ⟨e, p⟩ := t; obtain ⟨e', p'⟩ := t'
    simp only at hpar hz1 hz1'; subst hpar
    rcases mem_requests.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases mem_requests.mp ht' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact Prod.ext (h.f₁.edge_eq h1 h1' hz1 hz1') rfl
    · simp only at h2 h2'; rw [h2] at h2'; cases q <;> simp at h2'
    · simp only at h2 h2'; rw [h2] at h2'; cases q <;> simp at h2'
    · exact Prod.ext ((isPairingOn_univ_iff.mpr h.f₀).edge_eq h1 h1' hz1 hz1') rfl
  -- the matching of selected rungs
  let J : SimpleGraph (Cube d × Cube m) :=
    { Adj := fun x y => x ≠ y ∧ ∃ t ∈ T, x ∈ reqEnds t (ℓ t) ∧ y ∈ reqEnds t (ℓ t)
      symm := ⟨fun _ _ ⟨hne, t, ht, hx, hy⟩ => ⟨hne.symm, t, ht, hy, hx⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hJcov : ∀ x, (∃ y, J.Adj x y) ↔ ∃ t ∈ T, x ∈ reqEnds t (ℓ t) := by
    intro x
    constructor
    · rintro ⟨y, -, t, ht, hx, -⟩; exact ⟨t, ht, hx⟩
    · rintro ⟨t, ht, hx⟩
      obtain ⟨hx1, hx2⟩ := mem_reqEnds.mp hx
      obtain ⟨r', hr', hne⟩ := hother t ht x.1 hx1
      refine ⟨(r', ℓ t), fun h => hne (Prod.ext_iff.mp h).1.symm, t, ht, hx,
        mem_reqEnds.mpr ⟨hr', rfl⟩⟩
  have hJm : IsMatchingGraph J := by
    rintro x y z ⟨hxy, t, ht, hx, hy⟩ ⟨hxz, t', ht', hx', hz⟩
    have htt := hends_uniq t ht t' ht' x hx hx'
    subst htt
    by_contra hyz
    have hsub : ({x, y, z} : Finset _) ⊆ reqEnds t (ℓ t) := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have := (card_le_card hsub).trans (card_reqEnds_le t (ℓ t))
    rw [card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz] at this
    omega
  have hJrow : ∀ x y, J.Adj x y → ∃ t ∈ T, x.1 ∈ t.1 ∧ y.1 ∈ t.1 ∧ x.1 ≠ y.1 ∧
      x.2 = ℓ t ∧ y.2 = ℓ t := by
    rintro x y ⟨hxy, t, ht, hx, hy⟩
    obtain ⟨hx1, hx2⟩ := mem_reqEnds.mp hx
    obtain ⟨hy1, hy2⟩ := mem_reqEnds.mp hy
    exact ⟨t, ht, hx1, hy1, fun h => hxy (Prod.ext h (hx2.trans hy2.symm)), hx2, hy2⟩
  have hJle : J ≤ boxHost d m := by
    intro x y hxy
    obtain ⟨t, ht, hx1, hy1, hne, hx2, hy2⟩ := hJrow x y hxy
    exact Or.inl ⟨(hreq t ht _ hx1 _ hy1 hne).1, hx2.trans hy2.symm⟩
  have hJfree : ∀ x y, J.Adj x y → FreeRung L P x.1 y.1 x.2 ∧ x.2 = y.2 := by
    intro x y hxy
    obtain ⟨t, ht, hx1, hy1, hne, hx2, hy2⟩ := hJrow x y hxy
    rw [hx2]; exact ⟨hfree t ht _ hx1 _ hy1 hne, hy2.symm⟩
  have hJW : ∀ x y, J.Adj x y → x ∈ L := by
    intro x y hxy
    have := (hJfree x y hxy).1.1
    rwa [Prod.mk.eta] at this
  have hJdisj : Disjoint P J := by
    rw [disjoint_iff_inf_le]
    rintro x y ⟨hP, hJ⟩
    obtain ⟨hf, h2⟩ := hJfree x y hJ
    apply hf.2.2
    have hx : (x.1, x.2) = x := Prod.mk.eta
    have hy : (y.1, x.2) = y := by rw [h2]
    rw [hx, hy]; exact hP
  have hno : ∀ x y, P.Adj x y → (∃ z, J.Adj x z) → (∃ z, J.Adj y z) → False := by
    intro x y hxy hx hy
    obtain ⟨t, ht, hxt⟩ := (hJcov x).mp hx
    obtain ⟨t', ht', hyt'⟩ := (hJcov y).mp hy
    by_cases htt : t = t'
    · subst htt
      have hne : x ≠ y := hxy.ne
      obtain ⟨hx1, hx2⟩ := mem_reqEnds.mp hxt
      obtain ⟨hy1, hy2⟩ := mem_reqEnds.mp hyt'
      have hf := hfree t ht x.1 hx1 y.1 hy1 (fun h => hne (Prod.ext h (hx2.trans hy2.symm)))
      apply hf.2.2
      have e1 : (x.1, ℓ t) = x := by rw [← hx2]
      have e2 : (y.1, ℓ t) = y := by rw [← hy2]
      rw [e1, e2]; exact hxy
    · exact (hℓ t ht).2.2 t' ht' (Ne.symm htt) x hxt y hyt' hxy
  have hsupp : SuppData (boxHost d m) L P J :=
    ⟨h.pairing, hJle, hJm, hJW, hJdisj, ends_of_no_pair h.pairing hno⟩
  set L'' := unmatchedBy J L with hL''def
  set P'' := suppressed L P J with hP''def
  -- the ports of each row
  choose! m₁ hm₁ using fun r (hr : r ∈ Full) => h.f₁.exists hr
  choose m₀ hm₀ using fun r => (h.f₀ r).exists
  have ht₁ : ∀ r ∈ Full, (s(r, m₁ r), q) ∈ T := fun r hr =>
    mem_requests.mpr (Or.inl ⟨(mem_edgeSet _).mpr (hm₁ r hr), rfl⟩)
  have ht₀ : ∀ r, (s(r, m₀ r), !q) ∈ T := fun r =>
    mem_requests.mpr (Or.inr ⟨(mem_edgeSet _).mpr (hm₀ r), rfl⟩)
  set dq : Cube d → Cube m := fun r => if r ∈ Full then ℓ (s(r, m₁ r), q) else mis r
  set dn : Cube d → Cube m := fun r => ℓ (s(r, m₀ r), !q)
  have hdqp : ∀ r, IsEven (dq r) ↔ q = true := by
    intro r; simp only [dq]; split_ifs with hr
    · exact hparity _ (ht₁ r hr)
    · exact h.misPar r hr
  have hdnp : ∀ r, IsEven (dn r) ↔ q = false := by
    intro r; have := hparity _ (ht₀ r); simp only [dn] at this ⊢; rw [this]; cases q <;> simp
  have hdqdn : ∀ r, dq r ≠ dn r := by
    intro r he; have h1 := hdqp r; rw [he, hdnp r] at h1; cases q <;> simp at h1
  -- which labels of a row are matched by `J`
  have hcov : ∀ r a, (∃ y, J.Adj (r, a) y) ↔ (a = dn r ∨ (r ∈ Full ∧ a = dq r)) := by
    intro r a
    rw [hJcov]
    constructor
    · rintro ⟨t, ht, hrt⟩
      obtain ⟨hr1, hr2⟩ := mem_reqEnds.mp hrt
      simp only at hr1 hr2
      rcases mem_requests.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hrF : r ∈ Full := by
          have := Sym2.other_spec hr1
          rw [← this, mem_edgeSet] at h1
          exact h.f₁.supp _ _ h1
        have he := h.f₁.edge_eq h1 ((mem_edgeSet _).mpr (hm₁ r hrF)) hr1 (Sym2.mem_mk_left _ _)
        right; refine ⟨hrF, ?_⟩
        simp only [dq, hrF, ite_true]; rw [hr2]; congr 1; exact Prod.ext he h2
      · have he := (isPairingOn_univ_iff.mpr h.f₀).edge_eq h1 ((mem_edgeSet _).mpr (hm₀ r)) hr1
          (Sym2.mem_mk_left _ _)
        left; simp only [dn]; rw [hr2]; congr 1; exact Prod.ext he h2
    · rintro (ha | ⟨hrF, ha⟩)
      · exact ⟨_, ht₀ r, mem_reqEnds.mpr ⟨Sym2.mem_mk_left _ _, ha⟩⟩
      · refine ⟨_, ht₁ r hrF, mem_reqEnds.mpr ⟨Sym2.mem_mk_left _ _, ?_⟩⟩
        simp only [dq, hrF, ite_true] at ha; exact ha
  have hL''mem : ∀ r a, (r, a) ∈ L'' ↔ a ≠ dq r ∧ a ≠ dn r := by
    intro r a
    rw [mem_unmatchedBy, h.live, hcov]
    by_cases hrF : r ∈ Full
    · simp only [dq, hrF, ite_true, true_or, true_and]; tauto
    · simp only [dq, hrF, ite_false, false_or, false_and, or_false]
  -- the two deletions of each row, even one first
  set xr : Cube d → Cube m := fun r => if q then dq r else dn r
  set yr : Cube d → Cube m := fun r => if q then dn r else dq r
  have hxr : ∀ r, IsEven (xr r) := by
    intro r; simp only [xr]; cases hq : q
    · simp only [Bool.false_eq_true, ite_false]; exact (hdnp r).mpr hq
    · simp only [ite_true]; exact (hdqp r).mpr hq
  have hyr : ∀ r, ¬ IsEven (yr r) := by
    intro r; simp only [yr]; cases hq : q
    · simp only [Bool.false_eq_true, ite_false]; rw [hdqp r, hq]; simp
    · simp only [ite_true]; rw [hdnp r, hq]; simp
  have hdel : ∀ r a, (a ≠ xr r ∧ a ≠ yr r) ↔ (a ≠ dq r ∧ a ≠ dn r) := by
    intro r a; simp only [xr, yr]; cases q <;> simp only [Bool.false_eq_true, ite_false,
      ite_true] <;> tauto
  set cell : Cube d → Finset (Cube d × Cube m) := fun r => rowCell r (xr r) (yr r)
  have hcell : ∀ r z, z ∈ cell r ↔ z.1 = r ∧ z ∈ L'' := by
    rintro r ⟨r', a⟩
    simp only [cell, mem_rowCell, hL''mem, hdel]
    constructor
    · rintro ⟨rfl, h'⟩; exact ⟨rfl, h'⟩
    · rintro ⟨rfl, h'⟩; exact ⟨rfl, h'⟩
  have hLbig : univ.biUnion cell = L'' := by
    ext z; simp only [mem_biUnion, mem_univ, true_and, hcell]
    exact ⟨fun ⟨_, _, hz⟩ => hz, fun hz => ⟨z.1, rfl, hz⟩⟩
  have hunm : ∀ z, z ∈ L → (¬ ∃ y, J.Adj z y) → z ∈ L'' := fun z hz hn =>
    mem_unmatchedBy.mpr ⟨hz, hn⟩
  -- the new crossing graph on rows
  let G'' : SimpleGraph (Cube d) :=
    { Adj := fun r r' => r ≠ r' ∧ ∃ u ∈ cell r, ∃ v ∈ cell r', P''.Adj u v
      symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, huv⟩ => ⟨hne.symm, v, hv, u, hu, huv.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hG''pair : ∀ u v, P''.Adj u v → G''.Reachable u.1 v.1 := by
    intro u v huv
    by_cases he : u.1 = v.1
    · rw [he]
    · exact Adj.reachable ⟨he, u, (hcell _ _).mpr ⟨rfl, huv.1⟩, v,
        (hcell _ _).mpr ⟨rfl, huv.2.1⟩, huv⟩
  -- protected pairs survive suppression
  have hT₀G : ∀ r r', T₀.Adj r r' → G''.Reachable r r' := by
    intro r r' hrr
    set e := s(r, r')
    have he : e ∈ T₀.edgeFinset := (mem_edgeFinset).mpr hrr
    have hout : T₀.Adj e.out.1 e.out.2 := by
      have := (mem_edgeFinset).mp he
      rw [← sym2_out_eq e] at this; exact this
    have hpair := hrp e.out hout
    set u : Cube d × Cube m := (e.out.1, rp e.out)
    set v : Cube d × Cube m := (e.out.2, rp' e.out)
    have huP : u ∈ Prot := mem_biUnion.mpr ⟨e, he, by simp [u]⟩
    have hvP : v ∈ Prot := mem_biUnion.mpr ⟨e, he, by simp [v]⟩
    have hfreeProt : ∀ z ∈ Prot, ¬ ∃ y, J.Adj z y := by
      intro z hz hJ
      obtain ⟨t, ht, hzt⟩ := (hJcov z).mp hJ
      exact (hℓ t ht).2.1 z hzt hz
    have huL : u ∈ L'' := hunm u (h.pairing.supp _ _ hpair) (hfreeProt u huP)
    have hvL : v ∈ L'' := hunm v (h.pairing.mem_right hpair) (hfreeProt v hvP)
    have hadj : P''.Adj u v := ⟨huL, hvL, hpair.ne, Adj.reachable (Or.inl hpair)⟩
    have := hG''pair u v hadj
    have hrr' : ({e.out.1, e.out.2} : Set (Cube d)) = {r, r'} := by
      have := sym2_out_eq e
      rcases Sym2.eq_iff.mp this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, Set.pair_comm]
    have h1 : e.out.1 = r ∨ e.out.1 = r' := by
      have : e.out.1 ∈ ({r, r'} : Set (Cube d)) := hrr' ▸ (by simp)
      simpa using this
    have h2 : e.out.2 = r ∨ e.out.2 = r' := by
      have : e.out.2 ∈ ({r, r'} : Set (Cube d)) := hrr' ▸ (by simp)
      simpa using this
    have hne : e.out.1 ≠ e.out.2 := hout.ne
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [← h1, ← h2]; exact this
    · rw [← h1, ← h2]; exact this.symm
    · exact absurd (h1.trans h2.symm) hne
  have hcrossG : ∀ r r', (rowCross P).Reachable r r' → G''.Reachable r r' := by
    intro r r' hr
    rw [← hT₀reach] at hr
    exact reachable_of_adj_reachable hT₀G hr
  -- each request connects its two rows in the new crossing graph
  have hreqG : ∀ t ∈ T, ∀ r ∈ t.1, ∀ r' ∈ t.1, G''.Reachable r r' := by
    intro t ht r hr r' hr'
    by_cases hrr : r = r'
    · rw [hrr]
    set u : Cube d × Cube m := (r, ℓ t)
    set v : Cube d × Cube m := (r', ℓ t)
    have huJ : J.Adj u v := ⟨fun he => hrr (Prod.ext_iff.mp he).1, t, ht,
      mem_reqEnds.mpr ⟨hr, rfl⟩, mem_reqEnds.mpr ⟨hr', rfl⟩⟩
    have huL := hJW u v huJ
    have hvL := hJW v u huJ.symm
    obtain ⟨u', hu'⟩ := h.pairing.exists huL
    obtain ⟨v', hv'⟩ := h.pairing.exists hvL
    have hu'u : ¬ ∃ y, J.Adj u' y := fun hc => hno u u' hu' ⟨v, huJ⟩ hc
    have hv'v : ¬ ∃ y, J.Adj v' y := fun hc => hno v v' hv' ⟨u, huJ.symm⟩ hc
    have hu'L := hunm u' (h.pairing.mem_right hu') hu'u
    have hv'L := hunm v' (h.pairing.mem_right hv') hv'v
    have hne : u' ≠ v' := by
      rintro rfl
      exact huJ.1 (hPm _ _ _ hu'.symm hv'.symm)
    have hadj : P''.Adj u' v' := ⟨hu'L, hv'L, hne,
      ((Adj.reachable (Or.inl hu'.symm)).trans (Adj.reachable (Or.inr huJ))).trans
        (Adj.reachable (Or.inl hv'))⟩
    have h1 := hG''pair u' v' hadj
    have h2 : (rowCross P).Reachable r u'.1 := by
      by_cases he : r = u'.1
      · rw [he]
      · exact Adj.reachable ⟨he, ℓ t, u'.2, hu'⟩
    have h3 : (rowCross P).Reachable r' v'.1 := by
      by_cases he : r' = v'.1
      · rw [he]
      · exact Adj.reachable ⟨he, ℓ t, v'.2, hv'⟩
    exact ((hcrossG _ _ h2).trans h1).trans (hcrossG _ _ h3).symm
  have hG''conn : G''.Connected := by
    refine Connected.mk fun r r' => ?_
    refine reachable_of_adj_reachable ?_ (h.conn.preconnected r r')
    rintro x y ((hxy | hxy) | hxy)
    · exact hcrossG x y hxy.reachable
    · have hx : x ∈ Full := h.f₁.supp _ _ hxy
      have hy := h.f₁.eq (hm₁ x hx) hxy
      exact hreqG _ (ht₁ x hx) x (Sym2.mem_mk_left _ _) y (hy ▸ Sym2.mem_mk_right _ _)
    · have hy := (isPairingOn_univ_iff.mpr h.f₀).eq (hm₀ x) hxy
      exact hreqG _ (ht₀ x) x (Sym2.mem_mk_left _ _) y (hy ▸ Sym2.mem_mk_right _ _)
  have hcross : (crossGraph P'' cell univ).Connected := by
    let e : crossGraph P'' cell univ ≃g G'' :=
      { toEquiv := Equiv.subtypeUnivEquiv (fun _ => mem_univ _)
        map_rel_iff' := by
          intro a b
          simp only [crossGraph, G'', Equiv.subtypeUnivEquiv_apply]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (congrArg Subtype.val h), h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨fun h => h1 (Subtype.ext h), h2⟩ }
    exact e.symm.connected_iff.mp hG''conn
  -- intact half-layers miss at least `R` pairs of the new pairing
  have hNew : (P''.edgeFinset.filter fun e => e ∉ P.edgeSet).card ≤ J.edgeFinset.card := by
    convert card_new_pairs_le h.pairing hJm hJW hno using 2
    ext e; simp only [mem_edgeFinset]
  have hJcard : J.edgeFinset.card ≤ T.card := by
    refine (card_le_card (t := T.image fun t => Sym2.map (fun r => ((r, ℓ t) : Cube d × Cube m)) t.1)
      ?_).trans card_image_le
    intro e he
    induction e using Sym2.ind with
    | h x y =>
    have hxy := (mem_edgeFinset).mp he
    obtain ⟨t, ht, hx1, hy1, hne, hx2, hy2⟩ := hJrow x y hxy
    refine mem_image.mpr ⟨t, ht, ?_⟩
    rw [(Sym2.mem_and_mem_iff hne).mp ⟨hx1, hy1⟩, Sym2.map_mk]
    have e1 : ((x.1, ℓ t) : Cube d × Cube m) = x := Prod.ext rfl hx2.symm
    have e2 : ((y.1, ℓ t) : Cube d × Cube m) = y := Prod.ext rfl hy2.symm
    rw [e1, e2]
  have hR : ∀ i ∈ (univ : Finset (Cube d)), ∀ H ∈ rowForb i (xr i) (yr i),
      (2 * m - 1) * (((univ : Finset (Cube d)).card - 1) * (m + 1) + 2) ≤
        (H.filter fun e => e ∉ P''.edgeSet).card := by
    intro r _ H hH
    obtain ⟨j, e, hint, rfl⟩ := mem_rowForb.mp hH
    have hRI : RowIntact L r j e := by
      intro v hv he
      have hv' := hint v hv he
      have h1 := (hdel r v).mp ⟨hv'.1, hv'.2.1⟩
      have h2 := (hdel r (flip j v)).mp ⟨hv'.2.2.1, hv'.2.2.2⟩
      constructor
      · rw [h.live]; by_cases hrF : r ∈ Full
        · exact Or.inl hrF
        · right; have := h1.1; simp only [dq, hrF, ite_false] at this; exact this
      · rw [h.live]; by_cases hrF : r ∈ Full
        · exact Or.inl hrF
        · right; have := h2.1; simp only [dq, hrF, ite_false] at this; exact this
    have hnotD : ¬ Dangerous L P D r j e := by
      by_cases hrF : r ∈ Full
      · intro hdang
        -- the port of parity `e` meets the half-layer
        have key : ∀ t ∈ T, r ∈ t.1 → t.2 = e → ℓ t = dq r ∨ ℓ t = dn r → False := by
          intro t ht hrt hte hlab
          have hbit := hbits t ht r hrt j (hte ▸ hdang)
          have hpar : IsEven (ℓ t) ↔ e = true := hte ▸ hparity t ht
          have := hint (ℓ t) hbit hpar
          have h1 := (hdel r (ℓ t)).mp ⟨this.1, this.2.1⟩
          rcases hlab with hl | hl
          · exact h1.1 hl
          · exact h1.2 hl
        by_cases heq : e = q
        · exact key _ (ht₁ r hrF) (Sym2.mem_mk_left _ _) heq.symm
            (Or.inl (by simp only [dq, hrF, ite_true]))
        · have : e = !q := by cases e <;> cases q <;> simp_all
          exact key _ (ht₀ r) (Sym2.mem_mk_left _ _) this.symm (Or.inr rfl)
      · exact h.noDang r hrF j e
    have hmiss : D < missCount P r j e := by
      by_contra hc; push Not at hc; exact hnotD ⟨hRI, hc⟩
    set MV := univ.filter fun v : Cube m =>
      v j = false ∧ (IsEven v ↔ e = true) ∧ ¬ P.Adj (r, v) (r, flip j v)
    have hMV : MV.card = missCount P r j e := by simp only [MV, missCount]
    set f : Cube m → Sym2 (Cube d × Cube m) := fun v => s((r, v), (r, flip j v))
    have hfinj : Set.InjOn f MV := by
      intro v hv w hw hvw
      have hvj := (mem_filter.mp hv).2.1
      have hwj := (mem_filter.mp hw).2.1
      rcases Sym2.eq_iff.mp hvw with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact (Prod.mk.inj h1).2
      · have := congrFun (Prod.mk.inj h1).2 j
        rw [flip_apply_self, hvj, hwj] at this; simp at this
    have hsub : (MV.image f) \ (P''.edgeFinset.filter fun e => e ∉ P.edgeSet) ⊆
        (rowHalfLayer r j e).filter fun e => e ∉ P''.edgeSet := by
      intro g hg
      obtain ⟨hg1, hg2⟩ := mem_sdiff.mp hg
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hg1
      obtain ⟨hvj, hve, hvP⟩ := (mem_filter.mp hv).2
      refine mem_filter.mpr ⟨mem_rowHalfLayer.mpr ⟨v, hvj, hve, rfl⟩, fun hin => hg2 ?_⟩
      exact mem_filter.mpr ⟨(mem_edgeFinset).mpr hin, fun hP => hvP ((mem_edgeSet _).mp hP)⟩
    have h1 := card_le_card hsub
    have h2 := le_card_sdiff (P''.edgeFinset.filter fun e => e ∉ P.edgeSet) (MV.image f)
    rw [card_image_of_injOn hfinj, hMV] at h2
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hDd := h.hD
    omega
  -- gluing the punctured rows (Lemma 4)
  have hsetup : GluingSetup (boxHost d m) cell (fun r => rowForb r (xr r) (yr r)) m :=
    { disj := fun i j hij => Finset.disjoint_left.mpr fun z hz hz' =>
        hij (((hcell i z).mp hz).1.symm.trans ((hcell j z).mp hz').1)
      even := by
        intro i
        have hne : yr i ≠ xr i := fun he => hyr i (he ▸ hxr i)
        simp only [cell, rowCell, card_map, punctured]
        rw [card_erase_of_mem (mem_erase.mpr ⟨hne, mem_univ _⟩), card_erase_of_mem (mem_univ _),
          card_cube]
        refine ⟨2 ^ (m - 1) - 1, ?_⟩
        have : (2 : ℕ) ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
        have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
        omega
      forb_card := fun i => rowForb_card_le i (hxr i) (hyr i)
      good := fun i L' hL' hno' => row_good hFM hm (hxr i) (hyr i) i L' hL' hno' }
  have hP''pair : IsPairingOn (univ.biUnion cell) P'' := by
    rw [hLbig]; exact hsupp.suppressed_isPairing
  have hmatch : ∀ i ∈ (univ : Finset (Cube d)), ∀ H ∈ rowForb i (xr i) (yr i),
      IsMatchingSet H := by
    intro i _ H hH
    obtain ⟨j, e, -, rfl⟩ := mem_rowForb.mp hH
    exact rowHalfLayer_matching i j e
  have hinside : ∀ i ∈ (univ : Finset (Cube d)), ∀ H ∈ rowForb i (xr i) (yr i), ∀ g ∈ H,
      ∀ z ∈ g, z ∈ cell i := by
    intro i _ H hH g hg z hz
    obtain ⟨j, e, hint, rfl⟩ := mem_rowForb.mp hH
    obtain ⟨v, hv, he, rfl⟩ := mem_rowHalfLayer.mp hg
    have hv' := hint v hv he
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact mem_rowCell.mpr ⟨rfl, hv'.1, hv'.2.1⟩
    · exact mem_rowCell.mpr ⟨rfl, hv'.2.2.1, hv'.2.2.2⟩
  obtain ⟨F, hF, -⟩ := guarded_gluing hsetup univ univ_nonempty P'' hP''pair hcross hmatch
    hinside hR
  rw [hLbig] at hF
  exact ⟨F ⊔ J, hsupp.expand hF⟩

end Theorem

end X1362
