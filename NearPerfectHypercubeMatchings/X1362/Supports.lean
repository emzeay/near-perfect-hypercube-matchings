import X1362.QuarterSplit

/-!
# Random supports

`packet-transport.md` l. 128–138. Each coordinate gets one of five symbols:
`0` (unused) or one of the four supports `1, …, 4`. Assignments with all
four supports of odd size are counted by parity characters:
`16 · #{all odd} = 5^m - 4·3^m + 6 - 4(-1)^m + (-3)^m`.
-/

namespace X1362

open Finset

variable {m : ℕ}

/-- The size of support `s` under the assignment `f`. -/
def suppSize (f : Fin m → Fin 5) (s : Fin 5) : ℕ := (univ.filter fun i => f i = s).card

/-- The parity character `(-1)^{|f⁻¹(s)|}`. -/
lemma neg_one_pow_suppSize (f : Fin m → Fin 5) (s : Fin 5) :
    ((-1 : ℤ)) ^ suppSize f s = ∏ i, (if f i = s then -1 else 1) := by
  classical
  unfold suppSize
  rw [prod_ite, prod_const_one, mul_one, prod_const]

/-- **The character sum**: `Σ_f ∏_{s ∈ S} (-1)^{|f⁻¹(s)|} = (5 - 2|S|)^m`. -/
lemma sum_char (S : Finset (Fin 5)) :
    ∑ f : Fin m → Fin 5, ∏ s ∈ S, ((-1 : ℤ)) ^ suppSize f s = (5 - 2 * S.card : ℤ) ^ m := by
  classical
  have : ∀ f : Fin m → Fin 5, ∏ s ∈ S, ((-1 : ℤ)) ^ suppSize f s =
      ∏ i, (if f i ∈ S then -1 else 1) := by
    intro f
    simp_rw [neg_one_pow_suppSize]
    rw [prod_comm]
    apply prod_congr rfl; intro i _
    rw [prod_ite_eq]
  simp_rw [this]
  rw [← Fintype.prod_sum (fun _ c => if c ∈ S then (-1 : ℤ) else 1)]
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hS : (univ.filter fun c : Fin 5 => c ∈ S) = S := by ext; simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 5))) (fun c => c ∈ S)
  rw [hS, card_univ, Fintype.card_fin] at h2
  rw [hS]
  have : ((univ.filter fun c : Fin 5 => c ∉ S).card : ℤ) = 5 - S.card := by
    have h3 : ((S.card + (univ.filter fun c : Fin 5 => c ∉ S).card : ℕ) : ℤ) = 5 := by
      rw [h2]; norm_num
    push_cast at h3; linarith
  rw [this]; ring

/-- The four support symbols. -/
def suppSyms : Finset (Fin 5) := univ.erase 0

lemma card_suppSyms : suppSyms.card = 4 := by simp [suppSyms]

/-- **The parity count**:
`16 · #{all four supports odd} = Σ_{S ⊆ supports} (-1)^{|S|} (5 - 2|S|)^m`. -/
lemma sixteen_allOdd :
    (16 * ((univ : Finset (Fin m → Fin 5)).filter fun f =>
        ∀ s ∈ suppSyms, Odd (suppSize f s)).card : ℤ) =
      ∑ S ∈ suppSyms.powerset, (-1 : ℤ) ^ S.card * (5 - 2 * S.card : ℤ) ^ m := by
  classical
  have hf : ∀ f : Fin m → Fin 5, (if ∀ s ∈ suppSyms, Odd (suppSize f s) then (16 : ℤ) else 0) =
      ∏ s ∈ suppSyms, (1 + -((-1 : ℤ) ^ suppSize f s)) := by
    intro f
    by_cases h : ∀ s ∈ suppSyms, Odd (suppSize f s)
    · rw [if_pos h, prod_congr rfl (fun s hs => by rw [(h s hs).neg_one_pow]), prod_const,
        card_suppSyms]; norm_num
    · rw [if_neg h]
      push Not at h
      obtain ⟨s, hs, hev⟩ := h
      apply (prod_eq_zero hs _).symm
      rw [hev.neg_one_pow]; ring
  have : (16 * ((univ : Finset (Fin m → Fin 5)).filter fun f =>
      ∀ s ∈ suppSyms, Odd (suppSize f s)).card : ℤ) =
      ∑ f : Fin m → Fin 5, ∏ s ∈ suppSyms, (1 + -((-1 : ℤ) ^ suppSize f s)) := by
    simp_rw [← hf]; rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]; ring
  rw [this]
  simp_rw [prod_one_add, prod_neg]
  rw [sum_comm]
  apply sum_congr rfl; intro S _
  rw [← mul_sum, sum_char]

/-- The all-odd count is at least `(5^m - 15·3^m)/16`. -/
lemma allOdd_ge :
    (5 : ℤ) ^ m - 15 * 3 ^ m ≤ 16 * ((univ : Finset (Fin m → Fin 5)).filter fun f =>
        ∀ s ∈ suppSyms, Odd (suppSize f s)).card := by
  classical
  rw [sixteen_allOdd, ← add_sum_erase _ _ (empty_mem_powerset suppSyms)]
  simp only [card_empty, pow_zero, Nat.cast_zero, mul_zero, sub_zero, one_mul]
  have hterm : ∀ S ∈ suppSyms.powerset.erase ∅,
      -(3 : ℤ) ^ m ≤ (-1 : ℤ) ^ S.card * (5 - 2 * S.card : ℤ) ^ m := by
    intro S hS
    obtain ⟨hne, hS⟩ := mem_erase.mp hS
    have h1 : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    have h4 : S.card ≤ 4 := card_suppSyms ▸ card_le_card (mem_powerset.mp hS)
    have hb : |(-1 : ℤ) ^ S.card * (5 - 2 * S.card : ℤ) ^ m| ≤ 3 ^ m := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [abs_le]; constructor <;> push_cast <;> omega
    linarith [neg_abs_le ((-1 : ℤ) ^ S.card * (5 - 2 * S.card : ℤ) ^ m)]
  have hcard : (suppSyms.powerset.erase ∅).card = 15 := by
    rw [card_erase_of_mem (empty_mem_powerset _), card_powerset, card_suppSyms]; rfl
  have := sum_le_sum hterm
  rw [sum_const, hcard, nsmul_eq_mul] at this
  push_cast at this
  linarith

/-- At most `(m+1) 4^m` assignments use a given symbol at most once. -/
lemma card_small (s : Fin 5) :
    ((univ : Finset (Fin m → Fin 5)).filter fun f => suppSize f s ≤ 1).card ≤ (m + 1) * 4 ^ m := by
  classical
  have hc : Fintype.card {c : Fin 5 // c ≠ s} = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let eqv := Fintype.equivFinOfCardEq hc
  let pos : (Fin m → Fin 5) → Option (Fin m) := fun f =>
    if h : ∃ i, f i = s then some h.choose else none
  let g : (Fin m → Fin 5) → Fin m → Fin 4 := fun f i =>
    if h : f i = s then 0 else eqv ⟨f i, h⟩
  have hsize : ∀ f : Fin m → Fin 5, suppSize f s ≤ 1 → ∀ i j : Fin m, f i = s → f j = s →
      i = j := by
    intro f hf i j hi hj
    by_contra hij
    have : ({i, j} : Finset (Fin m)) ⊆ univ.filter fun k => f k = s := by
      intro k hk; simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [*]
    have := card_le_card this
    rw [card_pair hij] at this
    unfold suppSize at hf; omega
  have hpos : ∀ f, suppSize f s ≤ 1 → ∀ i, (pos f = some i ↔ f i = s) := by
    intro f hf i
    simp only [pos]
    constructor
    · intro h
      split_ifs at h with hex
      · rw [← Option.some_inj.mp h]; exact hex.choose_spec
    · intro hi
      have hex : ∃ i, f i = s := ⟨i, hi⟩
      rw [dif_pos hex, hsize f hf _ _ hex.choose_spec hi]
  calc ((univ : Finset (Fin m → Fin 5)).filter fun f => suppSize f s ≤ 1).card
      ≤ (univ : Finset (Option (Fin m) × (Fin m → Fin 4))).card := by
        apply card_le_card_of_injOn (fun f => (pos f, g f)) (fun _ _ => mem_coe.mpr (mem_univ _))
        intro f hf f' hf' heq
        have hf1 := (mem_filter.mp (mem_coe.mp hf)).2
        have hf1' := (mem_filter.mp (mem_coe.mp hf')).2
        obtain ⟨hp, hg⟩ := Prod.mk.inj heq
        funext i
        by_cases hi : f i = s
        · have : f' i = s := (hpos f' hf1' i).mp (hp ▸ (hpos f hf1 i).mpr hi)
          rw [hi, this]
        · have hi' : f' i ≠ s := fun h => hi ((hpos f hf1 i).mp (hp.symm ▸ (hpos f' hf1' i).mpr h))
          have := congrFun hg i
          simp only [g, hi, hi', dite_false] at this
          exact congrArg Subtype.val (eqv.injective this)
    _ = (m + 1) * 4 ^ m := by simp [Fintype.card_option]

lemma five_pow_ge : ∀ m : ℕ, 128 ≤ m → (128 * m + 158) * 4 ^ m ≤ 5 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4 : 0 < 4 ^ k := pow_pos (by norm_num) k
    calc (128 * (k + 1) + 158) * 4 ^ (k + 1) = (512 * k + 1144) * 4 ^ k := by ring
      _ ≤ 5 * ((128 * k + 158) * 4 ^ k) := by nlinarith
      _ ≤ 5 * 5 ^ k := Nat.mul_le_mul_left 5 ih
      _ = 5 ^ (k + 1) := by ring

/-- **Good supports** (l. 128–134): for `m ≥ 128`, at least `5^m/32`
assignments make all four supports of odd size at least three. -/
theorem good_supports (hm : 128 ≤ m) :
    5 ^ m ≤ 32 * ((univ : Finset (Fin m → Fin 5)).filter fun f =>
        ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s).card := by
  classical
  set AO := (univ : Finset (Fin m → Fin 5)).filter fun f => ∀ s ∈ suppSyms, Odd (suppSize f s)
  set Sm := suppSyms.biUnion fun s =>
    (univ : Finset (Fin m → Fin 5)).filter fun f => suppSize f s ≤ 1
  have hsub : AO \ Sm ⊆ (univ : Finset (Fin m → Fin 5)).filter fun f =>
      ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s := by
    intro f hf
    obtain ⟨hAO, hSm⟩ := mem_sdiff.mp hf
    refine mem_filter.mpr ⟨mem_univ _, fun s hs => ⟨(mem_filter.mp hAO).2 s hs, ?_⟩⟩
    have h1 : ¬ suppSize f s ≤ 1 := fun h =>
      hSm (mem_biUnion.mpr ⟨s, hs, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    obtain ⟨k, hk⟩ := (mem_filter.mp hAO).2 s hs
    omega
  have hSm : Sm.card ≤ 4 * ((m + 1) * 4 ^ m) := by
    refine card_biUnion_le.trans ?_
    calc ∑ s ∈ suppSyms, ((univ : Finset (Fin m → Fin 5)).filter
          fun f => suppSize f s ≤ 1).card ≤ ∑ _s ∈ suppSyms, (m + 1) * 4 ^ m :=
          sum_le_sum fun s _ => card_small s
      _ = 4 * ((m + 1) * 4 ^ m) := by rw [sum_const, card_suppSyms, smul_eq_mul]
  have hAO := allOdd_ge (m := m)
  have hdiff : AO.card ≤ (AO \ Sm).card + Sm.card := by
    have := card_sdiff_add_card_inter AO Sm
    have := card_le_card (inter_subset_right (s₁ := AO) (s₂ := Sm))
    omega
  have h3 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  have h5 := five_pow_ge m hm
  have hfin := card_le_card hsub
  have : (5 : ℤ) ^ m ≤ 32 * ((AO \ Sm).card : ℤ) := by
    have e1 : ((AO \ Sm).card : ℤ) + Sm.card ≥ AO.card := by exact_mod_cast hdiff
    have e2 : (Sm.card : ℤ) ≤ 4 * ((m + 1) * 4 ^ m) := by exact_mod_cast hSm
    have e3 : ((3 : ℕ) : ℤ) ^ m ≤ ((4 : ℕ) : ℤ) ^ m := by exact_mod_cast h3
    have e4 : ((128 * m + 158 : ℕ) : ℤ) * ((4 : ℕ) : ℤ) ^ m ≤ ((5 : ℕ) : ℤ) ^ m := by
      exact_mod_cast h5
    push_cast at e3 e4 ⊢
    nlinarith
  have : (5 : ℤ) ^ m ≤ 32 * ((univ.filter fun f : Fin m → Fin 5 =>
      ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s).card : ℤ) := by
    have : ((AO \ Sm).card : ℤ) ≤ ((univ.filter fun f : Fin m → Fin 5 =>
        ∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s).card : ℤ) := by
      exact_mod_cast hfin
    linarith
  exact_mod_cast this

end X1362
