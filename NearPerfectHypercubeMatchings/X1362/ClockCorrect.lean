import X1362.ClockBox3

/-!
# Exact correction of the inner phases

`clock-opening.md` l. 152–186. After the opening, the interior is balanced in
parity and in the axes of `J`. For every other inner axis `i` the moment
`M_i = Σ (-1)^{|v| + v_i}` over the interior is even. Suppressing a rung
`{(x,w), (x, flip i w)}` in a fresh row changes `M_i` by `±2` and no other
moment. Rungs of the needed sign exist in rows with no earlier change, as
long as enough rows have such a rung outside the original pairing.
-/

namespace X1362

open Finset SimpleGraph

variable {d m : ℕ}

lemma moment_cases (x : Cube d) (w : Cube m) (k : Option (Fin m)) :
    moment x w k = 1 ∨ moment x w k = -1 := by
  rcases psgn_cases x with h1 | h1 <;> rcases psgn_cases w with h2 | h2 <;>
    rcases k with _ | i <;> simp only [moment, h1, h2, zsgn] <;> (try split_ifs) <;> norm_num

lemma even_sum_pm {α : Type*} (Z : Finset α) (f : α → ℤ) (hf : ∀ q, f q = 1 ∨ f q = -1) :
    Even (∑ q ∈ Z, f q) ↔ Even Z.card := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a Z haZ ih =>
    rw [sum_insert haZ, card_insert_of_notMem haZ, Int.even_add, ih, Nat.even_add_one]
    rcases hf a with h | h <;> rw [h] <;> simp

/-- Rows with a rung of axis `i` and sign `s` outside the pairing `P0`. -/
noncomputable def rowsAvail (P0 : SimpleGraph (Cube d × Cube m)) (U : Finset (Cube d)) (i : Fin m)
    (s : ℤ) : Finset (Cube d) := by
  classical exact univ.filter fun x => x ∉ U ∧ ∃ w : Cube m, moment x w (some i) = s ∧
    ¬ P0.Adj (x, w) (x, flip i w)

/-- The moment defect of the interior. -/
noncomputable def mDef (U : Finset (Cube d)) (A : Cube d → Finset (Cube m)) (i : Fin m) : ℤ :=
  ∑ q ∈ (liveU U A)ᶜ, moment q.1 q.2 (some i)

lemma flip_ne {n : ℕ} (i : Fin n) (w : Cube n) : flip i w ≠ w := by
  intro h; have := congrFun h i; simp [flip] at this

lemma moment_flip_same (x : Cube d) (w : Cube m) (i : Fin m) :
    moment x (flip i w) (some i) = moment x w (some i) := by
  simp only [moment, psgn_flip, flip_apply_self]
  cases w i <;> simp [zsgn]

open Classical in
/-- **Exact phase correction.** -/
theorem clock_correct (hm : 2 ≤ m) {U : Finset (Cube d)} {J : Finset (Fin m)}
    (P0 : SimpleGraph (Cube d × Cube m)) (K : ℕ)
    (havail : ∀ i, i ∉ J → ∀ s : ℤ, (s = 1 ∨ s = -1) → K < (rowsAvail P0 U i s).card) :
    ∀ μ : ℕ, ∀ (Fp1 P1 : SimpleGraph (Cube d × Cube m)) (A1 : Cube d → Finset (Cube m))
      (Bad : Finset (Cube d × Cube m)),
      PathData Fp1 P1 (liveU U A1) → Fp1 ≤ boxHost d m → (∀ x, x ∉ U → (A1 x).card ≤ 2) →
      (∀ x, x ∉ U → ∀ w ∈ A1 x, (x, w) ∈ Bad) → (∀ p q, P1.Adj p q → P0.Adj p q ∨ p ∈ Bad) →
      (∀ k, KeptMom J k → ∑ q ∈ (liveU U A1)ᶜ, moment q.1 q.2 k = 0) →
      ∑ i, (mDef U A1 i).natAbs = μ → Bad.card + 2 * μ ≤ K →
      ∃ (Fp2 P2 : SimpleGraph (Cube d × Cube m)) (A2 : Cube d → Finset (Cube m))
        (Bad2 : Finset (Cube d × Cube m)),
        PathData Fp2 P2 (liveU U A2) ∧ Fp1 ≤ Fp2 ∧ Fp2 ≤ boxHost d m ∧
        (∀ x, x ∉ U → (A2 x).card ≤ 2) ∧
        (∀ k, ∑ q ∈ (liveU U A2)ᶜ, moment q.1 q.2 k = 0) ∧
        (∀ p q, P2.Adj p q → P0.Adj p q ∨ p ∈ Bad2) ∧ Bad2.card ≤ K ∧
        ∑ x, (A2 x).card ≤ ∑ x, (A1 x).card + μ := by
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
  intro Fp1 P1 A1 Bad hPD hle hA hint hpairs hbal hμ hK
  by_cases hμ0 : μ = 0
  · refine ⟨Fp1, P1, A1, Bad, hPD, le_rfl, hle, hA, ?_, hpairs, by omega, by omega⟩
    intro k
    rcases k with _ | i
    · exact hbal none (Or.inl rfl)
    · have h1 := single_le_sum (f := fun i => (mDef U A1 i).natAbs) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
      have : (mDef U A1 i).natAbs = 0 := by omega
      exact Int.natAbs_eq_zero.mp this
  -- an axis with nonzero defect
  obtain ⟨i, hi⟩ : ∃ i, mDef U A1 i ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hμ0; rw [← hμ]; simp [hc]
  have hiJ : i ∉ J := fun hj => hi (hbal (some i) (Or.inr ⟨i, hj, rfl⟩))
  have hev : Even (mDef U A1 i) := by
    have h0 := hbal none (Or.inl rfl)
    have e1 := (even_sum_pm ((liveU U A1)ᶜ) (fun q : Cube d × Cube m => moment q.1 q.2 none)
      (fun q => moment_cases _ _ _)).mp (by rw [h0]; exact ⟨0, by ring⟩)
    exact (even_sum_pm _ (fun q : Cube d × Cube m => moment q.1 q.2 (some i))
      (fun q => moment_cases _ _ _)).mpr e1
  set M := mDef U A1 i
  set s : ℤ := if 0 < M then -1 else 1 with hsdef
  have hs : s = 1 ∨ s = -1 := by simp only [s]; split_ifs <;> simp
  have hnew : (M + 2 * s).natAbs + 2 = M.natAbs := by
    obtain ⟨r, hr⟩ := hev
    simp only [s]
    split_ifs with hpos <;> omega
  have hμ2 : 2 ≤ μ := by
    have := single_le_sum (f := fun i => (mDef U A1 i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have hM2 : 2 ≤ M.natAbs := by omega
    have e : (fun i => (mDef U A1 i).natAbs) i = M.natAbs := rfl
    omega
  -- a fresh row
  have hav := havail i hiJ s hs
  have hlt : (Bad.image Prod.fst).card < (rowsAvail P0 U i s).card := by
    have := card_image_le (s := Bad) (f := Prod.fst); omega
  obtain ⟨x, hxA, hxB⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hxA' := hxA
  simp only [rowsAvail, mem_filter, mem_univ, true_and] at hxA'
  obtain ⟨hxU, w, hws, hwP⟩ := hxA'
  set u : Cube d × Cube m := (x, w)
  set v : Cube d × Cube m := (x, flip i w)
  have hAx : A1 x = ∅ := eq_empty_of_forall_notMem fun w' hw' =>
    hxB (mem_image.mpr ⟨_, hint x hxU w' hw', rfl⟩)
  have huL : u ∈ liveU U A1 := mem_liveU.mpr ⟨hxU, by simp [u, hAx]⟩
  have hvL : v ∈ liveU U A1 := mem_liveU.mpr ⟨hxU, by simp [v, hAx]⟩
  have huB : u ∉ Bad := fun h => hxB (mem_image.mpr ⟨u, h, rfl⟩)
  have hvB : v ∉ Bad := fun h => hxB (mem_image.mpr ⟨v, h, rfl⟩)
  have huv : u ≠ v := fun h => flip_ne i w (Prod.ext_iff.mp h).2.symm
  have hnP1 : ¬ P1.Adj u v := fun h => (hpairs u v h).elim hwP (fun h' => huB h')
  have huvH : (boxHost d m).Adj u v :=
    boxProd_adj.mpr (Or.inr ⟨cubeGraph_adj_iff_flip.mpr ⟨i, rfl⟩, rfl⟩)
  let J2 : SimpleGraph (Cube d × Cube m) := fromEdgeSet {s(u, v)}
  have hJ2 : ∀ a b, J2.Adj a b ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b
    simp only [J2, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
    constructor
    · exact fun h => h.1
    · intro h; refine ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
  have hSupp : SuppData (boxHost d m) (liveU U A1) P1 J2 := by
    refine ⟨hPD.pairing, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      rcases (hJ2 a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huvH
      · exact huvH.symm
    · intro a b c hb hc
      rcases (hJ2 a b).mp hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases (hJ2 _ c).mp hc with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
      · rfl
      · exact absurd h1 huv
      · exact absurd h1 huv.symm
      · rfl
    · intro a b hab
      rcases (hJ2 a b).mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huL
      · exact hvL
    · rw [disjoint_iff_inf_le]
      rintro a b ⟨h1, h2⟩
      rcases (hJ2 a b).mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnP1 h1
      · exact hnP1 h1.symm
    · apply ends_of_no_pair hPD.pairing
      rintro a b hab ⟨a', ha'⟩ ⟨b', hb'⟩
      have hau : a = u ∨ a = v := by
        rcases (hJ2 a a').mp ha' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      have hbu : b = u ∨ b = v := by
        rcases (hJ2 b b').mp hb' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
      rcases hau with rfl | rfl <;> rcases hbu with rfl | rfl
      · exact hab.ne rfl
      · exact hnP1 hab
      · exact hnP1 hab.symm
      · exact hab.ne rfl
  have hPD2 := hPD.suppress hSupp
  set A' := Function.update A1 x {w, flip i w}
  have hlive : unmatchedBy J2 (liveU U A1) = liveU U A' := by
    ext q
    rw [mem_unmatchedBy, mem_liveU, mem_liveU]
    by_cases hqx : q.1 = x
    · have hq : q = (x, q.2) := Prod.ext hqx rfl
      simp only [A', hqx, Function.update_self, mem_insert, mem_singleton, hAx, notMem_empty,
        not_false_eq_true, and_true]
      constructor
      · rintro ⟨hxU', hnJ⟩
        refine ⟨hxU', fun h => hnJ ?_⟩
        rcases h with h | h
        · exact ⟨v, (hJ2 _ _).mpr (Or.inl ⟨by rw [hq, h], rfl⟩)⟩
        · exact ⟨u, (hJ2 _ _).mpr (Or.inr ⟨by rw [hq, h], rfl⟩)⟩
      · rintro ⟨hxU', hq2⟩
        refine ⟨hxU', ?_⟩
        rintro ⟨b, hb⟩
        rcases (hJ2 _ _).mp hb with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hq2 (Or.inl (by rw [h1]))
        · exact hq2 (Or.inr (by rw [h1]))
    · simp only [A', Function.update_of_ne hqx]
      constructor
      · rintro ⟨h1, -⟩; exact h1
      · intro h1
        refine ⟨h1, ?_⟩
        rintro ⟨b, hb⟩
        rcases (hJ2 _ _).mp hb with ⟨h2, -⟩ | ⟨h2, -⟩
        · exact hqx (by rw [h2])
        · exact hqx (by rw [h2])
  rw [hlive] at hPD2
  obtain ⟨mu, hmu⟩ := hPD.pairing.exists huL
  obtain ⟨mv, hmv⟩ := hPD.pairing.exists hvL
  set Bad' := Bad ∪ {u, v, mu, mv}
  -- the complement grows by the rung
  have hcomp : (liveU U A')ᶜ = (liveU U A1)ᶜ ∪ {u, v} := by
    rw [← hlive]
    ext q
    simp only [mem_compl, mem_unmatchedBy, mem_union, mem_insert, mem_singleton, not_and, not_not]
    constructor
    · intro h
      by_cases hq : q ∈ liveU U A1
      · obtain ⟨b, hb⟩ := h hq
        rcases (hJ2 _ _).mp hb with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · exact Or.inl hq
    · rintro (h | rfl | rfl) hq
      · exact absurd hq h
      · exact ⟨v, (hJ2 _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨u, (hJ2 _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have hdisj : Disjoint (liveU U A1)ᶜ {u, v} := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [mem_insert, mem_singleton] at hq'
    rcases hq' with rfl | rfl
    · exact mem_compl.mp hq huL
    · exact mem_compl.mp hq hvL
  have hsum : ∀ k, ∑ q ∈ (liveU U A')ᶜ, moment q.1 q.2 k =
      ∑ q ∈ (liveU U A1)ᶜ, moment q.1 q.2 k + (moment x w k + moment x (flip i w) k) := by
    intro k
    rw [hcomp, sum_union hdisj, sum_pair huv]
  have hkeep : ∀ k, k ≠ some i → moment x w k + moment x (flip i w) k = 0 := by
    intro k hk; rw [moment_flip_inner x w hk]; ring
  have hA'' : (∀ x', x' ∉ U → (A' x').card ≤ 2) := by
    intro x' hx'
    by_cases h : x' = x
    · subst h; simp only [A', Function.update_self]; exact card_le_two
    · simp only [A', Function.update_of_ne h]; exact hA x' hx'
  have hint'' : (∀ x', x' ∉ U → ∀ w' ∈ A' x', (x', w') ∈ Bad') := by
    intro x' hx' w' hw'
    by_cases h : x' = x
    · subst h
      simp only [A', Function.update_self, mem_insert, mem_singleton] at hw'
      rcases hw' with rfl | rfl
      · exact mem_union_right _ (by simp [u])
      · exact mem_union_right _ (by simp [v])
    · simp only [A', Function.update_of_ne h] at hw'
      exact mem_union_left _ (hint x' hx' w' hw')
  have hpairs'' : (∀ p q, (suppressed (liveU U A1) P1 J2).Adj p q → P0.Adj p q ∨ p ∈ Bad') := by
    intro p q hpq
    by_cases h1 : P1.Adj p q
    · exact (hpairs p q h1).imp id (fun h => mem_union_left _ h)
    · obtain ⟨a, b, hab, hpa, -⟩ := new_pair_of_no_pair hPD.pairing hSupp.jmatch hSupp.jW
        (fun a b hab ha hb => by
          have hau : a = u ∨ a = v := by
            obtain ⟨a', ha'⟩ := ha
            rcases (hJ2 a a').mp ha' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
          have hbu : b = u ∨ b = v := by
            obtain ⟨b', hb'⟩ := hb
            rcases (hJ2 b b').mp hb' with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp
          rcases hau with rfl | rfl <;> rcases hbu with rfl | rfl
          · exact hab.ne rfl
          · exact hnP1 hab
          · exact hnP1 hab.symm
          · exact hab.ne rfl) hpq h1
      right
      rcases (hJ2 a b).mp hab with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have : p = mu := hPD.pairing.eq hpa.symm hmu
        rw [this]; simp [Bad']
      · have : p = mv := hPD.pairing.eq hpa.symm hmv
        rw [this]; simp [Bad']
  have hbal'' : (∀ k, KeptMom J k → ∑ q ∈ (liveU U A')ᶜ, moment q.1 q.2 k = 0) := by
    intro k hk
    have hk' : k ≠ some i := by
      rintro rfl
      rcases hk with h | ⟨j, hj, h⟩
      · exact absurd h (by simp)
      · cases h; exact hiJ hj
    rw [hsum, hbal k hk, hkeep k hk']; ring
  have hμ'' : (∑ i', (mDef U A' i').natAbs = μ - 2) := by
    -- the defect drops by two
    have hM' : ∀ i', mDef U A' i' = mDef U A1 i' + if i' = i then 2 * s else 0 := by
      intro i'
      unfold mDef
      rw [hsum]
      split_ifs with h
      · subst h; rw [moment_flip_same]
        have : moment x w (some i') = s := hws
        linear_combination 2 * this
      · rw [hkeep _ (by simp [h])]
    rw [← add_sum_erase _ _ (mem_univ i)] at hμ ⊢
    have : ∑ i' ∈ univ.erase i, (mDef U A' i').natAbs = ∑ i' ∈ univ.erase i, (mDef U A1 i').natAbs :=
      sum_congr rfl fun i' hi' => by rw [hM' i', if_neg (ne_of_mem_erase hi'), add_zero]
    rw [this, hM' i, if_pos rfl]
    omega
  have hK'' : (Bad'.card + 2 * (μ - 2) ≤ K) := by
    have : Bad'.card ≤ Bad.card + 4 := by
      refine (card_union_le _ _).trans ?_
      have : ({u, v, mu, mv} : Finset (Cube d × Cube m)).card ≤ 4 := by
        refine (card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((card_insert_le _ _).trans ?_)
        simp
      omega
    omega

  obtain ⟨Fp2, P2, A2, Bad2, h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (μ - 2) (by omega) (Fp1 ⊔ J2)
    (suppressed (liveU U A1) P1 J2) A' Bad' hPD2 (sup_le hle hSupp.jle) hA'' hint'' hpairs'' hbal'' hμ'' hK''
  refine ⟨Fp2, P2, A2, Bad2, h1, le_sup_left.trans h2, h3, h4, h5, h6, h7, ?_⟩
  have hAxc : (A' x).card = 2 := by
    simp only [A', Function.update_self]; exact card_pair (flip_ne i w).symm
  have hrest : ∀ x' ∈ univ.erase x, (A' x').card = (A1 x').card := by
    intro x' hx'; simp only [A', Function.update_of_ne (ne_of_mem_erase hx')]
  have hA' : ∑ x', (A' x').card = ∑ x', (A1 x').card + 2 := by
    rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase _ (fun x' => (A1 x').card) (mem_univ x),
      sum_congr rfl hrest, hAxc, hAx, card_empty]
    ring
  omega

end X1362
