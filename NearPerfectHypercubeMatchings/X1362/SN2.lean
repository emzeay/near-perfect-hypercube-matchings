import X1362.SurvB2

/-!
# Survivor numerics, II: the product form of the global LLL condition

Variants of `RForest.sampler_tests_two` (`ST1`), `ErasedChart.survivor_tests_gen` (`ST5`) and
`ErasedChart.run_tests` (`SurvB2`) whose global condition is the product form
`pg ≤ xg * (1 - 2 p)^Dg` of the asymmetric local lemma (`X1362-proof.md` l. 2673–2687) instead of
its linearisation `pg ≤ xg * (1 - 2 p Dg)`: the global event's dependency neighbours are local
tests only, each of weight `2p` (**`sampler_tests_two'`**, **`survivor_tests_gen'`**,
**`run_tests'`**). The proofs are copies of the originals with this one change.
-/

namespace X1362

open Finset Real

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

open Classical in
/-- **Local tests and one global test** (asymmetric local lemma),
with the product form `pg ≤ xg (1 - 2p)^Dg` of the global condition. -/
theorem sampler_tests_two' (hI : F.Indep) {x : V → ℝ} {c : ℝ} (hx : F.Params x c) (L : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] (N : Option I → Finset V) (a : Option I → V → ℝ)
    (A : Option I → ℝ) (hA : ∀ k y, |a k y| ≤ A k) (hA0 : ∀ k, 0 < A k)
    (tol : Option I → ℝ) (htol : ∀ k, 0 < tol k) {p pg xg : ℝ} {Dl Dg : ℕ}
    (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hxg : 0 ≤ xg)
    (hloc : ∀ k : I, (N (some k)).Nonempty → 2 * exp (-2 * tol (some k) ^ 2 /
      (A (some k) ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (N (some k))).card)) ≤ p)
    (hglob : (N none).Nonempty →
      2 * exp (-2 * tol none ^ 2 / (A none ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (N none)).card)) ≤ pg)
    (hDl : ∀ k : I, ((depNbr (fun k => F.vbl L (N k)) (some k)).filter fun j => j.isSome).card ≤ Dl)
    (hDg : (depNbr (fun k => F.vbl L (N k)) none).card ≤ Dg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p) ^ Dg) :
    ∃ ω : V → Option V, 0 < pw (F.plaw x) ω ∧
      ∀ k, |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))| ≤ tol k := by
  have hpp0 : ∀ i o, 0 ≤ F.plaw x i o := fun i o => plaw_nonneg hx i o
  have hpp1 : ∀ i, ∑ o, F.plaw x i o = 1 := fun i => plaw_sum i
  set vb : Option I → Finset V := fun k => F.vbl L (N k)
  set E : Option I → (V → Option V) → Prop := fun k ω =>
    tol k < |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))|
  have hdet : ∀ k, DetBy (vb k) (E k) := by
    intro k ω z o hz
    simp only [E, F.test_depOn hI L (N k) (a k) ω z o hz]
  set xw : Option I → ℝ := fun k => match k with | none => xg | some _ => 2 * p
  have hDl0 : (0 : ℝ) ≤ 2 * p * Dl := by positivity
  have hxg2 : xg ≤ 1 / 2 := by linarith
  have hxw : ∀ k, 0 ≤ xw k ∧ xw k ≤ 1 / 2 := by
    intro k; cases k with
    | none => exact ⟨hxg, hxg2⟩
    | some _ => exact ⟨by simp only [xw]; linarith, by simp only [xw]; linarith⟩
  have hxw' : ∀ k, 0 ≤ xw k ∧ xw k ≤ 1 := fun k => ⟨(hxw k).1, by linarith [(hxw k).2]⟩
  -- sums of weights over a set of tests
  have hsum : ∀ S : Finset (Option I), ∑ j ∈ S, xw j ≤
      2 * p * (S.filter fun j => j.isSome).card + (if none ∈ S then xg else 0) := by
    intro S
    rw [← sum_filter_add_sum_filter_not S (fun j => j.isSome)]
    have e1 : ∑ j ∈ S.filter (fun j => j.isSome), xw j = 2 * p * (S.filter fun j => j.isSome).card := by
      rw [sum_congr rfl (g := fun _ => 2 * p), sum_const, nsmul_eq_mul]; · ring
      intro j hj
      obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hj).2
      rfl
    have e2 : ∑ j ∈ S.filter (fun j => ¬ j.isSome), xw j ≤ if none ∈ S then xg else 0 := by
      have hsub : S.filter (fun j => ¬ j.isSome) ⊆ if none ∈ S then {none} else ∅ := by
        intro j hj
        obtain ⟨hjS, hjn⟩ := mem_filter.mp hj
        have : j = none := by simpa using hjn
        subst this; simp [hjS]
      by_cases hn : none ∈ S
      · rw [if_pos hn]; rw [if_pos hn] at hsub
        calc ∑ j ∈ S.filter (fun j => ¬ j.isSome), xw j ≤ ∑ j ∈ ({none} : Finset (Option I)), xw j :=
              sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => (hxw j).1
          _ = xg := by simp [xw]
      · rw [if_neg hn]; rw [if_neg hn] at hsub
        rw [subset_empty.mp hsub, sum_empty]
    rw [e1]; linarith
  have hb : ∀ k, pPr (F.plaw x) (E k) ≤ xw k * ∏ j ∈ depNbr vb k, (1 - xw j) := by
    intro k
    have hW := prod_one_sub_ge (depNbr vb k) xw (fun j _ => (hxw' j).1) (fun j _ => (hxw' j).2)
    have hs := hsum (depNbr vb k)
    cases k with
    | none =>
      have hnn : none ∉ depNbr vb none := by simp [depNbr]
      have hc : (depNbr vb none).card ≤ Dg := hDg
      have hpc : ∀ j ∈ depNbr vb none, 1 - xw j = 1 - 2 * p := by
        intro j hj
        cases j with
        | none => exact absurd hj hnn
        | some _ => rfl
      have hprod : ∏ j ∈ depNbr vb none, (1 - xw j) = (1 - 2 * p) ^ (depNbr vb none).card := by
        rw [prod_congr rfl hpc, prod_const]
      have hprod0 : 0 ≤ ∏ j ∈ depNbr vb none, (1 - xw j) := by
        rw [hprod]; apply pow_nonneg; linarith
      refine F.test_fail_le hI hx L _ _ (hA none) (hA0 none) (htol none) (mul_nonneg hxg hprod0) ?_
      intro hne
      refine (hglob hne).trans (h2.trans (mul_le_mul_of_nonneg_left ?_ hxg))
      rw [hprod]
      exact pow_le_pow_of_le_one (by linarith) (by linarith) hc
    | some k =>
      have hc : ((((depNbr vb (some k)).filter fun j => j.isSome).card : ℕ) : ℝ) ≤ Dl := by
        exact_mod_cast hDl k
      have hg : (if none ∈ depNbr vb (some k) then xg else 0) ≤ xg := by split_ifs <;> linarith
      have : 2 * p * (((depNbr vb (some k)).filter fun j => j.isSome).card : ℝ) ≤ 2 * p * Dl :=
        mul_le_mul_of_nonneg_left hc (by linarith)
      have hhalf : 1 / 2 ≤ ∏ j ∈ depNbr vb (some k), (1 - xw j) := by linarith
      have hx2 : xw (some k) = 2 * p := rfl
      refine F.test_fail_le hI hx L _ _ (hA (some k)) (hA0 (some k)) (htol (some k))
        (mul_nonneg (hxw (some k)).1 (by linarith)) ?_
      intro hne
      refine (hloc k hne).trans ?_
      rw [hx2]; nlinarith
  have hpos : 0 < ∏ k, (1 - xw k) := prod_pos fun k _ => by linarith [(hxw k).2]
  have hll := lll (p := F.plaw x) (E := E) (vbl := vb) hpp0 hpp1 hdet xw hxw' hb
  obtain ⟨ω, hω, hωp⟩ := exists_pw_pos_of_pPr_pos (lt_of_lt_of_le hpos hll)
  exact ⟨ω, hωp, fun k => not_lt.mp (hω k (mem_univ k))⟩

end RForest

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

variable (W : C.PWit β pp) {q : ℕ} (hq : 0 < q) (w' : Lab d → Lab d → ℝ) (hw0 : ∀ a b, 0 ≤ w' a b)
  (par : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (dep : Lab d ⊕ Lab d → ℕ)
  (hdep : ∀ v u, par v = some u → dep u < dep v) (hpp : ∀ v u, par v = some u → 0 < pairW w' v u)
  (hroot : ∀ a b, 0 < w' a b → par (Sum.inl a) = some (Sum.inr b) ∨ par (Sum.inr b) = some (Sum.inl a))
  (H : Finset (Lab d ⊕ Lab d)) {x : Lab d ⊕ Lab d → ℝ} {c : ℝ} (hx : (rfOf par dep hdep H).Params x c) (L : ℕ)
  (hm : ∀ v, ((rfOf par dep hdep H).par v).isSome →
    pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).sel L ω v = true) = X1362.ewt w' par v)
  (hrow : ∀ a, (⌊(q : ℝ) * ∑ b, W.p a b⌋₊ : ℝ) ≤ q * ∑ b, w' a b ∧
      (q : ℝ) * ∑ b, w' a b ≤ ⌈(q : ℝ) * ∑ b, W.p a b⌉₊)
  (hcol : ∀ b, (⌊(q : ℝ) * ∑ a, W.p a b⌋₊ : ℝ) ≤ q * ∑ a, w' a b ∧
      (q : ℝ) * ∑ a, w' a b ≤ ⌈(q : ℝ) * ∑ a, W.p a b⌉₊)

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 400000 in
include hq hw0 hpp hroot hx hm hrow hcol in
/-- **The survivor tests for arbitrary transverse weights**, product-form global condition. -/
theorem survivor_tests_gen' (hI : (rfOf par dep hdep H).Indep) {cmax : ℕ}
    (hch : ∀ u, ((rfOf par dep hdep H).ch u).card ≤ cmax)
    (G : Lab d → Lab d → ℝ) {Aw : ℝ} (hAw0 : 0 < Aw) (hG0 : ∀ x y, 0 ≤ G x y) (hGA : ∀ x y, G x y ≤ Aw)
    (hGs : ∀ x y, G x y ≠ 0 → ∃ i, y = flipL (some i) x)
    {K : Type} [Fintype K] [DecidableEq K] (Nh : K → Finset (Lab d ⊕ Lab d)) {nh τh : ℕ}
    (hnh : ∀ k, (Nh k).card ≤ nh) (hτh : ∀ v, (univ.filter fun k => v ∈ Nh k).card ≤ τh)
    (Ng : Finset (Lab d ⊕ Lab d)) (ag : Lab d ⊕ Lab d → ℝ) {Ag : ℝ} (hAg : ∀ v, |ag v| ≤ Ag)
    (hAg0 : 0 < Ag) {ng : ℕ} (hng : Ng.card ≤ ng)
    {tw th tg : ℝ} (htw : 0 < tw) (hth : 0 < th) (htg : 0 < tg)
    {p pg xg : ℝ} {Dl Dg : ℕ} (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hxg : 0 ≤ xg)
    (hT1 : 2 * exp (-2 * tw ^ 2 / (Aw ^ 2 * (8 * L + 8) ^ 2 * ((d : ℝ) * (4 * L + 4)))) ≤ p)
    (hT2 : 2 * exp (-2 * th ^ 2 / ((8 * L + 8) ^ 2 * ((nh : ℝ) * (4 * L + 4)))) ≤ p)
    (hT3 : 2 * exp (-2 * tg ^ 2 / (Ag ^ 2 * (8 * L + 8) ^ 2 * ((ng : ℝ) * (4 * L + 4)))) ≤ pg)
    (hDl : max d nh * (4 * L + 4) * ((cmax + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dl)
    (hDg : ng * (4 * L + 4) * ((cmax + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p) ^ Dg) :
    ∃ ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d), 0 < pw ((rfOf par dep hdep H).plaw x) ω ∧
      (∀ x0, |∑ y, G x0 y * C.exF (rfOf par dep hdep H) L ω y -
          ∑ y, G x0 y * C.mexF (rfOf par dep hdep H) x L y| ≤ tw) ∧
      (∀ y0, |∑ x', G x' y0 * C.exF (rfOf par dep hdep H) L ω x' -
          ∑ x', G x' y0 * C.mexF (rfOf par dep hdep H) x L x'| ≤ tw) ∧
      (∀ k, |(rfOf par dep hdep H).test L (Nh k) (fun _ => 1) ω -
          ∑ v ∈ Nh k, pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ th) ∧
      |(rfOf par dep hdep H).test L Ng ag ω -
          ∑ v ∈ Ng, ag v * pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ tg := by
  set F := rfOf par dep hdep H with hF
  have hgn0 : ∀ x y, G x y ≠ 0 → G x y ≠ 0 := fun x y h => h
  have hsupp : ∀ x y, G x y ≠ 0 → True ∧ True ∧ ∃ i, y = flipL (some i) x := fun x y h =>
    ⟨trivial, trivial, hGs x y h⟩
  -- the family of tests
  let Nt : Option ((Lab d ⊕ Lab d) ⊕ K) → Finset (Lab d ⊕ Lab d) := fun j => match j with
    | none => Ng
    | some (Sum.inl (Sum.inl x0)) => C.wN (G x0)
    | some (Sum.inl (Sum.inr y0)) => C.wN (fun x' => G x' y0)
    | some (Sum.inr k) => Nh k
  let at' : Option ((Lab d ⊕ Lab d) ⊕ K) → Lab d ⊕ Lab d → ℝ := fun j => match j with
    | none => ag
    | some (Sum.inl (Sum.inl x0)) => wA (G x0)
    | some (Sum.inl (Sum.inr y0)) => wA (fun x' => G x' y0)
    | some (Sum.inr _) => fun _ => 1
  let At : Option ((Lab d ⊕ Lab d) ⊕ K) → ℝ := fun j => match j with
    | none => Ag
    | some (Sum.inl _) => Aw
    | some (Sum.inr _) => 1
  let tt : Option ((Lab d ⊕ Lab d) ⊕ K) → ℝ := fun j => match j with
    | none => tg
    | some (Sum.inl _) => tw
    | some (Sum.inr _) => th
  have hgnA : ∀ x y, |G x y| ≤ Aw := fun x y => by
    rw [abs_of_nonneg (hG0 x y)]; exact hGA x y
  have hA : ∀ j v, |at' j v| ≤ At j := by
    intro j v
    rcases j with _ | (( x0 | y0) | k)
    · exact hAg v
    · exact hgnA _ _
    · exact hgnA _ _
    · simp [at', At]
  have hA0 : ∀ j, 0 < At j := by
    intro j; rcases j with _ | ((_ | _) | _)
    · exact hAg0
    · exact hAw0
    · exact hAw0
    · show (0 : ℝ) < 1; norm_num
  have htt : ∀ j, 0 < tt j := by
    intro j; rcases j with _ | ((_ | _) | _)
    · exact htg
    · exact htw
    · exact htw
    · exact hth
  -- sizes of the tests
  have hcardOut : ∀ x0, (C.wN (G x0)).card ≤ d := fun x0 =>
    card_wN_le _ x0 fun y hy => by
      obtain ⟨-, -, i, hi⟩ := hsupp x0 y (hgn0 _ _ hy)
      exact mem_nbr' hi
  have hcardIn : ∀ y0, (C.wN (fun x' => G x' y0)).card ≤ d := fun y0 =>
    card_wN_le _ y0 fun x' hx' => by
      obtain ⟨-, -, i, hi⟩ := hsupp x' y0 (hgn0 _ _ hx')
      exact mem_nbr hi
  have hcardLoc : ∀ k : (Lab d ⊕ Lab d) ⊕ K, (Nt (some k)).card ≤ max d nh := by
    intro k; rcases k with (x0 | y0) | k
    · exact (hcardOut x0).trans (le_max_left _ _)
    · exact (hcardIn y0).trans (le_max_left _ _)
    · exact (hnh k).trans (le_max_right _ _)
  -- every vertex lies in few tests
  have hτ : ∀ v, (univ.filter fun j => v ∈ Nt j).card ≤ 2 * d + τh + 1 := by
    intro v
    set nb := (univ : Finset (Fin d)).image fun i => flipL (some i) (labOf v)
    have hsub : (univ.filter fun j => v ∈ Nt j) ⊆ insert none
        ((nb.image fun x0 => (some (Sum.inl (Sum.inl x0)) : Option ((Lab d ⊕ Lab d) ⊕ K))) ∪
          (nb.image fun y0 => (some (Sum.inl (Sum.inr y0)) : Option ((Lab d ⊕ Lab d) ⊕ K))) ∪
          ((univ.filter fun k => v ∈ Nh k).image fun k => (some (Sum.inr k) : Option ((Lab d ⊕ Lab d) ⊕ K)))) := by
      intro j hj
      have hv := (mem_filter.mp hj).2
      rcases j with _ | ((x0 | y0) | k)
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨x0, ?_, rfl⟩)))
        have := hgn0 _ _ (mem_wN hv)
        obtain ⟨-, -, i, hi⟩ := hsupp _ _ this
        exact mem_nbr hi
      · refine mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨y0, ?_, rfl⟩)))
        have := hgn0 _ _ (mem_wN (b := fun x' => G x' y0) hv)
        obtain ⟨-, -, i, hi⟩ := hsupp _ _ this
        exact mem_nbr' hi
      · exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, by exact hv⟩, rfl⟩))
    refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
    have e1 := (card_image_le (s := nb) (f := fun x0 => (some (Sum.inl (Sum.inl x0)) : Option ((Lab d ⊕ Lab d) ⊕ K)))).trans
      (card_nbr_le (labOf v))
    have e2 := (card_image_le (s := nb) (f := fun y0 => (some (Sum.inl (Sum.inr y0)) : Option ((Lab d ⊕ Lab d) ⊕ K)))).trans
      (card_nbr_le (labOf v))
    have e3 := (card_image_le (s := univ.filter fun k => v ∈ Nh k)
      (f := fun k => (some (Sum.inr k) : Option ((Lab d ⊕ Lab d) ⊕ K)))).trans (hτh v)
    have := card_union_le ((nb.image fun x0 => (some (Sum.inl (Sum.inl x0)) : Option ((Lab d ⊕ Lab d) ⊕ K))) ∪
          (nb.image fun y0 => (some (Sum.inl (Sum.inr y0)) : Option ((Lab d ⊕ Lab d) ⊕ K))))
        ((univ.filter fun k => v ∈ Nh k).image fun k => (some (Sum.inr k) : Option ((Lab d ⊕ Lab d) ⊕ K)))
    have := card_union_le (nb.image fun x0 => (some (Sum.inl (Sum.inl x0)) : Option ((Lab d ⊕ Lab d) ⊕ K)))
          (nb.image fun y0 => (some (Sum.inl (Sum.inr y0)) : Option ((Lab d ⊕ Lab d) ⊕ K)))
    omega
  have hdepb := fun j => F.card_depNbr_le (L := L) hch Nt hτ j
  have hDl' : ∀ k : (Lab d ⊕ Lab d) ⊕ K, ((depNbr (fun k => F.vbl L (Nt k)) (some k)).filter fun j => j.isSome).card ≤ Dl := by
    intro k
    refine (card_le_card (filter_subset _ _)).trans ((hdepb (some k)).trans (le_trans ?_ hDl))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hcardLoc k))
  have hDg' : (depNbr (fun k => F.vbl L (Nt k)) none).card ≤ Dg := by
    refine (hdepb none).trans (le_trans ?_ hDg)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hng)
  have hloc : ∀ k : (Lab d ⊕ Lab d) ⊕ K, (Nt (some k)).Nonempty → 2 * exp (-2 * tt (some k) ^ 2 /
      (At (some k) ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (Nt (some k))).card)) ≤ p := by
    intro k hne
    rcases k with (x0 | y0) | k
    · exact (tail_of_card F L _ hne (hcardOut x0) hAw0).trans hT1
    · exact (tail_of_card F L _ hne (hcardIn y0) hAw0).trans hT1
    · refine (tail_of_card F L _ hne (hnh k) (show (0 : ℝ) < 1 by norm_num)).trans ?_
      simpa [At, tt] using hT2
  have hglob : (Nt none).Nonempty → 2 * exp (-2 * tt none ^ 2 /
      (At none ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (Nt none)).card)) ≤ pg := fun hne =>
    (tail_of_card F L _ hne hng hAg0).trans hT3
  obtain ⟨ω, hωp, hω⟩ := F.sampler_tests_two' hI hx L Nt at' At hA hA0 tt htt hp0 hp4 hxg hloc hglob
    hDl' hDg' h1 h2
  have hout : ∀ x0, |∑ y, G x0 y * C.exF F L ω y - ∑ y, G x0 y * C.mexF F x L y| ≤ tw := by
    intro x0
    rw [wtest_eq F x L ω (G x0)]
    exact hω (some (Sum.inl (Sum.inl x0)))
  have hin : ∀ y0, |∑ x', G x' y0 * C.exF F L ω x' - ∑ x', G x' y0 * C.mexF F x L x'| ≤ tw := by
    intro y0
    rw [wtest_eq F x L ω (fun x' => G x' y0)]
    exact hω (some (Sum.inl (Sum.inr y0)))
  refine ⟨ω, hωp, hout, hin, fun k => ?_, ?_⟩
  · have := hω (some (Sum.inr k))
    rw [F.pE_test] at this
    simpa [Nt, at', tt] using this
  · have := hω none
    rw [F.pE_test] at this
    exact this

set_option maxHeartbeats 2000000 in
open Classical in
include hq hw0 hpp hroot hx hm hrow hcol in
/-- **Running the tests**, product-form global condition. -/
theorem run_tests' (hd : 0 < d) (hI : (rfOf par dep hdep H).Indep) {cmax : ℕ}
    (hch : ∀ u, ((rfOf par dep hdep H).ch u).card ≤ cmax)
    {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) (hgm : ∀ x y, g x y ≤ 8 / d)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) {Z : Finset (Lab d)}
    (hgs : ∀ x y, g x y ≠ 0 → x ∈ Z.filter C.Act ∧ C.Act y ∧ ∃ i, y = flipL (some i) x)
    {e : ℝ} (hrs : ∀ x ∈ Z.filter C.Act, ∑ y, g x y = (1 + 16 * e) * W.nomb x)
    (hcs : ∀ y, ∑ x, g x y ≤ (1 - 16 * e) * W.nomb y)
    {cf : ℝ} (hcf : 0 ≤ cf) {Nmin : ℝ} (hN0 : 0 < Nmin)
    (hN : ∀ x ∈ Z, ¬ C.Act x → (C.actN x).Nonempty → Nmin ≤ (C.actN x).card)
    {K : Type} [Fintype K] [DecidableEq K] (Nh : K → Finset (Lab d ⊕ Lab d)) {nh τh : ℕ}
    (hnh : ∀ k, (Nh k).card ≤ nh) (hτh : ∀ v, (univ.filter fun k => v ∈ Nh k).card ≤ τh)
    (Ng : Finset (Lab d ⊕ Lab d)) (ag : Lab d ⊕ Lab d → ℝ) {Ag : ℝ} (hAg : ∀ v, |ag v| ≤ Ag)
    (hAg0 : 0 < Ag) {ng : ℕ} (hng : Ng.card ≤ ng)
    {tw th tg : ℝ} (htw : 0 < tw) (hth : 0 < th) (htg : 0 < tg)
    {p pg xg : ℝ} {Dl Dg : ℕ} (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hxg : 0 ≤ xg)
    (hT1 : 2 * exp (-2 * tw ^ 2 / ((max (8 / d / β ^ 2) (cf / (Nmin * β))) ^ 2 * (8 * L + 8) ^ 2 *
      ((d : ℝ) * (4 * L + 4)))) ≤ p)
    (hT2 : 2 * exp (-2 * th ^ 2 / ((8 * L + 8) ^ 2 * ((nh : ℝ) * (4 * L + 4)))) ≤ p)
    (hT3 : 2 * exp (-2 * tg ^ 2 / (Ag ^ 2 * (8 * L + 8) ^ 2 * ((ng : ℝ) * (4 * L + 4)))) ≤ pg)
    (hDl : max d nh * (4 * L + 4) * ((cmax + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dl)
    (hDg : ng * (4 * L + 4) * ((cmax + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p) ^ Dg) :
    ∃ ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d), 0 < pw ((rfOf par dep hdep H).plaw x) ω ∧
      (∀ x0 ∈ Z, C.Act x0 → 1 + 16 * e - tw - 1 / q * ∑ y, W.gn g x0 y ≤
        ∑ y, C.Gt W g Z cf x0 y * C.exF (rfOf par dep hdep H) L ω y) ∧
      (∀ x0 ∈ Z, ¬ C.Act x0 → (C.actN x0).Nonempty → cf * (1 - 1 / (q * β)) - tw ≤
        ∑ y, C.Gt W g Z cf x0 y * C.exF (rfOf par dep hdep H) L ω y) ∧
      (∀ y0, C.Act y0 → ∑ x', C.Gt W g Z cf x' y0 * C.exF (rfOf par dep hdep H) L ω x' ≤
        1 - 16 * e + tw + 1 / q * ∑ x', W.gn g x' y0 +
          ∑ x' ∈ Z.filter (fun x => ¬ C.Act x), fixedRow (C.actN x') W.nomb cf y0) ∧
      (∀ k, |(rfOf par dep hdep H).test L (Nh k) (fun _ => 1) ω -
          ∑ v ∈ Nh k, pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ th) ∧
      |(rfOf par dep hdep H).test L Ng ag ω -
          ∑ v ∈ Ng, ag v * pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ tg := by
  have hsA : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y := fun x y h =>
    ⟨(Finset.mem_filter.mp (hgs x y h).1).2, (hgs x y h).2.1⟩
  have hAw0 : 0 < max (8 / d / β ^ 2) (cf / (Nmin * β)) := lt_max_of_lt_left (by positivity)
  obtain ⟨ω, hωp, hout, hin, hcnt, hglob⟩ := survivor_tests_gen' W hq w' hw0 par dep hdep hpp hroot H hx L hm
    hrow hcol hI hch (C.Gt W g Z cf) hAw0 (Gt_nonneg W hg0 hβ0 hβ1 hsA hcf)
    (Gt_le W hg0 hgm hβ0 hβ1 hsA hcf hN0 hN) (Gt_supp W (fun x y h => (hgs x y h).2.2))
    Nh hnh hτh Ng ag hAg hAg0 hng htw hth htg hp0 hp4 hxg hT1 hT2 hT3 hDl hDg h1 h2
  refine ⟨ω, hωp, fun x0 hx0 ha => ?_, fun x0 hx0 ha hne => ?_, fun y0 hy0 => ?_, hcnt, hglob⟩
  · exact test_out_act W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hg0 hβ0 hβ1
      (fun x y h => ⟨(hgs x y h).1, (hgs x y h).2.1⟩) hrs ω hout hx0 ha
  · exact test_out_fix W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hβ0 hβ1 hcf ω hout hx0 ha hne
  · exact test_in W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hg0 hβ0 hβ1 hcf hsA hcs ω hin hy0

end ErasedChart

end X1362
