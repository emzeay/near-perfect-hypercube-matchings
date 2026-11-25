import X1362.ST4

/-!
# The survivor tests for arbitrary transverse weights

`X1362-proof.md` l. 3069–3112. The same concentration as `survivor_tests`,
for any nonnegative weight matrix `G` bounded by `Aw` and supported on
transverse pairs (**`survivor_tests_gen`**). This covers the normalized
weights of the fixed labels of `Z` (l. 3069–3075), whose means the caller
computes from `mexF_close`.
-/

namespace X1362

open Finset Real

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
/-- **The survivor tests for arbitrary transverse weights.** -/
theorem survivor_tests_gen (hI : (rfOf par dep hdep H).Indep) {cmax : ℕ}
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
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p * Dg)) :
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
  obtain ⟨ω, hωp, hω⟩ := F.sampler_tests_two hI hx L Nt at' At hA hA0 tt htt hp0 hp4 hxg hloc hglob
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

end ErasedChart

end X1362
