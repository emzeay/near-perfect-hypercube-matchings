import X1362.ST2

/-!
# Sampler tests, III: the survivor tests

`X1362-proof.md` l. 3066–3112 ("Sampling and transfer", up to "The
concentration and local-lemma calculation of the sampler gives all these
tests together"). On the sampler forest of a rounded witness with exact
marginals, and for an assignment `g` on a source set `Z` with the row and
column sums of `nominal_assign`, one outcome passes simultaneously

* the **outbound** tests: for every source `x ∈ Z`, the normalized outgoing
  weight `Σ_y gn x y · exF y` into exposed targets is within
  `tw + (1/q) Σ_y gn x y` of `1 + 16e`;
* the **inbound** tests: for every active target `y`, the normalized
  incoming weight `Σ_x gn x y · exF x` from exposed sources is at most
  `1 - 16e + tw + (1/q) Σ_x gn x y`;
* the **count** tests (the hole tests of l. 3097–3103, with the sets passed
  as a parameter family `Nh`): the number of exposed vertices of `Nh k` is
  within `th` of its mean;
* one **global** signed test `Σ_{v ∈ Ng} ag v [v exposed]`, within `tg` of
  its mean (**`survivor_tests`**).

The weight tests have at most `d` terms (transverse neighbours) and weights
at most `gmax/β²` (`gn_le`); every forest vertex lies in at most
`2d + τh + 1` tests, so `card_depNbr_le` bounds the dependency counts. All
remaining conditions are the explicit inequalities `hT1`–`hT3`, `hDl`,
`hDg`, `h1`, `h2` (asymmetric local lemma, `sampler_tests_two`).
`survivor_tests_nominal` obtains `g` from `nominal_assign`.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {β : ℝ} {pp : Lab d → ℝ}

open Classical in
/-- The vertices read by a weight test with coefficients `b`. -/
noncomputable def wN (C : ErasedChart d) (b : Lab d → ℝ) : Finset (Lab d ⊕ Lab d) :=
  (univ.filter fun y => b y ≠ 0 ∧ ¬ C.Hole y).map cpE

/-- The coefficients of a weight test. -/
def wA (b : Lab d → ℝ) : Lab d ⊕ Lab d → ℝ := fun v => b (labOf v)

open Classical in
/-- **A weight test as a sampler test.** -/
lemma wtest_eq (F : RForest (Lab d ⊕ Lab d)) (x : Lab d ⊕ Lab d → ℝ) (L : ℕ)
    (ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d)) (b : Lab d → ℝ) :
    ∑ y, b y * C.exF F L ω y - ∑ y, b y * C.mexF F x L y =
      F.test L (C.wN b) (wA b) ω - pE (F.plaw x) (F.test L (C.wN b) (wA b)) := by
  rw [F.pE_test]
  unfold RForest.test wN
  rw [sum_map, sum_map, ← sum_sub_distrib, ← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  simp only [cpE, Function.Embedding.coeFn_mk, wA, labOf_cp]
  unfold exF mexF
  by_cases hb : b y = 0
  · simp [hb]
  by_cases hh : C.Hole y
  · simp [hh]
  · simp only [hh, if_false, ne_eq, hb, not_false_eq_true, and_self, if_true]
    by_cases h : F.expo L ω (cp y)
    · simp only [h, if_true]
    · simp only [h, if_false]

lemma card_nbr_le (u : Lab d) : ((univ : Finset (Fin d)).image fun i => flipL (some i) u).card ≤ d :=
  card_image_le.trans (by simp)

lemma mem_nbr {u v : Lab d} {i : Fin d} (h : v = flipL (some i) u) :
    u ∈ (univ : Finset (Fin d)).image fun i => flipL (some i) v :=
  mem_image.mpr ⟨i, mem_univ _, by rw [h, flipL_flipL]⟩

lemma mem_nbr' {u v : Lab d} {i : Fin d} (h : v = flipL (some i) u) :
    v ∈ (univ : Finset (Fin d)).image fun i => flipL (some i) u :=
  mem_image.mpr ⟨i, mem_univ _, h.symm⟩

open Classical in
lemma card_wN_le (b : Lab d → ℝ) (u : Lab d)
    (hb : ∀ y, b y ≠ 0 → y ∈ (univ : Finset (Fin d)).image fun i => flipL (some i) u) :
    (C.wN b).card ≤ d := by
  unfold wN
  rw [card_map]
  refine (card_le_card fun y hy => hb y (mem_filter.mp hy).2.1).trans (card_nbr_le u)

lemma mem_wN {b : Lab d → ℝ} {v : Lab d ⊕ Lab d} (h : v ∈ C.wN b) : b (labOf v) ≠ 0 := by
  classical
  unfold wN at h
  obtain ⟨y, hy, rfl⟩ := mem_map.mp h
  simpa [cpE] using (mem_filter.mp hy).2.1

/-- Monotonicity of the McDiarmid bound in the number of seeds. -/
lemma tail_mono {t A K v V : ℝ} (hA : 0 < A) (hK : 0 < K) (hv : 0 < v) (hvV : v ≤ V) :
    2 * exp (-2 * t ^ 2 / (A ^ 2 * K * v)) ≤ 2 * exp (-2 * t ^ 2 / (A ^ 2 * K * V)) := by
  have hV : 0 < V := lt_of_lt_of_le hv hvV
  have h1 : 0 < A ^ 2 * K * v := by positivity
  have h2 : A ^ 2 * K * v ≤ A ^ 2 * K * V := mul_le_mul_of_nonneg_left hvV (by positivity)
  have : 2 * t ^ 2 / (A ^ 2 * K * V) ≤ 2 * t ^ 2 / (A ^ 2 * K * v) :=
    div_le_div_of_nonneg_left (by positivity) h1 h2
  have e1 : -2 * t ^ 2 / (A ^ 2 * K * v) = -(2 * t ^ 2 / (A ^ 2 * K * v)) := by ring
  have e2 : -2 * t ^ 2 / (A ^ 2 * K * V) = -(2 * t ^ 2 / (A ^ 2 * K * V)) := by ring
  rw [e1, e2]
  have := exp_le_exp.mpr (neg_le_neg this)
  linarith

lemma tail_of_card {V' : Type} [Fintype V'] [DecidableEq V'] (F : RForest V') (L : ℕ) (N : Finset V')
    (hN : N.Nonempty) {n : ℕ} (hn : N.card ≤ n) {t A : ℝ} (hA : 0 < A) :
    2 * exp (-2 * t ^ 2 / (A ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L N).card)) ≤
      2 * exp (-2 * t ^ 2 / (A ^ 2 * (8 * L + 8) ^ 2 * ((n : ℝ) * (4 * L + 4)))) := by
  have hv : 0 < ((F.vbl L N).card : ℝ) := by
    obtain ⟨y, hy⟩ := hN
    have : (F.vbl L N).Nonempty := ⟨y, mem_biUnion.mpr ⟨y, hy, mem_insert_self _ _⟩⟩
    exact_mod_cast this.card_pos
  have hvV : ((F.vbl L N).card : ℝ) ≤ (n : ℝ) * (4 * L + 4) := by
    have h1 := F.card_vbl_le L N
    have h2 : N.card * (4 * L + 4) ≤ n * (4 * L + 4) := Nat.mul_le_mul_right _ hn
    have : (F.vbl L N).card ≤ n * (4 * L + 4) := h1.trans h2
    exact_mod_cast this
  exact tail_mono hA (by positivity) hv hvV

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
/-- **The survivor tests.** -/
theorem survivor_tests (hI : (rfOf par dep hdep H).Indep) {cmax : ℕ}
    (hch : ∀ u, ((rfOf par dep hdep H).ch u).card ≤ cmax)
    {g : Lab d → Lab d → ℝ} (hg0 : ∀ x y, 0 ≤ g x y) {gmax : ℝ} (hgmax0 : 0 < gmax)
    (hgm : ∀ x y, g x y ≤ gmax) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {Z : Finset (Lab d)} (hZ : ∀ x ∈ Z, C.Act x)
    (hsupp : ∀ x y, g x y ≠ 0 → x ∈ Z ∧ C.Act y ∧ ∃ i, y = flipL (some i) x)
    {e : ℝ} (hrs : ∀ x ∈ Z, ∑ y, g x y = (1 + 16 * e) * W.nomb x)
    (hcs : ∀ y, ∑ x, g x y ≤ (1 - 16 * e) * W.nomb y)
    {K : Type} [Fintype K] [DecidableEq K] (Nh : K → Finset (Lab d ⊕ Lab d)) {nh τh : ℕ}
    (hnh : ∀ k, (Nh k).card ≤ nh) (hτh : ∀ v, (univ.filter fun k => v ∈ Nh k).card ≤ τh)
    (Ng : Finset (Lab d ⊕ Lab d)) (ag : Lab d ⊕ Lab d → ℝ) {Ag : ℝ} (hAg : ∀ v, |ag v| ≤ Ag)
    (hAg0 : 0 < Ag) {ng : ℕ} (hng : Ng.card ≤ ng)
    {tw th tg : ℝ} (htw : 0 < tw) (hth : 0 < th) (htg : 0 < tg)
    {p pg xg : ℝ} {Dl Dg : ℕ} (hp0 : 0 ≤ p) (hp4 : 4 * p ≤ 1) (hxg : 0 ≤ xg)
    (hT1 : 2 * exp (-2 * tw ^ 2 / ((gmax / β ^ 2) ^ 2 * (8 * L + 8) ^ 2 * ((d : ℝ) * (4 * L + 4)))) ≤ p)
    (hT2 : 2 * exp (-2 * th ^ 2 / ((8 * L + 8) ^ 2 * ((nh : ℝ) * (4 * L + 4)))) ≤ p)
    (hT3 : 2 * exp (-2 * tg ^ 2 / (Ag ^ 2 * (8 * L + 8) ^ 2 * ((ng : ℝ) * (4 * L + 4)))) ≤ pg)
    (hDl : max d nh * (4 * L + 4) * ((cmax + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dl)
    (hDg : ng * (4 * L + 4) * ((cmax + 1) ^ (4 * L + 3) * (2 * d + τh + 1)) ≤ Dg)
    (h1 : 2 * p * Dl + xg ≤ 1 / 2) (h2 : pg ≤ xg * (1 - 2 * p * Dg)) :
    ∃ ω : Lab d ⊕ Lab d → Option (Lab d ⊕ Lab d), 0 < pw ((rfOf par dep hdep H).plaw x) ω ∧
      (∀ x0, |∑ y, W.gn g x0 y * C.exF (rfOf par dep hdep H) L ω y -
          ∑ y, W.gn g x0 y * C.mexF (rfOf par dep hdep H) x L y| ≤ tw) ∧
      (∀ y0, |∑ x', W.gn g x' y0 * C.exF (rfOf par dep hdep H) L ω x' -
          ∑ x', W.gn g x' y0 * C.mexF (rfOf par dep hdep H) x L x'| ≤ tw) ∧
      (∀ x0 ∈ Z, |∑ y, W.gn g x0 y * C.exF (rfOf par dep hdep H) L ω y - (1 + 16 * e)| ≤
          tw + 1 / q * ∑ y, W.gn g x0 y) ∧
      (∀ y0, C.Act y0 → ∑ x', W.gn g x' y0 * C.exF (rfOf par dep hdep H) L ω x' ≤
          1 - 16 * e + tw + 1 / q * ∑ x', W.gn g x' y0) ∧
      (∀ k, |(rfOf par dep hdep H).test L (Nh k) (fun _ => 1) ω -
          ∑ v ∈ Nh k, pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ th) ∧
      |(rfOf par dep hdep H).test L Ng ag ω -
          ∑ v ∈ Ng, ag v * pPr ((rfOf par dep hdep H).plaw x) (fun ω => (rfOf par dep hdep H).expo L ω v)| ≤ tg := by
  set F := rfOf par dep hdep H with hF
  have hsupp2 : ∀ x y, g x y ≠ 0 → C.Act x ∧ C.Act y := fun x y h =>
    ⟨hZ x (hsupp x y h).1, (hsupp x y h).2.1⟩
  have hgn0 : ∀ x y, W.gn g x y ≠ 0 → g x y ≠ 0 := fun x y h hg => h (by unfold PWit.gn; rw [hg, zero_div])
  set Aw : ℝ := gmax / β ^ 2 with hAw
  have hAw0 : 0 < Aw := by positivity
  -- the family of tests
  let Nt : Option ((Lab d ⊕ Lab d) ⊕ K) → Finset (Lab d ⊕ Lab d) := fun j => match j with
    | none => Ng
    | some (Sum.inl (Sum.inl x0)) => C.wN (W.gn g x0)
    | some (Sum.inl (Sum.inr y0)) => C.wN (fun x' => W.gn g x' y0)
    | some (Sum.inr k) => Nh k
  let at' : Option ((Lab d ⊕ Lab d) ⊕ K) → Lab d ⊕ Lab d → ℝ := fun j => match j with
    | none => ag
    | some (Sum.inl (Sum.inl x0)) => wA (W.gn g x0)
    | some (Sum.inl (Sum.inr y0)) => wA (fun x' => W.gn g x' y0)
    | some (Sum.inr _) => fun _ => 1
  let At : Option ((Lab d ⊕ Lab d) ⊕ K) → ℝ := fun j => match j with
    | none => Ag
    | some (Sum.inl _) => Aw
    | some (Sum.inr _) => 1
  let tt : Option ((Lab d ⊕ Lab d) ⊕ K) → ℝ := fun j => match j with
    | none => tg
    | some (Sum.inl _) => tw
    | some (Sum.inr _) => th
  have hgnA : ∀ x y, |W.gn g x y| ≤ Aw := fun x y => by
    rw [abs_of_nonneg (gn_nonneg W hg0 hβ0 hβ1 hsupp2 x y)]
    exact gn_le W hg0 hgm hβ0 hβ1 hsupp2 x y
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
  have hcardOut : ∀ x0, (C.wN (W.gn g x0)).card ≤ d := fun x0 =>
    card_wN_le _ x0 fun y hy => by
      obtain ⟨-, -, i, hi⟩ := hsupp x0 y (hgn0 _ _ hy)
      exact mem_nbr' hi
  have hcardIn : ∀ y0, (C.wN (fun x' => W.gn g x' y0)).card ≤ d := fun y0 =>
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
        have := hgn0 _ _ (mem_wN (b := fun x' => W.gn g x' y0) hv)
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
  have hout : ∀ x0, |∑ y, W.gn g x0 y * C.exF F L ω y - ∑ y, W.gn g x0 y * C.mexF F x L y| ≤ tw := by
    intro x0
    rw [wtest_eq F x L ω (W.gn g x0)]
    exact hω (some (Sum.inl (Sum.inl x0)))
  have hin : ∀ y0, |∑ x', W.gn g x' y0 * C.exF F L ω x' - ∑ x', W.gn g x' y0 * C.mexF F x L x'| ≤ tw := by
    intro y0
    rw [wtest_eq F x L ω (fun x' => W.gn g x' y0)]
    exact hω (some (Sum.inl (Sum.inr y0)))
  refine ⟨ω, hωp, hout, hin, fun x0 hx0 => ?_, fun y0 hy0 => ?_, fun k => ?_, ?_⟩
  · have h1 := out_mean W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hg0 hβ0 hβ1 hZ
      (fun x y h => ⟨(hsupp x y h).1, (hsupp x y h).2.1⟩) hrs hx0
    have h2 := hout x0
    calc _ ≤ |∑ y, W.gn g x0 y * C.exF F L ω y - ∑ y, W.gn g x0 y * C.mexF F x L y| +
          |∑ y, W.gn g x0 y * C.mexF F x L y - (1 + 16 * e)| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add h2 h1
  · have h1 := in_mean W hq w' hw0 par dep hdep hpp hroot H hx L hm hrow hcol hg0 hβ0 hβ1 hsupp2 hcs hy0
    have h2 := (abs_le.mp (hin y0)).2
    linarith
  · have := hω (some (Sum.inr k))
    rw [F.pE_test] at this
    simpa [Nt, at', tt] using this
  · have := hω none
    rw [F.pE_test] at this
    exact this

end ErasedChart

end X1362
