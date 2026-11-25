import X1362.PlanGen
import X1362.EdgeBound

/-!
# Directed finish: separation on the surviving rows

`directed-finish.md` l. 41–63. The surviving rows are `Q_d \ U`. The base
graph keeps every interface except the blocked ones `Rm`: at most `k` per
row, and few per direction. A partition `R, T, W` of the surviving rows
with no kept edge from `R` to `T` has a large separator `W`:
* small sides (`≤ s_c`): the row certificate;
* medium sides (`≤ M`): the intact cube edge bound;
* large sides: Lemma 8, with `W ∪ U` as separator.

Hence the cut criterion of `route_of_cut` holds, and the surviving rows carry
a flow oracle with loads `K_c B + B` for demands of total at most `A_tot`.
-/

namespace X1362

open SimpleGraph Finset Real

variable {d : ℕ}

lemma card_flip_into (R Y : Finset (Cube d)) :
    ∑ x ∈ R, (univ.filter fun i : Fin d => flip i x ∈ Y).card ≤ d * Y.card := by
  classical
  rw [← card_sigma]
  calc (R.sigma fun x => univ.filter fun i : Fin d => flip i x ∈ Y).card
      ≤ (Y ×ˢ (univ : Finset (Fin d))).card := by
        apply card_le_card_of_injOn (fun p => (flip p.2 p.1, p.2))
        · intro p hp
          obtain ⟨-, h⟩ := mem_sigma.mp (mem_coe.mp hp)
          exact mem_coe.mpr (mem_product.mpr ⟨(mem_filter.mp h).2, mem_univ _⟩)
        · rintro ⟨x, i⟩ _ ⟨y, j⟩ _ h
          simp only [Prod.mk.injEq] at h
          obtain ⟨h1, rfl⟩ := h
          have := flip_injective i h1
          subst this; rfl
    _ = d * Y.card := by rw [card_product, card_univ, Fintype.card_fin, mul_comm]

/-- Boundary of `R` towards surviving rows outside `R`. -/
noncomputable def survBdry (U R : Finset (Cube d)) : ℕ := by
  classical exact ∑ x ∈ R, (univ.filter fun i : Fin d => flip i x ∉ R ∧ flip i x ∉ U).card

open Classical in
lemma bdry_split {U R T W : Finset (Cube d)} {Rm : SimpleGraph (Cube d)} {k : ℕ}
    (hcov : ∀ x, x ∈ R ∨ x ∈ T ∨ x ∈ W ∨ x ∈ U)
    (hRT : ∀ x ∈ R, ∀ y ∈ T, (cubeGraph d).Adj x y → Rm.Adj x y)
    (hk : ∀ x, (univ.filter fun i : Fin d => Rm.Adj x (flip i x)).card ≤ k) :
    survBdry U R ≤ k * R.card + d * W.card ∧ outDeg R ≤ k * R.card + d * W.card + d * U.card := by
  classical
  have hpt : ∀ x ∈ R, (univ.filter fun i : Fin d => flip i x ∉ R).card ≤
      k + (univ.filter fun i : Fin d => flip i x ∈ W).card +
        (univ.filter fun i : Fin d => flip i x ∈ U).card ∧
      (univ.filter fun i : Fin d => flip i x ∉ R ∧ flip i x ∉ U).card ≤
        k + (univ.filter fun i : Fin d => flip i x ∈ W).card := by
    intro x hx
    have hsub1 : (univ.filter fun i : Fin d => flip i x ∉ R) ⊆
        (univ.filter fun i : Fin d => Rm.Adj x (flip i x)) ∪
          (univ.filter fun i : Fin d => flip i x ∈ W) ∪ (univ.filter fun i : Fin d => flip i x ∈ U) := by
      intro i hi
      have hnR := (mem_filter.mp hi).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rcases hcov (flip i x) with h | h | h | h
      · exact absurd h hnR
      · exact Or.inl (Or.inl (hRT x hx _ h (adj_flip i x)))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hsub2 : (univ.filter fun i : Fin d => flip i x ∉ R ∧ flip i x ∉ U) ⊆
        (univ.filter fun i : Fin d => Rm.Adj x (flip i x)) ∪
          (univ.filter fun i : Fin d => flip i x ∈ W) := by
      intro i hi
      obtain ⟨hnR, hnU⟩ := (mem_filter.mp hi).2
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rcases hcov (flip i x) with h | h | h | h
      · exact absurd h hnR
      · exact Or.inl (hRT x hx _ h (adj_flip i x))
      · exact Or.inr h
      · exact absurd h hnU
    constructor
    · refine (card_le_card hsub1).trans ((card_union_le _ _).trans ?_)
      have := card_union_le (univ.filter fun i : Fin d => Rm.Adj x (flip i x))
        (univ.filter fun i : Fin d => flip i x ∈ W)
      have := hk x; omega
    · refine (card_le_card hsub2).trans ((card_union_le _ _).trans ?_)
      have := hk x; omega
  have hW := card_flip_into R W
  have hU := card_flip_into R U
  constructor
  · unfold survBdry
    calc ∑ x ∈ R, (univ.filter fun i : Fin d => flip i x ∉ R ∧ flip i x ∉ U).card
        ≤ ∑ x ∈ R, (k + (univ.filter fun i : Fin d => flip i x ∈ W).card) :=
          sum_le_sum fun x hx => (hpt x hx).2
      _ ≤ k * R.card + d * W.card := by rw [sum_add_distrib, sum_const, smul_eq_mul]; linarith
  · unfold outDeg
    calc ∑ x ∈ R, (univ.filter fun i : Fin d => flip i x ∉ R).card
        ≤ ∑ x ∈ R, (k + (univ.filter fun i : Fin d => flip i x ∈ W).card +
          (univ.filter fun i : Fin d => flip i x ∈ U).card) := sum_le_sum fun x hx => (hpt x hx).1
      _ ≤ k * R.card + d * W.card + d * U.card := by
          rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul]; linarith

lemma toNat_add_toNat_neg (z : ℤ) : (z.toNat : ℤ) + ((-z).toNat : ℤ) = |z| := by
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]
    have h1 : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h
    have h2 : (-z).toNat = 0 := Int.toNat_eq_zero.mpr (by omega)
    rw [h1, h2]; simp
  · rw [abs_of_neg h]
    have h1 : z.toNat = 0 := Int.toNat_eq_zero.mpr h.le
    have h2 : (((-z).toNat : ℕ) : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    rw [h1, h2]; simp

lemma real_step {B s Kc a W : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (hKc : 0 ≤ Kc) (hK : 2 ≤ Kc * a)
    (hW : a * s / 2 ≤ W) : B * s ≤ Kc * B * W := by
  have h1 : B * s ≤ B * s * (Kc * a / 2) := le_mul_of_one_le_right (by positivity) (by linarith)
  calc B * s ≤ B * s * (Kc * a / 2) := h1
    _ = Kc * B * (a * s / 2) := by ring
    _ ≤ Kc * B * W := mul_le_mul_of_nonneg_left hW (by positivity)

lemma small_W {a d s W : ℝ} (hd : 0 < d) (hs : 0 ≤ s) (h : a * d * s ≤ 14 * s + d * W)
    (ha : 28 ≤ a * d) : a * s / 2 ≤ W := by
  have h1 : d * (a * s / 2) ≤ d * W := by nlinarith
  exact le_of_mul_le_mul_left h1 hd

lemma med_W {γ d s W Uc : ℝ} (hd : 0 < d) (h : s * (γ * d) ≤ 14 * s + d * W + d * Uc)
    (hU : d * Uc ≤ (γ * d - 28) * s / 2) : γ * s / 2 ≤ W := by
  have h1 : d * (γ * s / 2) ≤ d * W := by nlinarith
  exact le_of_mul_le_mul_left h1 hd


open Classical in
/-- **The cut criterion on the surviving rows.** -/
theorem finish_crit (hBB : BonamiBeckner) :
    ∃ β > (0 : ℝ), ∀ (d : ℕ), 1 ≤ d → ∀ (U : Finset (Cube d)) (Rm : SimpleGraph (Cube d)),
      Rm ≤ cubeGraph d →
      (∀ x, (univ.filter fun i : Fin d => Rm.Adj x (flip i x)).card ≤ 14) →
      (∀ i : Fin d, ((univ.filter fun x => Rm.Adj x (flip i x)).card : ℝ) ≤ β * 2 ^ d) →
      ∀ (a₀ γ : ℝ) (sc M Kc Atot : ℕ),
      (∀ X : Finset (Cube d), Disjoint X U → X.card ≤ sc → a₀ * d * X.card ≤ survBdry U X) →
      28 ≤ a₀ * d → 28 ≤ γ * d → 0 < γ → 0 < a₀ →
      logb 2 M ≤ (1 - γ) * d → 28 * sc + 2 * d * U.card ≤ γ * d * sc →
      2 ≤ Kc * a₀ → 2 ≤ Kc * γ →
      (Atot : ℝ) ≤ 2 * Kc * (M / (2 * π * √d) - U.card) →
      ∀ R T W : Finset (Cube d), (∀ x, x ∈ R ∨ x ∈ T ∨ x ∈ W ∨ x ∈ U) →
        Disjoint R T → Disjoint R W → Disjoint T W → Disjoint R U → Disjoint T U → Disjoint W U →
        (∀ x ∈ R, ∀ y ∈ T, (cubeGraph d).Adj x y → Rm.Adj x y) →
      ∀ b : Cube d → ℤ, (∀ x ∈ U, b x = 0) → ∑ x, b x = 0 → ∀ B : ℕ, 1 ≤ B → (∀ x, |b x| ≤ B) →
        ∑ x, |b x| ≤ Atot →
        (∑ x ∈ R, ((b x).toNat : ℤ)) ≤ Kc * B * W.card + ∑ y ∈ R ∪ W, ((-b y).toNat : ℤ) := by
  classical
  obtain ⟨β, hβ, hL8⟩ := lemma8 hBB 14 (by norm_num)
  refine ⟨β, hβ, ?_⟩
  intro d hd U Rm hRm hk hdir a₀ γ sc M Kc Atot hcert ha0 hγd hγ ha0p hM hU hK1 hK2 hlarge
    R T W hcov hRT hRW hTW hRU hTU hWU hedge b hbU hb0 B hB1 hB htot
  -- the excess
  have hbmU : ∑ y ∈ U, ((-b y).toNat : ℤ) = 0 := sum_eq_zero fun y hy => by rw [hbU y hy]; simp
  have hcov3 : ∀ x, x ∈ R ∨ x ∈ T ∨ x ∈ W ∪ U := by
    intro x; rcases hcov x with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (mem_union_left _ h))
    · exact Or.inr (Or.inr (mem_union_right _ h))
  have hex := excess_le hb0 hB R T (W ∪ U) hcov3 hRT (disjoint_union_right.mpr ⟨hRW, hRU⟩)
    (disjoint_union_right.mpr ⟨hTW, hTU⟩)
  have hRWU : R ∪ (W ∪ U) = (R ∪ W) ∪ U := by rw [union_assoc]
  rw [hRWU, sum_union (disjoint_union_left.mpr ⟨hRU, hWU⟩), hbmU, add_zero] at hex
  set E := (∑ x ∈ R, ((b x).toNat : ℤ)) - ∑ y ∈ R ∪ W, ((-b y).toNat : ℤ)
  -- the total bound
  have hpos : ∑ x, ((b x).toNat : ℤ) = ∑ x, ((-b x).toNat : ℤ) := by
    have : ∑ x, (((b x).toNat : ℤ) - ((-b x).toNat : ℤ)) = 0 := by simp_rw [toNat_diff]; exact hb0
    rw [sum_sub_distrib, sub_eq_zero] at this; exact this
  have htot2 : 2 * ∑ x, ((b x).toNat : ℤ) ≤ Atot := by
    have : ∑ x, (((b x).toNat : ℤ) + ((-b x).toNat : ℤ)) = ∑ x, |b x| := by
      simp_rw [toNat_add_toNat_neg]
    rw [sum_add_distrib, ← hpos] at this; linarith
  have hE2 : E ≤ ∑ x, ((b x).toNat : ℤ) := by
    have h1 : ∑ x ∈ R, ((b x).toNat : ℤ) ≤ ∑ x, ((b x).toNat : ℤ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by positivity
    have h2 : 0 ≤ ∑ y ∈ R ∪ W, ((-b y).toNat : ℤ) := sum_nonneg fun y _ => by positivity
    simp only [E]; linarith
  -- separator bounds on the smaller side
  set s := min R.card T.card with hs
  have hside : ∃ X : Finset (Cube d), X.card = s ∧ Disjoint X U ∧
      survBdry U X ≤ 14 * X.card + d * W.card ∧ outDeg X ≤ 14 * X.card + d * W.card + d * U.card := by
    rcases le_total R.card T.card with h | h
    · obtain ⟨h1, h2⟩ := bdry_split (R := R) (T := T) (W := W) (U := U) hcov hedge hk
      exact ⟨R, by rw [hs, min_eq_left h], hRU, h1, h2⟩
    · have hcov' : ∀ x, x ∈ T ∨ x ∈ R ∨ x ∈ W ∨ x ∈ U := by
        intro x; rcases hcov x with h' | h' | h' | h' <;> tauto
      obtain ⟨h1, h2⟩ := bdry_split (R := T) (T := R) (W := W) (U := U) hcov'
        (fun x hx y hy hxy => (hedge y hy x hx hxy.symm).symm) hk
      exact ⟨T, by rw [hs, min_eq_right h], hTU, h1, h2⟩
  obtain ⟨X, hXs, hXU, hX1, hX2⟩ := hside
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hEs : (E : ℝ) ≤ B * s := by exact_mod_cast hex
  have hgoal : (E : ℝ) ≤ Kc * B * W.card := by
    rcases le_or_gt s sc with hsc | hsc
    · -- small: the row certificate
      have hc := hcert X hXU (by omega)
      have hX1' : (survBdry U X : ℝ) ≤ 14 * X.card + d * W.card := by exact_mod_cast hX1
      rw [hXs] at hc hX1'
      have hW : a₀ * s / 2 ≤ W.card := small_W hdR (by positivity) (by linarith) ha0
      have := real_step (B := (B : ℝ)) (hB := by positivity) (by positivity) (by positivity) hK1 hW
      linarith
    rcases le_or_gt s M with hsM | hsM
    · -- medium: the cube edge bound
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
      have hcb := outDeg_ge X
      have hX2' : (outDeg X : ℝ) ≤ 14 * X.card + d * W.card + d * U.card := by exact_mod_cast hX2
      rw [hXs] at hcb hX2'
      have hlog : logb 2 s ≤ (1 - γ) * d :=
        (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by exact_mod_cast hsM)).trans hM
      have hsc' : (sc : ℝ) ≤ s := by exact_mod_cast hsc.le
      have hU' : (d : ℝ) * U.card ≤ (γ * d - 28) * s / 2 := by
        have : (d : ℝ) * U.card ≤ (γ * d - 28) * sc / 2 := by linarith
        have h2 : (γ * d - 28) * sc ≤ (γ * d - 28) * s :=
          mul_le_mul_of_nonneg_left hsc' (by linarith)
        linarith
      have h1 : (s : ℝ) * (γ * d) ≤ 14 * s + d * W.card + d * U.card := by
        have h3 : (s : ℝ) * (γ * d) ≤ s * (d - logb 2 s) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hW : γ * s / 2 ≤ W.card := med_W hdR h1 hU'
      have := real_step (B := (B : ℝ)) (hB := by positivity) (by positivity) (by positivity) hK2 hW
      linarith
    · -- large: Lemma 8
      have h8 := hL8 d hd Rm hRm hk hdir R T (W ∪ U) hcov3 hRT
        (disjoint_union_right.mpr ⟨hRW, hRU⟩) (disjoint_union_right.mpr ⟨hTW, hTU⟩) hedge
      rw [card_union_of_disjoint hWU] at h8
      have hsq : 0 < 2 * π * √(d : ℝ) := by positivity
      have hW : (M : ℝ) / (2 * π * √d) - U.card ≤ W.card := by
        have hM' : (M : ℝ) < s := by exact_mod_cast hsM
        have : (s : ℝ) ≤ 2 * π * √d * (W.card + U.card) := by
          push_cast at h8; rw [hs, Nat.cast_min]; exact h8
        rw [sub_le_iff_le_add, div_le_iff₀ hsq]
        nlinarith
      have hE' : (E : ℝ) ≤ Atot / 2 := by
        have : (E : ℝ) ≤ ∑ x, ((b x).toNat : ℤ) := by exact_mod_cast hE2
        have h2 : (2 * ∑ x, ((b x).toNat : ℤ) : ℤ) ≤ (Atot : ℤ) := htot2
        have h3 : ((2 * ∑ x, ((b x).toNat : ℤ) : ℤ) : ℝ) ≤ Atot := by exact_mod_cast h2
        push_cast at h3 this ⊢; linarith
      have hKc : (0 : ℝ) ≤ Kc := by positivity
      have h1 : (Atot : ℝ) / 2 ≤ Kc * W.card := by
        have := mul_le_mul_of_nonneg_left hW hKc
        linarith
      have h2 : (Kc : ℝ) * W.card ≤ Kc * B * W.card := by
        have := mul_le_mul_of_nonneg_left hBR (by positivity : (0 : ℝ) ≤ Kc * W.card)
        linarith
      linarith
  have : E ≤ Kc * B * W.card := by exact_mod_cast hgoal
  simp only [E] at this; linarith

/-- The surviving rows. -/
abbrev SurvRow (U : Finset (Cube d)) := {x : Cube d // x ∉ U}

/-- The kept base graph on the surviving rows. -/
def keptG (U : Finset (Cube d)) (Rm : SimpleGraph (Cube d)) : SimpleGraph (SurvRow U) :=
  (cubeGraph d \ Rm).comap Subtype.val

lemma sum_survRow {U : Finset (Cube d)} (b : SurvRow U → ℤ) :
    ∑ x : Cube d, (if h : x ∉ U then b ⟨x, h⟩ else 0) = ∑ x : SurvRow U, b x := by
  classical
  rw [← sum_filter_add_sum_filter_not univ (fun x : Cube d => x ∉ U)]
  have h0 : ∑ x ∈ univ.filter (fun x : Cube d => ¬ x ∉ U), (if h : x ∉ U then b ⟨x, h⟩ else 0) = 0 :=
    sum_eq_zero fun x hx => by rw [dif_neg (mem_filter.mp hx).2]
  rw [h0, add_zero]
  rw [Finset.sum_subtype (univ.filter fun x : Cube d => x ∉ U) (p := fun x => x ∉ U)
    (fun x => by simp)]
  apply sum_congr rfl; intro x _; rw [dif_pos x.2]

lemma sum_map_survRow {U : Finset (Cube d)} (R : Finset (SurvRow U)) (f : Cube d → ℤ) :
    ∑ x ∈ R.map (Function.Embedding.subtype _), f x = ∑ x ∈ R, f x.1 := by
  rw [sum_map]; rfl

open Classical in
/-- **The flow oracle on the surviving rows.** -/
theorem finish_oracle (hBB : BonamiBeckner) :
    ∃ β > (0 : ℝ), ∀ (d : ℕ), 1 ≤ d → ∀ (U : Finset (Cube d)) (Rm : SimpleGraph (Cube d)),
      Rm ≤ cubeGraph d →
      (∀ x, (univ.filter fun i : Fin d => Rm.Adj x (flip i x)).card ≤ 14) →
      (∀ i : Fin d, ((univ.filter fun x => Rm.Adj x (flip i x)).card : ℝ) ≤ β * 2 ^ d) →
      ∀ (a₀ γ : ℝ) (sc M Kc Atot : ℕ),
      (∀ X : Finset (Cube d), Disjoint X U → X.card ≤ sc → a₀ * d * X.card ≤ survBdry U X) →
      28 ≤ a₀ * d → 28 ≤ γ * d → 0 < γ → 0 < a₀ →
      logb 2 M ≤ (1 - γ) * d → 28 * sc + 2 * d * U.card ≤ γ * d * sc →
      2 ≤ Kc * a₀ → 2 ≤ Kc * γ →
      (Atot : ℝ) ≤ 2 * Kc * (M / (2 * π * √d) - U.card) →
      FlowOracleG (keptG U Rm) (fun B => Kc * B + B) Atot := by
  classical
  obtain ⟨β, hβ, hcrit⟩ := finish_crit hBB
  refine ⟨β, hβ, ?_⟩
  intro d hd U Rm hRm hk hdir a₀ γ sc M Kc Atot hcert ha0 hγd hγ ha0p hM hU hK1 hK2 hlarge
  intro B b hb0 hB htot
  rcases Nat.eq_zero_or_pos B with hB0 | hB1
  · -- no demand
    refine ⟨fun _ _ => 0, by simp, fun x => ?_, fun x => by simp⟩
    have := hB x; rw [hB0] at this; simp at this ⊢; omega
  apply route_of_cut (keptG U Rm) (Kc * B) hb0 hB
  intro R T W hcov hRT hRW hTW hedge
  set e := Function.Embedding.subtype (fun x : Cube d => x ∉ U)
  set b' : Cube d → ℤ := fun x => if h : x ∉ U then b ⟨x, h⟩ else 0 with hb'
  have hb'v : ∀ x : SurvRow U, b' x.1 = b x := fun x => by simp only [hb', dif_pos x.2]
  have key := hcrit d hd U Rm hRm hk hdir a₀ γ sc M Kc Atot hcert ha0 hγd hγ ha0p hM hU hK1 hK2 hlarge
    (R.map e) (T.map e) (W.map e)
    (by
      intro x
      by_cases hx : x ∈ U
      · exact Or.inr (Or.inr (Or.inr hx))
      · rcases hcov ⟨x, hx⟩ with h | h | h
        · exact Or.inl (mem_map.mpr ⟨_, h, rfl⟩)
        · exact Or.inr (Or.inl (mem_map.mpr ⟨_, h, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl (mem_map.mpr ⟨_, h, rfl⟩))))
    (disjoint_map e |>.mpr hRT) (disjoint_map e |>.mpr hRW) (disjoint_map e |>.mpr hTW)
    (by rw [Finset.disjoint_left]; rintro x hx hU'; obtain ⟨y, -, rfl⟩ := mem_map.mp hx; exact y.2 hU')
    (by rw [Finset.disjoint_left]; rintro x hx hU'; obtain ⟨y, -, rfl⟩ := mem_map.mp hx; exact y.2 hU')
    (by rw [Finset.disjoint_left]; rintro x hx hU'; obtain ⟨y, -, rfl⟩ := mem_map.mp hx; exact y.2 hU')
    (by
      intro x hx y hy hxy
      obtain ⟨x', hx', rfl⟩ := mem_map.mp hx
      obtain ⟨y', hy', rfl⟩ := mem_map.mp hy
      by_contra hn
      exact hedge x' hx' y' hy' ⟨hxy, hn⟩)
    b' (fun x hx => by simp only [hb', dif_neg (not_not.mpr hx)])
    (by rw [sum_survRow]; exact hb0) B hB1
    (fun x => by
      by_cases h : x ∉ U
      · simp only [hb', dif_pos h]; exact hB _
      · simp only [hb', dif_neg h, abs_zero]; positivity)
    (by
      have : ∑ x : Cube d, |b' x| = ∑ x : SurvRow U, |b x| := by
        rw [← sum_survRow (fun x => |b x|)]
        apply sum_congr rfl; intro x _
        by_cases h : x ∉ U
        · simp only [hb', dif_pos h]
        · simp only [hb', dif_neg h, abs_zero]
      rw [this]; exact htot)
  rw [sum_map_survRow, ← map_union, sum_map_survRow, card_map] at key
  simp_rw [hb'v] at key
  push_cast at key ⊢
  linarith

end X1362
