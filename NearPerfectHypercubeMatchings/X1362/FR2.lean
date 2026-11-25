import X1362.FR1
import X1362.Coarea
import X1362.RepairClose
import X1362.EdgeBound
import X1362.Separator3
import X1362.NearHalf

/-!
# Flat reserve, part 2: expansion inside the reserve

`X1362-proof.md` l. 2777–2818 ("Expansion inside the reserve"). Deterministic.
The background cube is `Q_D`; `F` is the set of flagged background addresses.

Hypotheses (outputs of the flag selection, `FR3`):
* every address has at least `r0 > 0` flagged neighbours;
* `HelperProp F H`: for every address `a` and every word `w` of 2 or 3
  directions, at least `H > 0` helper directions `h ∉ w` have all the
  interior labels `flip h a, then w flipped in order` flagged.

Words are taken in the order of the route (`flipLw`), not sorted; this is a
harmless variant of the manuscript's "differing directions in increasing
order" (the helper test is applied to every word).

**`reserve_expansion`**: for every `S ⊆ F`,
`|S| (D - log₂ (2|S|(1 + D/r0))) ≤ 4 Λ · e(S, F \ S)`, where
`Λ = 1 + 8D²/(r0 H) + 5D³/(r0² H)`.

Proof as in the manuscript: the extension `p` of `1_S` by neighbour averages,
the comparison of `|p(u) - p(v)|` with routes inside the reserve (each route
is named by the original edge, the representative flips and a helper, and
the sum over names is computed by re-indexing the start by an involution),
a good threshold in `[1/2, 1)` (`coarea_grid`), the mass bound and the cube
edge bound `outDeg_ge`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

open Finset Real

variable {D : ℕ}

/-- Flip along a list of directions, head first. -/
def flipLw : List (Fin D) → Cube D → Cube D
  | [], x => x
  | i :: l, x => flipLw l (flip i x)

@[simp] lemma flipLw_nil (x : Cube D) : flipLw [] x = x := rfl
@[simp] lemma flipLw_cons (i : Fin D) (l : List (Fin D)) (x : Cube D) :
    flipLw (i :: l) x = flipLw l (flip i x) := rfl

lemma flipLw_append (l l' : List (Fin D)) (x : Cube D) :
    flipLw (l ++ l') x = flipLw l' (flipLw l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => simp [ih]

lemma flipLw_flip (l : List (Fin D)) (i : Fin D) (x : Cube D) :
    flipLw l (flip i x) = flip i (flipLw l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons j l ih => rw [flipLw_cons, flipLw_cons, flip_comm j i, ih]

lemma flipLw_flipL (l : List (Fin D)) (x : Cube D) : flipLw l (flipLw l x) = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => rw [flipLw_cons, flipLw_cons, flipLw_flip, ih, flip_flip]

/-- `flipLw l` as an involutive equivalence. -/
def flipLwEquiv (l : List (Fin D)) : Cube D ≃ Cube D :=
  ⟨flipLw l, flipLw l, flipLw_flipL l, flipLw_flipL l⟩

lemma sum_flipL (f : Cube D → Fin D → ℝ) (l : List (Fin D)) (k : Fin D) :
    ∑ x, f (flipLw l x) k = ∑ x, f x k :=
  Equiv.sum_comp (flipLwEquiv l) (fun x => f x k)

/-- The `j`-th interior label of the helper route from `a` along `w` with
helper `h`. -/
def hint (a : Cube D) (w : List (Fin D)) (h : Fin D) (j : ℕ) : Cube D :=
  flipLw (w.take j) (flip h a)

lemma flip_hint_length (a : Cube D) (w : List (Fin D)) (h : Fin D) :
    flip h (hint a w h w.length) = flipLw w a := by
  unfold hint; rw [List.take_length, flipLw_flip, flip_flip]

/-- The valid helpers for `a` and `w`. -/
noncomputable def helpers (F : Finset (Cube D)) (a : Cube D) (w : List (Fin D)) : Finset (Fin D) := by
  classical exact univ.filter fun h => h ∉ w ∧ ∀ j ≤ w.length, hint a w h j ∈ F

lemma mem_helpers {F : Finset (Cube D)} {a : Cube D} {w : List (Fin D)} {h : Fin D} :
    h ∈ helpers F a w ↔ h ∉ w ∧ ∀ j ≤ w.length, hint a w h j ∈ F := by
  unfold helpers; simp

/-- **The helper property** of the flagged set. -/
def HelperProp (F : Finset (Cube D)) (H : ℝ) : Prop :=
  ∀ (a : Cube D) (w : List (Fin D)), (w.length = 2 ∨ w.length = 3) →
    H ≤ ((helpers F a w).card : ℝ)

/-! ## The extension and the route functions -/

section Ext

variable (F S : Finset (Cube D))

/-- The indicator of `S`. -/
noncomputable def gS (x : Cube D) : ℝ := if x ∈ S then 1 else 0

/-- Discrepancy on a reserve edge. -/
noncomputable def fS (u : Cube D) (k : Fin D) : ℝ :=
  if u ∈ F ∧ flip k u ∈ F then |gS S u - gS S (flip k u)| else 0

/-- The representative weights. -/
noncomputable def piR (x : Cube D) : Option (Fin D) → ℝ
  | none => if x ∈ F then 1 else 0
  | some a => if x ∉ F ∧ flip a x ∈ F then 1 / ((flagD F x).card : ℝ) else 0

/-- The representative. -/
def stepO : Option (Fin D) → Cube D → Cube D
  | none, x => x
  | some a, x => flip a x

/-- The extension `p` of the indicator of `S`. -/
noncomputable def pS (x : Cube D) : ℝ := ∑ α, piR F x α * gS S (stepO α x)

variable {F S}

lemma gS_nonneg (x : Cube D) : 0 ≤ gS S x := by unfold gS; split_ifs <;> norm_num
lemma gS_le_one (x : Cube D) : gS S x ≤ 1 := by unfold gS; split_ifs <;> norm_num
lemma fS_nonneg (u : Cube D) (k : Fin D) : 0 ≤ fS F S u k := by
  unfold fS; split_ifs <;> positivity

lemma fS_eq {u : Cube D} {k : Fin D} (hu : u ∈ F) (hk : flip k u ∈ F) :
    fS F S u k = |gS S u - gS S (flip k u)| := by
  unfold fS; rw [if_pos ⟨hu, hk⟩]

lemma piR_nonneg (x : Cube D) (α : Option (Fin D)) : 0 ≤ piR F x α := by
  cases α <;> simp only [piR] <;> split_ifs <;> positivity

lemma sum_piR (hpos : ∀ x, x ∉ F → 0 < (flagD F x).card) (x : Cube D) :
    ∑ α, piR F x α = 1 := by
  rw [Fintype.sum_option]
  by_cases hx : x ∈ F
  · simp [piR, hx]
  · set c : ℝ := ((flagD F x).card : ℝ) with hcdef
    have hpt : ∀ a, piR F x (some a) = if flip a x ∈ F then 1 / c else 0 := by
      intro a; simp only [piR, hx, not_false_eq_true, true_and]; rfl
    have h1 : ∑ a, piR F x (some a) = ((univ.filter fun a => flip a x ∈ F).card : ℝ) * (1 / c) := by
      simp_rw [hpt]; rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    have hc' : ((univ.filter fun a => flip a x ∈ F).card : ℝ) = c := rfl
    have hc : (0 : ℝ) < c := by rw [hcdef]; exact_mod_cast hpos x hx
    rw [h1, hc']
    have : piR F x none = 0 := by simp only [piR, hx, ite_false]
    rw [this, zero_add]
    field_simp

lemma piR_none_le (x : Cube D) : piR F x none ≤ 1 := by
  simp only [piR]; split_ifs <;> norm_num

lemma piR_some_le {r0 : ℝ} (hr0 : 0 < r0) (hdeg : ∀ x, r0 ≤ (flagD F x).card) (x : Cube D)
    (a : Fin D) : piR F x (some a) ≤ 1 / r0 := by
  simp only [piR]; split_ifs
  · exact one_div_le_one_div_of_le hr0 (hdeg x)
  · positivity

lemma stepO_mem {x : Cube D} {α : Option (Fin D)} (h : piR F x α ≠ 0) : stepO α x ∈ F := by
  cases α with
  | none =>
    show x ∈ F
    simp only [piR] at h; by_contra hc; exact h (if_neg hc)
  | some a =>
    show flip a x ∈ F
    simp only [piR] at h; by_contra hc; apply h; rw [if_neg]; intro hh; exact hc hh.2

lemma pS_nonneg (x : Cube D) : 0 ≤ pS F S x :=
  sum_nonneg fun α _ => mul_nonneg (piR_nonneg x α) (gS_nonneg _)

lemma pS_le_one (hpos : ∀ x, x ∉ F → 0 < (flagD F x).card) (x : Cube D) : pS F S x ≤ 1 := by
  calc pS F S x ≤ ∑ α, piR F x α := sum_le_sum fun α _ =>
        mul_le_of_le_one_right (piR_nonneg x α) (gS_le_one _)
    _ = 1 := sum_piR hpos x

lemma pS_eq_one (hS : S ⊆ F) {x : Cube D} (hx : x ∈ S) : pS F S x = 1 := by
  unfold pS
  rw [Fintype.sum_option]
  have hF := hS hx
  simp [piR, hF, stepO, gS, hx]

lemma pS_diff (hpos : ∀ x, x ∉ F → 0 < (flagD F x).card) (x y : Cube D) :
    |pS F S x - pS F S y| ≤ ∑ α, ∑ β, piR F x α * piR F y β *
      |gS S (stepO α x) - gS S (stepO β y)| := by
  have e : pS F S x - pS F S y = ∑ α, ∑ β, piR F x α * piR F y β *
      (gS S (stepO α x) - gS S (stepO β y)) := by
    have h1 : ∑ α, ∑ β, piR F x α * piR F y β * gS S (stepO α x) = pS F S x := by
      unfold pS; apply sum_congr rfl; intro α _
      have e1 : (∑ β, piR F x α * piR F y β * gS S (stepO α x)) =
          (piR F x α * gS S (stepO α x)) * ∑ β, piR F y β := by
        rw [mul_sum]; apply sum_congr rfl; intro β _; ring
      rw [e1, sum_piR hpos, mul_one]
    have h2 : ∑ α, ∑ β, piR F x α * piR F y β * gS S (stepO β y) = pS F S y := by
      rw [sum_comm]; unfold pS; apply sum_congr rfl; intro β _
      have e1 : (∑ α, piR F x α * piR F y β * gS S (stepO β y)) =
          (piR F y β * gS S (stepO β y)) * ∑ α, piR F x α := by
        rw [mul_sum]; apply sum_congr rfl; intro α _; ring
      rw [e1, sum_piR hpos, mul_one]
    rw [← h1, ← h2, ← sum_sub_distrib]; apply sum_congr rfl; intro α _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro β _; ring
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun β _ => ?_))
  rw [abs_mul, abs_of_nonneg (mul_nonneg (piR_nonneg x α) (piR_nonneg y β))]

lemma mass_le {r0 : ℝ} (hr0 : 0 < r0) (hdeg : ∀ x, r0 ≤ (flagD F x).card) :
    ∑ x, pS F S x ≤ S.card * (1 + D / r0) := by
  have hg : ∑ x, gS S x = S.card := by
    unfold gS; rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  unfold pS
  simp_rw [Fintype.sum_option]
  rw [sum_add_distrib]
  have h1 : ∑ x, piR F x none * gS S (stepO none x) ≤ S.card := by
    rw [← hg]; exact sum_le_sum fun x _ => mul_le_of_le_one_left (gS_nonneg _) (piR_none_le x)
  have h2 : ∑ x, ∑ a, piR F x (some a) * gS S (stepO (some a) x) ≤ S.card * (D / r0) := by
    calc ∑ x, ∑ a, piR F x (some a) * gS S (stepO (some a) x)
        ≤ ∑ x, ∑ a : Fin D, 1 / r0 * gS S (flip a x) :=
          sum_le_sum fun x _ => sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right (piR_some_le hr0 hdeg x a) (gS_nonneg _)
      _ = ∑ a : Fin D, 1 / r0 * ∑ x, gS S (flip a x) := by
          rw [sum_comm]; apply sum_congr rfl; intro a _; rw [mul_sum]
      _ = S.card * (D / r0) := by
          simp_rw [sum_flip _ (gS S), hg]
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-! ### Routes -/

variable (F S)

/-- Route bound for the representative pair `(none, none)`. -/
noncomputable def Rnn (x : Cube D) (i : Fin D) : ℝ := fS F S x i

/-- Route bound for `(some a, none)`: word `[a, i]` from `flip a x`. -/
noncomputable def Ran (H : ℝ) (x : Cube D) (i a : Fin D) : ℝ :=
  1 / H * ∑ h, (fS F S (flip a x) h + fS F S (flip h (flip a x)) a +
    fS F S (flip a (flip h (flip a x))) i + fS F S (flip i (flip a (flip h (flip a x)))) h)

/-- Route bound for `(none, some b)`: word `[i, b]` from `x`. -/
noncomputable def Rnb (H : ℝ) (x : Cube D) (i b : Fin D) : ℝ :=
  1 / H * ∑ h, (fS F S x h + fS F S (flip h x) i + fS F S (flip i (flip h x)) b +
    fS F S (flip b (flip i (flip h x))) h)

/-- Route bound for `(some a, some b)`: word `[a, i, b]` from `flip a x`. -/
noncomputable def Rab (H : ℝ) (x : Cube D) (i a b : Fin D) : ℝ :=
  1 / H * ∑ h, (fS F S (flip a x) h + fS F S (flip h (flip a x)) a +
    fS F S (flip a (flip h (flip a x))) i + fS F S (flip i (flip a (flip h (flip a x)))) b +
    fS F S (flip b (flip i (flip a (flip h (flip a x))))) h)

/-- The route bound by representative pattern. -/
noncomputable def Rgen (H : ℝ) (x : Cube D) (i : Fin D) : Option (Fin D) → Option (Fin D) → ℝ
  | none, none => Rnn F S x i
  | some a, none => Ran F S H x i a
  | none, some b => Rnb F S H x i b
  | some a, some b => Rab F S H x i a b

/-- The weight bound by pattern. -/
noncomputable def cW (r0 : ℝ) : Option (Fin D) → ℝ
  | none => 1
  | some _ => 1 / r0

variable {F S}

lemma Rgen_nonneg {H : ℝ} (hH : 0 < H) (x : Cube D) (i : Fin D) (α β : Option (Fin D)) :
    0 ≤ Rgen F S H x i α β := by
  have h0 := fun u k => fS_nonneg (F := F) (S := S) u k
  cases α <;> cases β <;> simp only [Rgen, Rnn, Ran, Rnb, Rab]
  · exact h0 _ _
  all_goals
    apply mul_nonneg (by positivity)
    apply sum_nonneg; intro h _
    repeat' apply add_nonneg
    all_goals exact h0 _ _

lemma avg_route {H : ℝ} (hH : 0 < H) {s : Finset (Fin D)} (hs : H ≤ (s.card : ℝ)) {X : ℝ}
    (hX : 0 ≤ X) (Rt : Fin D → ℝ) (hR0 : ∀ h, 0 ≤ Rt h) (hR : ∀ h ∈ s, X ≤ Rt h) :
    X ≤ 1 / H * ∑ h, Rt h := by
  have h1 : (s.card : ℝ) * X ≤ ∑ h ∈ s, Rt h := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hR
  have h2 : ∑ h ∈ s, Rt h ≤ ∑ h, Rt h := sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun h _ _ => hR0 h)
  have h3 : H * X ≤ (s.card : ℝ) * X := mul_le_mul_of_nonneg_right hs hX
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hH]; linarith

lemma abs_chain4 (g : Cube D → ℝ) (v0 v1 v2 v3 v4 : Cube D) :
    |g v0 - g v4| ≤ |g v0 - g v1| + |g v1 - g v2| + |g v2 - g v3| + |g v3 - g v4| := by
  have := abs_sub_le (g v0) (g v1) (g v4)
  have := abs_sub_le (g v1) (g v2) (g v4)
  have := abs_sub_le (g v2) (g v3) (g v4)
  linarith

lemma abs_chain5 (g : Cube D → ℝ) (v0 v1 v2 v3 v4 v5 : Cube D) :
    |g v0 - g v5| ≤ |g v0 - g v1| + |g v1 - g v2| + |g v2 - g v3| + |g v3 - g v4| +
      |g v4 - g v5| := by
  have := abs_sub_le (g v0) (g v1) (g v5)
  have := abs_sub_le (g v1) (g v2) (g v5)
  have := abs_sub_le (g v2) (g v3) (g v5)
  have := abs_sub_le (g v3) (g v4) (g v5)
  linarith

lemma route_term {r0 H : ℝ} (hr0 : 0 < r0) (hH : 0 < H) (hdeg : ∀ x, r0 ≤ (flagD F x).card)
    (hhelp : HelperProp F H) (x : Cube D) (i : Fin D) (α β : Option (Fin D)) :
    piR F x α * piR F (flip i x) β * |gS S (stepO α x) - gS S (stepO β (flip i x))| ≤
      cW r0 α * cW r0 β * Rgen F S H x i α β := by
  have hc : ∀ γ : Option (Fin D), 0 ≤ cW r0 γ := fun γ => by cases γ <;> simp only [cW] <;> positivity
  have hRg := Rgen_nonneg (F := F) (S := S) hH x i α β
  by_cases h0 : piR F x α = 0 ∨ piR F (flip i x) β = 0
  · rcases h0 with h0 | h0 <;> rw [h0] <;> simp only [zero_mul, mul_zero] <;>
      exact mul_nonneg (mul_nonneg (hc α) (hc β)) hRg
  push Not at h0
  have hA := stepO_mem h0.1
  have hB := stepO_mem h0.2
  have hπ : piR F x α * piR F (flip i x) β ≤ cW r0 α * cW r0 β := by
    have hle : ∀ (z : Cube D) (γ : Option (Fin D)), piR F z γ ≤ cW r0 γ := by
      intro z γ; cases γ with
      | none => exact piR_none_le z
      | some a => exact piR_some_le hr0 hdeg z a
    exact mul_le_mul (hle x α) (hle _ β) (piR_nonneg _ _) (hc α)
  have hroute : |gS S (stepO α x) - gS S (stepO β (flip i x))| ≤ Rgen F S H x i α β := by
    have h0' := fun u k => fS_nonneg (F := F) (S := S) u k
    cases α with
    | none =>
      cases β with
      | none =>
        simp only [stepO, Rgen, Rnn] at hA hB ⊢
        rw [fS_eq hA hB]
      | some b =>
        simp only [stepO, Rgen, Rnb] at hA hB ⊢
        apply avg_route hH (hhelp x [i, b] (Or.inl rfl)) (abs_nonneg _) _
          (fun h => by repeat' apply add_nonneg
                       all_goals exact h0' _ _)
        intro h hh
        obtain ⟨-, hint⟩ := mem_helpers.mp hh
        have h0m : flip h x ∈ F := hint 0 (by simp)
        have h1m : flip i (flip h x) ∈ F := hint 1 (by simp)
        have h2m : flip b (flip i (flip h x)) ∈ F := hint 2 (by simp)
        have hlast : flip h (flip b (flip i (flip h x))) = flip b (flip i x) := by
          have := flip_hint_length x [i, b] h
          exact this
        refine (abs_chain4 (gS S) x (flip h x) (flip i (flip h x)) (flip b (flip i (flip h x)))
          (flip b (flip i x))).trans (le_of_eq ?_)
        rw [fS_eq hA h0m, fS_eq h0m h1m, fS_eq h1m h2m, fS_eq h2m (by rw [hlast]; exact hB),
          hlast]
    | some a =>
      cases β with
      | none =>
        simp only [stepO, Rgen, Ran] at hA hB ⊢
        apply avg_route hH (hhelp (flip a x) [a, i] (Or.inl rfl)) (abs_nonneg _) _
          (fun h => by repeat' apply add_nonneg
                       all_goals exact h0' _ _)
        intro h hh
        obtain ⟨-, hint⟩ := mem_helpers.mp hh
        have h0m : flip h (flip a x) ∈ F := hint 0 (by simp)
        have h1m : flip a (flip h (flip a x)) ∈ F := hint 1 (by simp)
        have h2m : flip i (flip a (flip h (flip a x))) ∈ F := hint 2 (by simp)
        have hlast : flip h (flip i (flip a (flip h (flip a x)))) = flip i x := by
          have := flip_hint_length (flip a x) [a, i] h
          simp only [flipLw_cons, flipLw_nil, flip_flip] at this
          exact this
        refine (abs_chain4 (gS S) (flip a x) (flip h (flip a x)) (flip a (flip h (flip a x)))
          (flip i (flip a (flip h (flip a x)))) (flip i x)).trans (le_of_eq ?_)
        rw [fS_eq hA h0m, fS_eq h0m h1m, fS_eq h1m h2m, fS_eq h2m (by rw [hlast]; exact hB), hlast]
      | some b =>
        simp only [stepO, Rgen, Rab] at hA hB ⊢
        apply avg_route hH (hhelp (flip a x) [a, i, b] (Or.inr rfl)) (abs_nonneg _) _
          (fun h => by repeat' apply add_nonneg
                       all_goals exact h0' _ _)
        intro h hh
        obtain ⟨-, hint⟩ := mem_helpers.mp hh
        have h0m : flip h (flip a x) ∈ F := hint 0 (by simp)
        have h1m : flip a (flip h (flip a x)) ∈ F := hint 1 (by simp)
        have h2m : flip i (flip a (flip h (flip a x))) ∈ F := hint 2 (by simp)
        have h3m : flip b (flip i (flip a (flip h (flip a x)))) ∈ F := hint 3 (by simp)
        have hlast : flip h (flip b (flip i (flip a (flip h (flip a x))))) = flip b (flip i x) := by
          have := flip_hint_length (flip a x) [a, i, b] h
          simp only [flipLw_cons, flipLw_nil, flip_flip] at this
          exact this
        refine (abs_chain5 (gS S) (flip a x) (flip h (flip a x)) (flip a (flip h (flip a x)))
          (flip i (flip a (flip h (flip a x)))) (flip b (flip i (flip a (flip h (flip a x)))))
          (flip b (flip i x))).trans (le_of_eq ?_)
        rw [fS_eq hA h0m, fS_eq h0m h1m, fS_eq h1m h2m, fS_eq h2m h3m,
          fS_eq h3m (by rw [hlast]; exact hB), hlast]
  calc piR F x α * piR F (flip i x) β * |gS S (stepO α x) - gS S (stepO β (flip i x))|
      ≤ cW r0 α * cW r0 β * |gS S (stepO α x) - gS S (stepO β (flip i x))| :=
        mul_le_mul_of_nonneg_right hπ (abs_nonneg _)
    _ ≤ cW r0 α * cW r0 β * Rgen F S H x i α β :=
        mul_le_mul_of_nonneg_left hroute (mul_nonneg (hc α) (hc β))

end Ext

/-! ### Summing the routes -/

lemma sum3_eq (G : Fin D → ℝ) :
    ∑ i : Fin D, ∑ b : Fin D, ∑ h : Fin D, (G h + G i + G b + G h) = 4 * D ^ 2 * ∑ k, G k := by
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

lemma sum3_eq' (G : Fin D → ℝ) :
    ∑ i : Fin D, ∑ a : Fin D, ∑ h : Fin D, (G h + G a + G i + G h) = 4 * D ^ 2 * ∑ k, G k := by
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

lemma sum4_eq (G : Fin D → ℝ) :
    ∑ i : Fin D, ∑ a : Fin D, ∑ b : Fin D, ∑ h : Fin D, (G h + G a + G i + G b + G h) =
      5 * D ^ 3 * ∑ k, G k := by
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  ring

variable (F S : Finset (Cube D))

/-- The total reserve discrepancy (directed). -/
noncomputable def PhiS : ℝ := ∑ x, ∑ k, fS F S x k

lemma PhiS_eq : PhiS F S = ∑ k, ∑ x, fS F S x k := by unfold PhiS; rw [sum_comm]

lemma sum_Rnb (H : ℝ) :
    ∑ x, ∑ i, ∑ b, Rnb F S H x i b = 1 / H * (4 * D ^ 2 * PhiS F S) := by
  have key : ∀ i b h : Fin D, ∑ x, (fS F S x h + fS F S (flip h x) i + fS F S (flip i (flip h x)) b +
      fS F S (flip b (flip i (flip h x))) h) =
      (∑ x, fS F S x h) + (∑ x, fS F S x i) + (∑ x, fS F S x b) + (∑ x, fS F S x h) := by
    intro i b h
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    rw [show (∑ x, fS F S (flip h x) i) = ∑ x, fS F S x i from sum_flipL (fS F S) [h] i,
      show (∑ x, fS F S (flip i (flip h x)) b) = ∑ x, fS F S x b from sum_flipL (fS F S) [h, i] b,
      show (∑ x, fS F S (flip b (flip i (flip h x))) h) = ∑ x, fS F S x h from
        sum_flipL (fS F S) [h, i, b] h]
  calc ∑ x, ∑ i, ∑ b, Rnb F S H x i b = ∑ i, ∑ b, ∑ x, Rnb F S H x i b := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ b, 1 / H * ∑ h, ∑ x, (fS F S x h + fS F S (flip h x) i + fS F S (flip i (flip h x)) b +
          fS F S (flip b (flip i (flip h x))) h) := by
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro b _
        unfold Rnb; rw [← mul_sum, sum_comm]
    _ = 1 / H * (4 * D ^ 2 * PhiS F S) := by
        simp_rw [key]
        rw [PhiS_eq, ← sum3_eq (fun k => ∑ x, fS F S x k), mul_sum]
        apply sum_congr rfl; intro i _; rw [mul_sum]

lemma sum_Ran (H : ℝ) :
    ∑ x, ∑ i, ∑ a, Ran F S H x i a = 1 / H * (4 * D ^ 2 * PhiS F S) := by
  have key : ∀ i a h : Fin D, ∑ x, (fS F S (flip a x) h + fS F S (flip h (flip a x)) a +
      fS F S (flip a (flip h (flip a x))) i + fS F S (flip i (flip a (flip h (flip a x)))) h) =
      (∑ x, fS F S x h) + (∑ x, fS F S x a) + (∑ x, fS F S x i) + (∑ x, fS F S x h) := by
    intro i a h
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
    rw [show (∑ x, fS F S (flip a x) h) = ∑ x, fS F S x h from sum_flipL (fS F S) [a] h,
      show (∑ x, fS F S (flip h (flip a x)) a) = ∑ x, fS F S x a from sum_flipL (fS F S) [a, h] a,
      show (∑ x, fS F S (flip a (flip h (flip a x))) i) = ∑ x, fS F S x i from
        sum_flipL (fS F S) [a, h, a] i,
      show (∑ x, fS F S (flip i (flip a (flip h (flip a x)))) h) = ∑ x, fS F S x h from
        sum_flipL (fS F S) [a, h, a, i] h]
  calc ∑ x, ∑ i, ∑ a, Ran F S H x i a = ∑ i, ∑ a, ∑ x, Ran F S H x i a := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ i, ∑ a, 1 / H * ∑ h, ∑ x, (fS F S (flip a x) h + fS F S (flip h (flip a x)) a +
          fS F S (flip a (flip h (flip a x))) i + fS F S (flip i (flip a (flip h (flip a x)))) h) := by
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro a _
        unfold Ran; rw [← mul_sum, sum_comm]
    _ = 1 / H * (4 * D ^ 2 * PhiS F S) := by
        simp_rw [key]
        rw [PhiS_eq, ← sum3_eq' (fun k => ∑ x, fS F S x k), mul_sum]
        apply sum_congr rfl; intro i _; rw [mul_sum]

lemma sum_Rab (H : ℝ) :
    ∑ x, ∑ i, ∑ a, ∑ b, Rab F S H x i a b = 1 / H * (5 * D ^ 3 * PhiS F S) := by
  have key : ∀ i a b h : Fin D, ∑ x, (fS F S (flip a x) h + fS F S (flip h (flip a x)) a +
      fS F S (flip a (flip h (flip a x))) i + fS F S (flip i (flip a (flip h (flip a x)))) b +
      fS F S (flip b (flip i (flip a (flip h (flip a x))))) h) =
      (∑ x, fS F S x h) + (∑ x, fS F S x a) + (∑ x, fS F S x i) + (∑ x, fS F S x b) +
        (∑ x, fS F S x h) := by
    intro i a b h
    rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]
    rw [show (∑ x, fS F S (flip a x) h) = ∑ x, fS F S x h from sum_flipL (fS F S) [a] h,
      show (∑ x, fS F S (flip h (flip a x)) a) = ∑ x, fS F S x a from sum_flipL (fS F S) [a, h] a,
      show (∑ x, fS F S (flip a (flip h (flip a x))) i) = ∑ x, fS F S x i from
        sum_flipL (fS F S) [a, h, a] i,
      show (∑ x, fS F S (flip i (flip a (flip h (flip a x)))) b) = ∑ x, fS F S x b from
        sum_flipL (fS F S) [a, h, a, i] b,
      show (∑ x, fS F S (flip b (flip i (flip a (flip h (flip a x))))) h) = ∑ x, fS F S x h from
        sum_flipL (fS F S) [a, h, a, i, b] h]
  calc ∑ x, ∑ i, ∑ a, ∑ b, Rab F S H x i a b = ∑ i, ∑ a, ∑ b, ∑ x, Rab F S H x i a b := by
        rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ i, ∑ a, ∑ b, 1 / H * ∑ h, ∑ x, (fS F S (flip a x) h + fS F S (flip h (flip a x)) a +
          fS F S (flip a (flip h (flip a x))) i + fS F S (flip i (flip a (flip h (flip a x)))) b +
          fS F S (flip b (flip i (flip a (flip h (flip a x))))) h) := by
        apply sum_congr rfl; intro i _; apply sum_congr rfl; intro a _; apply sum_congr rfl
        intro b _
        unfold Rab; rw [← mul_sum, sum_comm]
    _ = 1 / H * (5 * D ^ 3 * PhiS F S) := by
        simp_rw [key]
        rw [PhiS_eq, ← sum4_eq (fun k => ∑ x, fS F S x k), mul_sum]
        apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intro a _; rw [mul_sum]

variable {F S}

/-- **The comparison of the extension's variation with the reserve
discrepancy.** -/
theorem tvar_pS_le {r0 H : ℝ} (hr0 : 0 < r0) (hH : 0 < H) (hdeg : ∀ x, r0 ≤ (flagD F x).card)
    (hhelp : HelperProp F H) :
    tvar (pS F S) ≤ (1 + 8 * D ^ 2 / (r0 * H) + 5 * D ^ 3 / (r0 ^ 2 * H)) * PhiS F S := by
  have hpos : ∀ x, x ∉ F → 0 < (flagD F x).card := fun x _ => by
    have := hdeg x; exact_mod_cast (lt_of_lt_of_le hr0 this)
  have h1 : tvar (pS F S) ≤ ∑ x, ∑ i, ∑ α, ∑ β, cW r0 α * cW r0 β * Rgen F S H x i α β := by
    unfold tvar
    apply sum_le_sum; intro x _; apply sum_le_sum; intro i _
    refine (pS_diff hpos x (flip i x)).trans ?_
    exact sum_le_sum fun α _ => sum_le_sum fun β _ => route_term hr0 hH hdeg hhelp x i α β
  have h2 : ∀ x i, ∑ α, ∑ β, cW r0 α * cW r0 β * Rgen F S H x i α β =
      Rnn F S x i + 1 / r0 * ∑ b, Rnb F S H x i b + 1 / r0 * ∑ a, Ran F S H x i a +
        (1 / r0) ^ 2 * ∑ a, ∑ b, Rab F S H x i a b := by
    intro x i
    simp only [Fintype.sum_option, cW, Rgen, one_mul, mul_one, sum_add_distrib, ← mul_sum]
    ring
  simp_rw [h2] at h1
  simp only [sum_add_distrib, ← mul_sum] at h1
  rw [sum_Rnb, sum_Ran, sum_Rab] at h1
  have h3 : ∑ x, ∑ i, Rnn F S x i = PhiS F S := rfl
  rw [h3] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp
  ring

/-- The directed reserve discrepancy is twice the reserve boundary. -/
lemma PhiS_le (hS : S ⊆ F) : PhiS F S ≤ 2 * (bdryTo S (F \ S) : ℝ) := by
  set T := F \ S
  have hpt : ∀ u k, fS F S u k ≤ (if u ∈ S ∧ flip k u ∈ T then (1 : ℝ) else 0) +
      (if flip k u ∈ S ∧ u ∈ T then (1 : ℝ) else 0) := by
    intro u k
    unfold fS gS
    by_cases hu : u ∈ S <;> by_cases hv : flip k u ∈ S <;> by_cases huF : u ∈ F <;>
      by_cases hvF : flip k u ∈ F <;> simp [hu, hv, huF, hvF, T]
  have hb : ∑ u, ∑ k, (if u ∈ S ∧ flip k u ∈ T then (1 : ℝ) else 0) = (bdryTo S T : ℝ) := by
    unfold bdryTo
    push_cast
    rw [← sum_filter_add_sum_filter_not univ (fun u => u ∈ S)]
    rw [sum_eq_zero (s := univ.filter fun u => ¬ u ∈ S) (fun u hu => by
      apply sum_eq_zero; intro k _; rw [if_neg]; exact fun h => (mem_filter.mp hu).2 h.1)]
    rw [add_zero, filter_mem_eq_inter, univ_inter]
    apply sum_congr rfl; intro u hu
    rw [natCast_card_filter]
    apply sum_congr rfl; intro k _
    simp [hu]
  have hb2 : ∑ u, ∑ k, (if flip k u ∈ S ∧ u ∈ T then (1 : ℝ) else 0) = (bdryTo S T : ℝ) := by
    rw [← hb, sum_comm, sum_comm (f := fun u k => if u ∈ S ∧ flip k u ∈ T then (1 : ℝ) else 0)]
    apply sum_congr rfl; intro k _
    rw [← sum_flip k (fun u => if u ∈ S ∧ flip k u ∈ T then (1 : ℝ) else 0)]
    simp only [flip_flip]
  unfold PhiS
  calc ∑ x, ∑ k, fS F S x k ≤ ∑ u, ∑ k, ((if u ∈ S ∧ flip k u ∈ T then (1 : ℝ) else 0) +
      (if flip k u ∈ S ∧ u ∈ T then (1 : ℝ) else 0)) :=
        sum_le_sum fun u _ => sum_le_sum fun k _ => hpt u k
    _ = 2 * (bdryTo S T : ℝ) := by
        simp only [sum_add_distrib]; rw [hb, hb2]; ring

/-! ### A good threshold -/

lemma abs_max0_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]; exact abs_max_sub_max_le_abs a b 0

/-- **A good threshold in `[1/2, 1)`.** -/
theorem good_threshold (p : Cube D → ℝ) (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∀ v, p v ≤ 1) :
    ∃ θ : ℝ, 1 / 2 ≤ θ ∧ θ < 1 ∧
      (outDeg (univ.filter fun v => θ < p v) : ℝ) ≤ 2 * tvar p := by
  classical
  set p' : Cube D → ℝ := fun v => max 0 (2 * p v - 1)
  have hp'0 : ∀ v, 0 ≤ p' v := fun v => le_max_left _ _
  have hp'1 : ∀ v, p' v ≤ 1 := fun v => max_le (by norm_num) (by linarith [hp1 v])
  let emb : Cube D × Fin D ↪ Cube D × Cube D :=
    ⟨fun e => (e.1, flip e.2 e.1), by
      intro e e' h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h1] at h2
      exact Prod.ext h1 (flip_eq_flip_iff.mp h2)⟩
  set E := (univ : Finset (Cube D × Fin D)).map emb
  set Sg := ∑ e ∈ E, |p' e.1 - p' e.2|
  have hSg : Sg ≤ 2 * tvar p := by
    simp only [Sg, E, sum_map]
    rw [Fintype.sum_prod_type]
    unfold tvar; rw [mul_sum]
    apply sum_le_sum; intro x _; rw [mul_sum]; apply sum_le_sum; intro i _
    show |max 0 (2 * p x - 1) - max 0 (2 * p (flip i x) - 1)| ≤ 2 * |p x - p (flip i x)|
    refine (abs_max0_sub_le _ _).trans (le_of_eq ?_)
    rw [show 2 * p x - 1 - (2 * p (flip i x) - 1) = 2 * (p x - p (flip i x)) by ring, abs_mul]
    norm_num
  have hSg0 : 0 ≤ Sg := sum_nonneg fun _ _ => abs_nonneg _
  set η : ℝ := (⌊Sg⌋₊ : ℝ) + 1 - Sg
  have hη : 0 < η := by have := Nat.lt_floor_add_one Sg; simp only [η]; linarith
  set M : ℕ := ⌈(E.card : ℝ) / η⌉₊ + 1
  have hM : 0 < M := Nat.succ_pos _
  obtain ⟨m, hm, hcnt⟩ := coarea_grid E p' hp'0 hp'1 hM
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hEM : (E.card : ℝ) / M < η := by
    rw [div_lt_iff₀ hMr]
    have h1 : (E.card : ℝ) / η < M := by
      have := Nat.le_ceil ((E.card : ℝ) / η)
      simp only [M]; push_cast; linarith
    rw [div_lt_iff₀ hη] at h1; linarith
  set t : ℝ := (m : ℝ) / M
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := by rw [div_lt_one hMr]; exact_mod_cast hm
  set cnt := (E.filter fun e => (t < p' e.1) ≠ (t < p' e.2)).card
  have hcnt' : (cnt : ℝ) ≤ Sg := by
    have h1 : (cnt : ℝ) < ⌊Sg⌋₊ + 1 := by simp only [η] at hEM; linarith
    have h2 : cnt ≤ ⌊Sg⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h1)
    exact (Nat.cast_le.mpr h2).trans (Nat.floor_le hSg0)
  refine ⟨(1 + t) / 2, by linarith, by linarith, ?_⟩
  set L := univ.filter fun v => (1 + t) / 2 < p v
  have hmemL : ∀ v, v ∈ L ↔ t < p' v := by
    intro v
    simp only [L, mem_filter, mem_univ, true_and, p', lt_max_iff]
    constructor
    · intro h; right; linarith
    · rintro (h | h)
      · linarith
      · linarith
  have hout : (outDeg L : ℝ) ≤ cnt := by
    rw [outDeg_eq_sum]
    have hc : (cnt : ℝ) = ∑ x, ∑ i : Fin D,
        (if (t < p' x) ≠ (t < p' (flip i x)) then (1 : ℝ) else 0) := by
      simp only [cnt, E, filter_map, card_map]
      rw [natCast_card_filter, Fintype.sum_prod_type]
      rfl
    rw [hc]
    apply sum_le_sum; intro x _
    rw [sum_filter]
    apply sum_le_sum; intro i _
    by_cases h1 : x ∈ L <;> by_cases h2 : flip i x ∈ L
    · simp only [h1, h2, not_true_eq_false, and_false, if_false]; split_ifs <;> norm_num
    · rw [if_pos ⟨h1, h2⟩, if_pos]
      rw [hmemL] at h1 h2
      simp [h1, h2]
    · simp only [h1, false_and, if_false]; split_ifs <;> norm_num
    · simp only [h1, false_and, if_false]; split_ifs <;> norm_num
  linarith

/-! ### The expansion -/

/-- **Expansion inside the reserve.** -/
theorem reserve_expansion (F : Finset (Cube D)) {r0 H : ℝ} (hr0 : 0 < r0) (hH : 0 < H)
    (hdeg : ∀ x, r0 ≤ (flagD F x).card) (hhelp : HelperProp F H) (S : Finset (Cube D))
    (hS : S ⊆ F) :
    (S.card : ℝ) * (D - logb 2 (2 * S.card * (1 + D / r0))) ≤
      4 * (1 + 8 * D ^ 2 / (r0 * H) + 5 * D ^ 3 / (r0 ^ 2 * H)) * bdryTo S (F \ S) := by
  set Λ := 1 + 8 * D ^ 2 / (r0 * H) + 5 * D ^ 3 / (r0 ^ 2 * H)
  have hΛ : 0 ≤ Λ := by positivity
  have hpos : ∀ x, x ∉ F → 0 < (flagD F x).card := fun x _ => by
    have := hdeg x; exact_mod_cast (lt_of_lt_of_le hr0 this)
  have htv := tvar_pS_le (S := S) hr0 hH hdeg hhelp
  have hPhi := PhiS_le hS
  have hbd0 : (0 : ℝ) ≤ bdryTo S (F \ S) := Nat.cast_nonneg _
  obtain ⟨θ, hθ1, hθ2, hθ⟩ := good_threshold (pS F S) pS_nonneg (pS_le_one hpos)
  set L := univ.filter fun v => θ < pS F S v
  have hout : (outDeg L : ℝ) ≤ 4 * Λ * bdryTo S (F \ S) := by
    have : tvar (pS F S) ≤ Λ * (2 * bdryTo S (F \ S)) :=
      htv.trans (mul_le_mul_of_nonneg_left hPhi hΛ)
    linarith
  have hSL : S ⊆ L := fun x hx => by
    simp only [L, mem_filter, mem_univ, true_and, pS_eq_one hS hx]; exact hθ2
  have hLc : (L.card : ℝ) ≤ 2 * S.card * (1 + D / r0) := by
    have hm := mass_le (S := S) hr0 hdeg
    have h1 : θ * L.card ≤ ∑ x, pS F S x := by
      calc θ * L.card = ∑ x ∈ L, θ := by rw [sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ L, pS F S x := sum_le_sum fun x hx => (mem_filter.mp hx).2.le
        _ ≤ ∑ x, pS F S x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            (fun x _ _ => pS_nonneg x)
    have h2 : (1 / 2 : ℝ) * L.card ≤ θ * L.card :=
      mul_le_mul_of_nonneg_right hθ1 (Nat.cast_nonneg _)
    linarith
  have hedge := outDeg_ge L
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · rw [hS0]; simp only [card_empty, Nat.cast_zero, zero_mul]; positivity
  set X := (D : ℝ) - logb 2 (2 * S.card * (1 + D / r0))
  by_cases hX : X ≤ 0
  · have : (S.card : ℝ) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hX
    have : 0 ≤ 4 * Λ * (bdryTo S (F \ S) : ℝ) := by positivity
    linarith
  push Not at hX
  have hSc : (S.card : ℝ) ≤ L.card := by exact_mod_cast card_le_card hSL
  have hS1 : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
  have hlog : logb 2 L.card ≤ logb 2 (2 * S.card * (1 + D / r0)) :=
    logb_le_logb_of_le (by norm_num) (by linarith) hLc
  calc (S.card : ℝ) * X ≤ L.card * X := mul_le_mul_of_nonneg_right hSc hX.le
    _ ≤ L.card * (D - logb 2 L.card) :=
        mul_le_mul_of_nonneg_left (by simp only [X]; linarith) (Nat.cast_nonneg _)
    _ ≤ outDeg L := hedge
    _ ≤ _ := hout

end X1362
