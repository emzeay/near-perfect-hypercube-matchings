import X1362.Entropy4

/-!
# Net weight of a set of labels

`X1362-proof.md` l. 1976–2035. Physical labels carry tags through `tag`,
with at most two labels per tag. For a nonempty set `Z` of labels its law
`setLaw Z` is the uniform law of the tags of `Z`; its entropy lies within one
of `log₂ |Z|` (`ent_setLaw`). With a common predictor `ν` dominating the law
(`setLaw Z ≤ m ν`), the net weight of `Z` on its active incidences satisfies
`|J_Z - |Z| (d - log₂ |Z|)| ≤ |Z| + 32 √2 |Z| d^{3/4} (log m)^{1/4} + missing`
(**`set_net`**), where `missing` counts the inactive incidences at `Z`.
-/

namespace X1362

open Finset Real

variable {d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
/-- The uniform law of the tags of `Z`. -/
noncomputable def setLaw (tag : α → Cube d) (Z : Finset α) (t : Cube d) : ℝ :=
  ((Z.filter fun z => tag z = t).card : ℝ) / Z.card

open Classical in
lemma sum_over_tags (tag : α → Cube d) (Z : Finset α) (F : Cube d → ℝ) :
    ∑ z ∈ Z, F (tag z) = ∑ t, ((Z.filter fun z => tag z = t).card : ℝ) * F t := by
  rw [← sum_fiberwise Z tag (fun z => F (tag z))]
  apply sum_congr rfl; intro t _
  rw [sum_congr rfl (fun z hz => by rw [(mem_filter.mp hz).2]), sum_const, nsmul_eq_mul]

open Classical in
lemma setLaw_isLaw (tag : α → Cube d) {Z : Finset α} (hZ : Z.Nonempty) : IsLaw (setLaw tag Z) := by
  have hn : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  refine ⟨fun t => by unfold setLaw; positivity, ?_⟩
  unfold setLaw
  rw [← sum_div, div_eq_one_iff_eq hn.ne']
  have := sum_over_tags tag Z (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  rw [← this]

open Classical in
/-- `log₂ |Z| - 1 ≤ H(setLaw Z) ≤ log₂ |Z|` when every tag has at most two labels. -/
theorem ent_setLaw (tag : α → Cube d) (hmult : ∀ t, (univ.filter fun z => tag z = t).card ≤ 2)
    {Z : Finset α} (hZ : Z.Nonempty) :
    logb 2 Z.card - 1 ≤ ent (setLaw tag Z) ∧ ent (setLaw tag Z) ≤ logb 2 Z.card := by
  set n : ℝ := (Z.card : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast hZ.card_pos
  set c : Cube d → ℝ := fun t => ((Z.filter fun z => tag z = t).card : ℝ)
  have hc2 : ∀ t, c t ≤ 2 := by
    intro t; simp only [c]
    have := card_le_card (filter_subset_filter (fun z => tag z = t) (subset_univ Z))
    exact_mod_cast this.trans (hmult t)
  have hc0 : ∀ t, 0 ≤ c t := fun t => by positivity
  have hsum : ∑ t, c t = n := by
    have := sum_over_tags tag Z (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    rw [← this]
  -- `ent = log₂ n - Σ (c/n) log₂ c`
  have hterm : ∀ t, negMulLog (setLaw tag Z t) / log 2 =
      c t / n * (log n / log 2) - c t / n * (log (c t) / log 2) := by
    intro t
    unfold setLaw
    change negMulLog (c t / n) / log 2 = _
    rcases (hc0 t).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [negMulLog, log_div h.ne' hn.ne']; ring
  have hent : ent (setLaw tag Z) = logb 2 n - ∑ t, c t / n * (log (c t) / log 2) := by
    unfold ent
    rw [sum_congr rfl fun t _ => hterm t, sum_sub_distrib, ← sum_mul, ← sum_div, hsum,
      div_self hn.ne', one_mul, logb]
  have hlog : ∀ t, 0 ≤ c t / n * (log (c t) / log 2) ∧ c t / n * (log (c t) / log 2) ≤ c t / n := by
    intro t
    have hl2 : 0 < log 2 := log_pos (by norm_num)
    rcases (hc0 t).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 : 1 ≤ c t := by
        have : (0 : ℝ) < c t := h
        simp only [c] at this ⊢
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne')
      have hl0 : 0 ≤ log (c t) := log_nonneg h1
      have hl1 : log (c t) ≤ log 2 := log_le_log h (hc2 t)
      constructor
      · positivity
      · have : log (c t) / log 2 ≤ 1 := by rw [div_le_one hl2]; exact hl1
        calc c t / n * (log (c t) / log 2) ≤ c t / n * 1 :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = c t / n := mul_one _
  have hS1 : ∑ t, c t / n * (log (c t) / log 2) ≤ 1 := by
    calc _ ≤ ∑ t, c t / n := sum_le_sum fun t _ => (hlog t).2
      _ = 1 := by rw [← sum_div, hsum, div_self hn.ne']
  have hS0 : 0 ≤ ∑ t, c t / n * (log (c t) / log 2) := sum_nonneg fun t _ => (hlog t).1
  rw [hent]; constructor <;> linarith

/-- The full net weight of a set. -/
noncomputable def fullNet (ν : Cube d → ℝ) (tag : α → Cube d) (Z : Finset α) : ℝ :=
  ∑ z ∈ Z, ∑ i : Fin d, netW ν i (tag z)

/-- The net weight on the active incidences. -/
noncomputable def actNet (ν : Cube d → ℝ) (tag : α → Cube d) (act : α → Finset (Fin d)) (Z : Finset α) : ℝ :=
  ∑ z ∈ Z, ∑ i ∈ act z, netW ν i (tag z)

lemma abs_netW_sub {μ ν : Cube d → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ x, 0 ≤ ν x) (i : Fin d) (x : Cube d) :
    |netW ν i x - netW μ i x| ≤ 32 * √|pred μ i x - pred ν i x| := by
  unfold netW
  have h1 := wt_holder (pred_nonneg hν i x) (pred_le_one hν i x) (pred_nonneg hμ i x) (pred_le_one hμ i x) (x i)
  have h2 := wt_holder (pred_nonneg hν i x) (pred_le_one hν i x) (pred_nonneg hμ i x) (pred_le_one hμ i x) (!x i)
  rw [abs_sub_comm (pred ν i x)] at h1 h2
  calc |wt (pred ν i x) (x i) - wt (pred ν i x) (!x i) - (wt (pred μ i x) (x i) - wt (pred μ i x) (!x i))|
      = |(wt (pred ν i x) (x i) - wt (pred μ i x) (x i)) - (wt (pred ν i x) (!x i) - wt (pred μ i x) (!x i))| := by
        ring_nf
    _ ≤ |wt (pred ν i x) (x i) - wt (pred μ i x) (x i)| + |wt (pred ν i x) (!x i) - wt (pred μ i x) (!x i)| :=
        abs_sub _ _
    _ ≤ 32 * √|pred μ i x - pred ν i x| := by linarith

open Classical in
/-- **The net weight of a set.** -/
theorem set_net (tag : α → Cube d) (hmult : ∀ t, (univ.filter fun z => tag z = t).card ≤ 2)
    {Z : Finset α} (hZ : Z.Nonempty) {ν : Cube d → ℝ} (hν : IsLaw ν) {m : ℝ} (hm : 1 ≤ m)
    (hle : ∀ t, setLaw tag Z t ≤ m * ν t) (act : α → Finset (Fin d)) :
    |actNet ν tag act Z - Z.card * (d - logb 2 Z.card)| ≤
      Z.card + 32 * √2 * Z.card * (√d * √(√d * √(log m))) +
        ∑ z ∈ Z, ((univ : Finset (Fin d)) \ act z).card := by
  set μ := setLaw tag Z
  have hμ := setLaw_isLaw tag hZ
  set n : ℝ := (Z.card : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast hZ.card_pos
  -- own law
  have hown : fullNet μ tag Z = n * (d - ent μ) := by
    unfold fullNet
    rw [sum_over_tags tag Z (fun t => ∑ i : Fin d, netW μ i t), ← own_net hμ, mul_sum]
    apply sum_congr rfl; intro t _
    simp only [μ, setLaw]; field_simp; rfl
  -- change of predictor
  have hcmp : |fullNet ν tag Z - fullNet μ tag Z| ≤ 32 * √2 * n * (√d * √(√d * √(log m))) := by
    unfold fullNet
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ z ∈ Z, |∑ i : Fin d, netW ν i (tag z) - ∑ i : Fin d, netW μ i (tag z)| ≤
        32 * ∑ i : Fin d, √|pred μ i (tag z) - pred ν i (tag z)| := by
      intro z _
      rw [← sum_sub_distrib, mul_sum]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_netW_sub hμ.nonneg hν.nonneg i _)
    refine (sum_le_sum h1).trans ?_
    rw [← mul_sum, sum_over_tags tag Z (fun t => ∑ i : Fin d, √|pred μ i t - pred ν i t|)]
    have hpc := pred_compare hμ hν hm hle
    have e : ∑ t, ((Z.filter fun z => tag z = t).card : ℝ) * ∑ i : Fin d, √|pred μ i t - pred ν i t| =
        n * ∑ t, μ t * ∑ i : Fin d, √|pred μ i t - pred ν i t| := by
      rw [mul_sum]; apply sum_congr rfl; intro t _
      simp only [μ, setLaw]; field_simp; rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left hpc hn.le
    nlinarith
  -- missing incidences
  have hmiss : |actNet ν tag act Z - fullNet ν tag Z| ≤ ∑ z ∈ Z, ((univ : Finset (Fin d)) \ act z).card := by
    unfold actNet fullNet
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    push_cast
    apply sum_le_sum; intro z _
    rw [← sum_sdiff (subset_univ (act z))]
    rw [show ∑ i ∈ act z, netW ν i (tag z) - (∑ i ∈ univ \ act z, netW ν i (tag z) +
      ∑ i ∈ act z, netW ν i (tag z)) = -∑ i ∈ univ \ act z, netW ν i (tag z) by ring, abs_neg]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ i ∈ univ \ act z, (1 : ℝ) := sum_le_sum fun i _ => abs_netW_le hν.nonneg i _
      _ = _ := by simp
  have hent := ent_setLaw tag hmult hZ
  have h4 : |n * (d - ent μ) - n * (d - logb 2 n)| ≤ n := by
    rw [← mul_sub, abs_mul, abs_of_pos hn]
    have : |d - ent μ - (d - logb 2 n)| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hent.1, hent.2]
    nlinarith
  rw [← hown] at h4
  calc |actNet ν tag act Z - n * (d - logb 2 n)|
      ≤ |actNet ν tag act Z - fullNet ν tag Z| + |fullNet ν tag Z - fullNet μ tag Z| +
          |fullNet μ tag Z - n * (d - logb 2 n)| := by
        have := abs_sub_le (actNet ν tag act Z) (fullNet ν tag Z) (n * (d - logb 2 n))
        have := abs_sub_le (fullNet ν tag Z) (fullNet μ tag Z) (n * (d - logb 2 n))
        linarith
    _ ≤ _ := by linarith

end X1362
