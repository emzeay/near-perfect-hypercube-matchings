import X1362.T14Select

/-!
# The erased-host degree witness (physical form)

`X1362-proof.md` l. 2179–2194 and the survivor section l. 2899–2912. A
witness consists of a diffuse layer `f` on the active transverse edges
(oriented even to odd) with weights in `[β/d, (4+β)/d]`, and a preparatory
layer `p` on free physical edges, with `deg_f + deg_p = 1 + 1_H`, `deg_p = 1`
at holes and `≤ 1 - β` at covered labels, and covered-to-covered preparatory
edges going strictly down a potential `π` (**`PWit`**). The exact network flow
of `t14_network` restores to such a witness (`f = β/d + g_DD`, `p = g_PP`;
**`pwit_of_flow`**), giving **`theorem14`**.
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

/-- Active transverse arcs, even to odd. -/
def TArc (x y : Lab d) : Prop := C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ ∃ i, y = flipL (some i) x

/-- Free physical arcs, even to odd. -/
def PArc (x y : Lab d) : Prop := C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ (labG d).Adj x y ∧ ¬ C.M.Adj x y

open Classical in
/-- **An erased-host degree witness.** -/
structure PWit (β : ℝ) (pp : Lab d → ℝ) where
  f : Lab d → Lab d → ℝ
  p : Lab d → Lab d → ℝ
  f_supp : ∀ x y, f x y ≠ 0 → C.TArc x y
  f_lo : ∀ x y, C.TArc x y → β / d ≤ f x y
  f_hi : ∀ x y, C.TArc x y → f x y ≤ (4 + β) / d
  p_nonneg : ∀ x y, 0 ≤ p x y
  p_supp : ∀ x y, p x y ≠ 0 → C.PArc x y
  deg0 : ∀ x, C.Act x → lpar x = 0 → ∑ y, f x y + ∑ y, p x y = 1 + if C.Hole x then 1 else 0
  deg1 : ∀ y, C.Act y → lpar y = 1 → ∑ x, f x y + ∑ x, p x y = 1 + if C.Hole y then 1 else 0
  phole0 : ∀ x, C.Hole x → lpar x = 0 → ∑ y, p x y = 1
  phole1 : ∀ y, C.Hole y → lpar y = 1 → ∑ x, p x y = 1
  pcov0 : ∀ x, C.Act x → C.Cov x → lpar x = 0 → ∑ y, p x y ≤ 1 - β
  pcov1 : ∀ y, C.Act y → C.Cov y → lpar y = 1 → ∑ x, p x y ≤ 1 - β
  order : ∀ x y, 0 < p x y → C.Cov x → C.Cov y → pp y < pp x

section flow

variable {C} {β : ℝ} {pc : Lab d → Lab d → ℝ} {G : Lab d × Bool → Lab d × Bool → ℝ}

lemma g_zero (hG : G ∈ fbox (C.ncap β pc)) {u w : Lab d × Bool} (h : C.ncap β pc u w = 0) : G u w = 0 :=
  le_antisymm ((hG u w).2.trans h.le) (hG u w).1

lemma lpar_one_of_tnbr {x y : Lab d} (h0 : lpar x = 0) {i : Fin d} (h : y = flipL (some i) x) : lpar y = 1 := by
  rw [h, lpar_flipL, h0]; rfl

lemma lpar_one_of_adj' {x y : Lab d} (h0 : lpar x = 0) (h : (labG d).Adj x y) : lpar y = 1 := by
  rw [lpar_adj h, h0]; rfl

lemma one_ne_zero' : (1 : ZMod 2) ≠ 0 := by decide

open Classical in
lemma divD0 (hG : G ∈ fbox (C.ncap β pc)) {x : Lab d} (h0 : lpar x = 0) :
    divg G (x, false) = ∑ y, G (x, false) (y, false) + G (x, false) (x, true) := by
  unfold divg
  rw [sum_node, sum_node]
  have h1 : ∑ v, G (x, false) (v, true) = G (x, false) (x, true) := by
    refine sum_eq_single x (fun v _ hv => g_zero hG ?_) (by simp)
    simp only [ncap]; rw [if_neg]; rintro ⟨h, -⟩; exact hv h
  have h2 : ∑ v, G (v, false) (x, false) = 0 := by
    refine sum_eq_zero fun v _ => g_zero hG ?_
    simp only [ncap]; rw [if_neg]; rintro ⟨-, -, hv0, i, hi⟩
    rw [lpar_one_of_tnbr hv0 hi] at h0; exact one_ne_zero' h0
  have h3 : ∑ v, G (v, true) (x, false) = 0 := by
    refine sum_eq_zero fun v _ => g_zero hG ?_
    simp only [ncap]; rw [if_neg]; rintro ⟨hxv, -, -, hv1⟩
    rw [hxv] at h0; rw [h0] at hv1; exact one_ne_zero' hv1.symm
  rw [h1, h2, h3]; ring

open Classical in
lemma divP0 (hG : G ∈ fbox (C.ncap β pc)) {x : Lab d} (h0 : lpar x = 0) :
    divg G (x, true) = ∑ y, G (x, true) (y, true) - G (x, false) (x, true) := by
  unfold divg
  rw [sum_node, sum_node]
  have h1 : ∑ v, G (x, true) (v, false) = 0 := by
    refine sum_eq_zero fun v _ => g_zero hG ?_
    simp only [ncap]; rw [if_neg]; rintro ⟨-, -, -, h1⟩
    rw [h0] at h1; exact one_ne_zero' h1.symm
  have h2 : ∑ v, G (v, false) (x, true) = G (x, false) (x, true) := by
    refine sum_eq_single x (fun v _ hv => g_zero hG ?_) (by simp)
    simp only [ncap]; rw [if_neg]; rintro ⟨h, -⟩; exact hv h.symm
  have h3 : ∑ v, G (v, true) (x, true) = 0 := by
    refine sum_eq_zero fun v _ => g_zero hG ?_
    simp only [ncap]; rw [if_neg]; rintro ⟨-, -, hv0, hadj, -⟩
    rw [lpar_one_of_adj' hv0 hadj] at h0; exact one_ne_zero' h0
  rw [h1, h2, h3]; ring

open Classical in
lemma divD1 (hG : G ∈ fbox (C.ncap β pc)) {y : Lab d} (h1 : lpar y = 1) :
    divg G (y, false) = -(∑ x, G (x, false) (y, false) + G (y, true) (y, false)) := by
  unfold divg
  rw [sum_node, sum_node]
  have e1 : ∑ v, G (y, false) (v, false) = 0 := by
    refine sum_eq_zero fun v _ => g_zero hG ?_
    simp only [ncap]; rw [if_neg]; rintro ⟨-, -, h0, -⟩
    rw [h0] at h1; exact one_ne_zero' h1.symm
  have e2 : ∑ v, G (y, false) (v, true) = 0 := by
    refine sum_eq_zero fun v _ => g_zero hG ?_
    simp only [ncap]; rw [if_neg]; rintro ⟨-, -, -, h0⟩
    rw [h0] at h1; exact one_ne_zero' h1.symm
  have e3 : ∑ v, G (v, true) (y, false) = G (y, true) (y, false) := by
    refine sum_eq_single y (fun v _ hv => g_zero hG ?_) (by simp)
    simp only [ncap]; rw [if_neg]; rintro ⟨h, -⟩; exact hv h.symm
  rw [e1, e2, e3]; ring

open Classical in
lemma divP1 (hG : G ∈ fbox (C.ncap β pc)) {y : Lab d} (h1 : lpar y = 1) :
    divg G (y, true) = G (y, true) (y, false) - ∑ x, G (x, true) (y, true) := by
  unfold divg
  rw [sum_node, sum_node]
  have e1 : ∑ v, G (y, true) (v, false) = G (y, true) (y, false) := by
    refine sum_eq_single y (fun v _ hv => g_zero hG ?_) (by simp)
    simp only [ncap]; rw [if_neg]; rintro ⟨h, -⟩; exact hv h
  have e2 : ∑ v, G (y, true) (v, true) = 0 := by
    refine sum_eq_zero fun v _ => g_zero hG ?_
    simp only [ncap]; rw [if_neg]; rintro ⟨-, -, h0, -⟩
    rw [h0] at h1; exact one_ne_zero' h1.symm
  have e3 : ∑ v, G (v, false) (y, true) = 0 := by
    refine sum_eq_zero fun v _ => g_zero hG ?_
    simp only [ncap]; rw [if_neg]; rintro ⟨hyv, -, -, h0⟩
    rw [← hyv] at h0; rw [h0] at h1; exact one_ne_zero' h1.symm
  rw [e1, e2, e3]; ring

end flow

open Classical in
/-- The number of active transverse neighbours. -/
lemma card_act_tnbr (v : Lab d) (c : ℝ) :
    ∑ i : Fin d, (if C.Act (flipL (some i) v) then c else 0) = c * (d - C.rho v) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
    (fun i => C.Act (flipL (some i) v))
  rw [card_univ, Fintype.card_fin] at h
  have hr : (univ.filter fun i : Fin d => ¬ C.Act (flipL (some i) v)).card = C.rho v := by
    unfold rho; congr 1; ext i; simp [Act]
  rw [hr] at h
  have : ((univ.filter fun i : Fin d => C.Act (flipL (some i) v)).card : ℝ) = d - C.rho v := by
    have : ((univ.filter fun i : Fin d => C.Act (flipL (some i) v)).card : ℝ) + C.rho v = d := by
      exact_mod_cast h
    linarith
  rw [this]; ring

open Classical in
lemma sum_TArc0 {x : Lab d} (hx : C.Act x) (h0 : lpar x = 0) (φ : Lab d → ℝ) :
    ∑ y, (if C.TArc x y then φ y else 0) = ∑ i : Fin d, (if C.Act (flipL (some i) x) then φ (flipL (some i) x) else 0) := by
  rw [← sum_tnbr x (fun y => if C.Act y then φ y else 0)]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : ∃ i, y = flipL (some i) x
  · rw [if_pos h]
    by_cases ha : C.Act y
    · rw [if_pos ⟨hx, ha, h0, h⟩, if_pos ha]
    · rw [if_neg (fun h' => ha h'.2.1), if_neg ha]
  · rw [if_neg h, if_neg (fun h' => h h'.2.2.2)]

open Classical in
lemma sum_TArc1 {y : Lab d} (hy : C.Act y) (h1 : lpar y = 1) (φ : Lab d → ℝ) :
    ∑ x, (if C.TArc x y then φ x else 0) = ∑ i : Fin d, (if C.Act (flipL (some i) y) then φ (flipL (some i) y) else 0) := by
  rw [← sum_tnbr y (fun x => if C.Act x then φ x else 0)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : ∃ i, x = flipL (some i) y
  · rw [if_pos h]
    obtain ⟨i, hi⟩ := h
    by_cases ha : C.Act x
    · have hx0 : lpar x = 0 := by
        rw [hi, lpar_flipL, h1]; decide
      rw [if_pos ⟨ha, hy, hx0, i, by rw [hi, flipL_flipL]⟩, if_pos ha]
    · rw [if_neg (fun h' => ha h'.1), if_neg ha]
  · rw [if_neg h, if_neg]
    rintro ⟨-, -, -, i, hi⟩
    exact h ⟨i, by rw [hi, flipL_flipL]⟩

lemma rho_le' (v : Lab d) : (C.rho v : ℝ) ≤ d := C.rho_le v

open Classical in
/-- **The witness from an exact network flow.** -/
theorem pwit_of_flow {β Cp : ℝ} (hd : 0 < d) (hβ1 : β ≤ 1) (pp : Lab d → ℝ) (G : Lab d × Bool → Lab d × Bool → ℝ)
    (hG : G ∈ fbox (C.ncap β (C.pcR Cp (fun a b => decide (pp b < pp a)))))
    (hdiv : ∀ n, divg G n = C.ndem β n) : Nonempty (C.PWit β pp) := by
  set f : Lab d → Lab d → ℝ := fun x y => if C.TArc x y then β / d + G (x, false) (y, false) else 0 with hf
  set p : Lab d → Lab d → ℝ := fun x y => G (x, true) (y, true) with hp
  have hG0 : ∀ u w, 0 ≤ G u w := fun u w => (hG u w).1
  have hDD : ∀ x y, ¬ C.TArc x y → G (x, false) (y, false) = 0 := fun x y h =>
    g_zero hG (by simp only [ncap]; exact if_neg h)
  have hPP : ∀ x y, ¬ C.PArc x y → G (x, true) (y, true) = 0 := fun x y h =>
    g_zero hG (by simp only [ncap]; exact if_neg h)
  -- the diffuse degrees
  have hsumG0 : ∀ x, ∑ y, (if C.TArc x y then G (x, false) (y, false) else 0) = ∑ y, G (x, false) (y, false) :=
    fun x => sum_congr rfl fun y _ => by
      by_cases h : C.TArc x y
      · rw [if_pos h]
      · rw [if_neg h, hDD x y h]
  have hsumG1 : ∀ y, ∑ x, (if C.TArc x y then G (x, false) (y, false) else 0) = ∑ x, G (x, false) (y, false) :=
    fun y => sum_congr rfl fun x _ => by
      by_cases h : C.TArc x y
      · rw [if_pos h]
      · rw [if_neg h, hDD x y h]
  have hdf0 : ∀ x, C.Act x → lpar x = 0 → ∑ y, f x y = β / d * (d - C.rho x) + ∑ y, G (x, false) (y, false) := by
    intro x hx h0
    have : ∑ y, f x y = ∑ y, (if C.TArc x y then β / d else 0) +
        ∑ y, (if C.TArc x y then G (x, false) (y, false) else 0) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun y _ => ?_
      simp only [hf]; split_ifs <;> ring
    rw [this, hsumG0, C.sum_TArc0 hx h0, C.card_act_tnbr]
  have hdf1 : ∀ y, C.Act y → lpar y = 1 → ∑ x, f x y = β / d * (d - C.rho y) + ∑ x, G (x, false) (y, false) := by
    intro y hy h1
    have : ∑ x, f x y = ∑ x, (if C.TArc x y then β / d else 0) +
        ∑ x, (if C.TArc x y then G (x, false) (y, false) else 0) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun x _ => ?_
      simp only [hf]; split_ifs <;> ring
    rw [this, hsumG1, C.sum_TArc1 hy h1, C.card_act_tnbr]
  have hd0 : ∀ v, β / d * (d - C.rho v) = β - β * C.rho v / d := by
    intro v
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  -- node equations
  have nD0 : ∀ x, C.Act x → lpar x = 0 → ∑ y, G (x, false) (y, false) + G (x, false) (x, true) =
      1 - β + β * C.rho x / d := by
    intro x hx h0
    have := hdiv (x, false); rw [divD0 hG h0] at this; rw [this]
    simp only [ndem, sig, if_pos hx, if_pos h0]; ring
  have nP0 : ∀ x, lpar x = 0 → ∑ y, G (x, true) (y, true) - G (x, false) (x, true) =
      if C.Hole x then 1 else 0 := by
    intro x h0
    have := hdiv (x, true); rw [divP0 hG h0] at this; rw [this]
    simp only [ndem, sig, h0, if_true]
    first | done | (split_ifs <;> simp)
  have nD1 : ∀ y, C.Act y → lpar y = 1 → ∑ x, G (x, false) (y, false) + G (y, true) (y, false) =
      1 - β + β * C.rho y / d := by
    intro y hy h1
    have := hdiv (y, false); rw [divD1 hG h1] at this
    simp only [ndem, sig, if_pos hy, h1, show ¬ (1 : ZMod 2) = 0 from one_ne_zero', if_false] at this
    linarith
  have nP1 : ∀ y, lpar y = 1 → G (y, true) (y, false) - ∑ x, G (x, true) (y, true) =
      -(if C.Hole y then 1 else 0) := by
    intro y h1
    have := hdiv (y, true); rw [divP1 hG h1] at this; rw [this]
    simp only [ndem, sig, h1, show ¬ (1 : ZMod 2) = 0 from one_ne_zero', if_false]
    split_ifs <;> ring
  -- the links vanish at holes
  have hL0 : ∀ x, ¬ C.Cov x → G (x, false) (x, true) = 0 := fun x h =>
    g_zero hG (by simp only [ncap]; rw [if_neg]; rintro ⟨-, -, hc, -⟩; exact h hc)
  have hL1 : ∀ y, ¬ C.Cov y → G (y, true) (y, false) = 0 := fun y h =>
    g_zero hG (by simp only [ncap]; rw [if_neg]; rintro ⟨-, -, hc, -⟩; exact h hc)
  have hLc0 : ∀ x, G (x, false) (x, true) ≤ 1 - β := fun x => (hG _ _).2.trans (by
    simp only [ncap]; split_ifs <;> linarith)
  have hLc1 : ∀ y, G (y, true) (y, false) ≤ 1 - β := fun y => (hG _ _).2.trans (by
    simp only [ncap]; split_ifs <;> linarith)
  refine ⟨⟨f, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x y h; by_contra h'; exact h (by simp only [hf]; rw [if_neg h'])
  · intro x y h; simp only [hf]; rw [if_pos h]; linarith [hG0 (x, false) (y, false)]
  · intro x y h; simp only [hf]; rw [if_pos h]
    have := (hG (x, false) (y, false)).2
    simp only [ncap] at this; rw [if_pos (show C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ ∃ i, y = flipL (some i) x from h)] at this
    have e : (4 + β) / d = β / d + 4 / d := by ring
    rw [e]; linarith
  · intro x y; exact hG0 _ _
  · intro x y h; by_contra h'; exact h (hPP x y h')
  · intro x hx h0
    rw [hdf0 x hx h0, hd0]
    have := nD0 x hx h0; have := nP0 x h0
    simp only [hp]; linarith
  · intro y hy h1
    rw [hdf1 y hy h1, hd0]
    have := nD1 y hy h1; have := nP1 y h1
    simp only [hp]; linarith
  · intro x hh h0
    have := nP0 x h0; rw [if_pos hh, hL0 x hh.2] at this
    simp only [hp]; linarith
  · intro y hh h1
    have := nP1 y h1; rw [if_pos hh, hL1 y hh.2] at this
    simp only [hp]; linarith
  · intro x hx hc h0
    have := nP0 x h0; rw [if_neg (fun h => h.2 hc)] at this
    simp only [hp]; linarith [hLc0 x]
  · intro y hy hc h1
    have := nP1 y h1; rw [if_neg (fun h => h.2 hc)] at this
    simp only [hp]; linarith [hLc1 y]
  · intro x y hpos hx hy
    have hc := (hG (x, true) (y, true)).2
    simp only [ncap] at hc
    split_ifs at hc with h
    · simp only [pcR] at hc
      split_ifs at hc with h2
      · rcases h2 with h2 | h2 | h2
        · exact absurd hx h2.2
        · exact absurd hy h2.2
        · simpa using h2
      · simp only [hp] at hpos; linarith
    · simp only [hp] at hpos; linarith

open Classical in
/-- **Theorem 14** (erased-host degree witness). -/
theorem theorem14 (hB : BrouwerFixedPoint) {θ β D : ℝ}
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hRA : 2000 * d * R0 d + 200 * d ≤ D ^ 2) (hRB : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka) (hlogK : logb 2 (64 * d * ka) ≤ d - D / 2) :
    ∃ pp : Lab d → ℝ, (∀ v, C.Act v → C.Cov v → C.Act (C.mate v) → pp (C.mate v) = pp v) ∧
      Nonempty (C.PWit β pp) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hsq : (D / d) ^ 2 ≤ 1 := pow_le_one₀ (div_pos hD0 hdr).le ((div_le_one hdr).mpr hDd)
  obtain ⟨pp, hpp, G, hG, hdiv⟩ := C.t14_network hB (Cp := 2 * Fintype.card (Lab d)) le_rfl hd hθ0 hβ0 hD0 hDd
    hθl hθs hβs hRA hRB ka hka hka0 hka1 hr hlogK
  exact ⟨pp, hpp, C.pwit_of_flow hd (by linarith) pp G hG hdiv⟩

end ErasedChart

end X1362
