import X1362.T14Glue
import X1362.T14Price

/-!
# A threshold cut above the median is paid (Theorem 14, step 7, first half)

`X1362-proof.md` l. 2196–2199, 2383–2387. Let `Q = {ξ > t}` with `t` above
the median level `t₀` (at most `2^d` diffuse nodes above `t`) and outside
the trim intervals. If an outgoing preparatory arc of its normalization is
full, its capacity `C_p` pays the whole demand. Otherwise the normalization
is a `NormCut` (`normCut_of_threshold`), its deficit is at most the reduced
deficit (`norm_deficit_le`), and that is not positive (`posDeficit_false`).
So the deficit of `Q` is at most zero (**`thr_paid`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

/-- The deficit of a node cut. -/
noncomputable def cdef (β : ℝ) (pc : Lab d → Lab d → ℝ) (Q : Finset (Lab d × Bool)) : ℝ :=
  ∑ n ∈ Q, C.ndem β n - ∑ u ∈ Q, ∑ w ∈ Qᶜ, C.ncap β pc u w

lemma pcap_nonneg (ξ : Lab d × Bool → ℝ) {t₀ Cp κ : ℝ} (hCp : 0 ≤ Cp) (hκ : 0 < κ) (x y : Lab d) :
    0 ≤ C.pcap ξ t₀ Cp κ x y := by
  unfold pcap; split_ifs
  · exact hCp
  · exact mul_nonneg hCp (le_min zero_le_one (div_nonneg (le_max_right _ _) hκ.le))

lemma rho_le (v : Lab d) : (C.rho v : ℝ) ≤ d := by
  unfold rho
  have := card_filter_le (univ : Finset (Fin d)) fun i => flip i v.2 ∈ C.Om
  rw [card_univ, Fintype.card_fin] at this
  exact_mod_cast this

open Classical in
/-- The demand of any cut is at most twice the number of labels. -/
lemma dem_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hd : 0 < d) (Q : Finset (Lab d × Bool)) :
    ∑ n ∈ Q, C.ndem β n ≤ 2 * Fintype.card (Lab d) := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  rw [cut_dem]
  have h1 : ∀ x : Lab d, (0 : ℝ) ≤ 1 - β + β * C.rho x / d := fun x => by
    have : 0 ≤ β * C.rho x / d := by positivity
    linarith
  have h2 : ∀ x : Lab d, 1 - β + β * C.rho x / d ≤ 1 := fun x => by
    have : β * C.rho x / d ≤ β := by
      rw [div_le_iff₀ hdr]; exact mul_le_mul_of_nonneg_left (C.rho_le x) hβ0
    linarith
  have s1 : ∑ x ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ (v, false) ∈ Q),
      (1 - β + β * C.rho x / d) ≤ Fintype.card (Lab d) := by
    calc _ ≤ ∑ x ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ (v, false) ∈ Q), (1 : ℝ) :=
          sum_le_sum fun x _ => h2 x
      _ = (univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 0 ∧ (v, false) ∈ Q)).card := by simp
      _ ≤ Fintype.card (Lab d) := by exact_mod_cast card_le_univ _
  have s2 : 0 ≤ ∑ y ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 1 ∧ (v, false) ∈ Q),
      (1 - β + β * C.rho y / d) := sum_nonneg fun y _ => h1 y
  have s3 : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0 ∧ (v, true) ∈ Q).card : ℝ) ≤
      Fintype.card (Lab d) := by exact_mod_cast card_le_univ _
  have s4 : (0 : ℝ) ≤ (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1 ∧ (v, true) ∈ Q).card :=
    Nat.cast_nonneg _
  linarith

open Classical in
/-- A full outgoing preparatory arc pays the cut. -/
lemma cap_ge_arc {β : ℝ} (hβ1 : β ≤ 1) {pc : Lab d → Lab d → ℝ} (hpc : ∀ x y, 0 ≤ pc x y)
    (Q : Finset (Lab d × Bool)) {x y : Lab d} (hx : C.Act x) (hy : C.Act y) (hx0 : lpar x = 0)
    (hxy : (labG d).Adj x y) (hm : ¬ C.M.Adj x y) (hxQ : (x, true) ∈ Q) (hyQ : (y, true) ∉ Q) :
    pc x y ≤ ∑ u ∈ Q, ∑ w ∈ Qᶜ, C.ncap β pc u w := by
  rw [cut_cap]
  have hT : 0 ≤ 4 / (d : ℝ) * ((univ ×ˢ (univ : Finset (Fin d))).filter fun p : Lab d × Fin d =>
      C.Act p.1 ∧ lpar p.1 = 0 ∧ (p.1, false) ∈ Q ∧ C.Act (tgt p) ∧ (tgt p, false) ∉ Q).card := by positivity
  have hL1 : 0 ≤ (1 - β) * (univ.filter fun x : Lab d =>
      C.Act x ∧ C.Cov x ∧ lpar x = 0 ∧ (x, false) ∈ Q ∧ (x, true) ∉ Q).card :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hL2 : 0 ≤ (1 - β) * (univ.filter fun y : Lab d =>
      C.Act y ∧ C.Cov y ∧ lpar y = 1 ∧ (y, true) ∈ Q ∧ (y, false) ∉ Q).card :=
    mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hnn : ∀ a b : Lab d, 0 ≤ (if C.Act a ∧ C.Act b ∧ lpar a = 0 ∧ (labG d).Adj a b ∧ ¬ C.M.Adj a b ∧
      (a, true) ∈ Q ∧ (b, true) ∉ Q then pc a b else 0) := fun a b => by
    split_ifs
    · exact hpc a b
    · exact le_rfl
  have h1 : (if C.Act x ∧ C.Act y ∧ lpar x = 0 ∧ (labG d).Adj x y ∧ ¬ C.M.Adj x y ∧
      (x, true) ∈ Q ∧ (y, true) ∉ Q then pc x y else 0) ≤ ∑ b : Lab d, (if C.Act x ∧ C.Act b ∧ lpar x = 0 ∧
      (labG d).Adj x b ∧ ¬ C.M.Adj x b ∧ (x, true) ∈ Q ∧ (b, true) ∉ Q then pc x b else 0) :=
    single_le_sum (f := fun b => if C.Act x ∧ C.Act b ∧ lpar x = 0 ∧ (labG d).Adj x b ∧ ¬ C.M.Adj x b ∧
      (x, true) ∈ Q ∧ (b, true) ∉ Q then pc x b else 0) (fun b _ => hnn x b) (mem_univ y)
  have h2 : ∑ b : Lab d, (if C.Act x ∧ C.Act b ∧ lpar x = 0 ∧ (labG d).Adj x b ∧ ¬ C.M.Adj x b ∧
      (x, true) ∈ Q ∧ (b, true) ∉ Q then pc x b else 0) ≤ ∑ a : Lab d, ∑ b : Lab d,
      (if C.Act a ∧ C.Act b ∧ lpar a = 0 ∧ (labG d).Adj a b ∧ ¬ C.M.Adj a b ∧
      (a, true) ∈ Q ∧ (b, true) ∉ Q then pc a b else 0) :=
    single_le_sum (f := fun a => ∑ b : Lab d, (if C.Act a ∧ C.Act b ∧ lpar a = 0 ∧ (labG d).Adj a b ∧
      ¬ C.M.Adj a b ∧ (a, true) ∈ Q ∧ (b, true) ∉ Q then pc a b else 0))
      (fun a _ => sum_nonneg fun b _ => hnn a b) (mem_univ x)
  rw [if_pos ⟨hx, hy, hx0, hxy, hm, hxQ, hyQ⟩] at h1
  linarith

open Classical in
/-- The forward count of a node cut is `e_F` of its diffuse label sets. -/
lemma fwd_eq_eF (Q : Finset (Lab d × Bool)) :
    ((univ ×ˢ (univ : Finset (Fin d))).filter fun p : Lab d × Fin d =>
        C.Act p.1 ∧ lpar p.1 = 0 ∧ (p.1, false) ∈ Q ∧ C.Act (tgt p) ∧ (tgt p, false) ∉ Q).card =
      eF C (C.cS Q 0 false) (C.cS Q 1 false) := by
  unfold eF
  congr 1
  ext ⟨v, i⟩
  simp only [cS, mem_filter, mem_product, mem_univ, true_and, and_true]
  have hl : lpar (tgt (v, i)) = lpar v + 1 := lpar_tgt _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h4, fun h => h5 h.2.2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine ⟨h1, h2, h3, h4, fun h => h5 ⟨h4, ?_, h⟩⟩
    rw [hl, h2]; rfl

set_option maxHeartbeats 2000000 in
open Classical in
/-- **A threshold cut above the median, outside the trim intervals, is paid.** -/
theorem thr_paid (ξ : Lab d × Bool → ℝ) {t t₀ Cp κ θ β D : ℝ} (ht : t₀ < t) (hκ : 0 < κ)
    (hCp : 2 * (Fintype.card (Lab d) : ℝ) ≤ Cp)
    (htrim : ∀ x y, C.Cov x → C.Cov y → 0 < C.pot ξ t₀ x - C.pot ξ t₀ y → C.pot ξ t₀ x - C.pot ξ t₀ y < κ →
      ¬ (C.pot ξ t₀ y ≤ t ∧ t ≤ C.pot ξ t₀ x))
    (hmed : (univ.filter fun v : Lab d => t < ξ (v, false)).card ≤ 2 ^ d)
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hRA : 2000 * d * R0 d + 200 * d ≤ D ^ 2) (hRB : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka) (hlogK : logb 2 (64 * d * ka) ≤ d - D / 2) :
    C.cdef β (C.pcap ξ t₀ Cp κ) (thrQ ξ t) ≤ 0 := by
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have hDd1 : D / d ≤ 1 := (div_le_one hdr).mpr hDd
  have hsq : (D / d) ^ 2 ≤ 1 := by
    rw [sq]; exact mul_le_one₀ hDd1 (div_pos hD0 hdr).le hDd1
  have hβ1 : β ≤ 1 := by linarith
  have hCp0 : 0 ≤ Cp := le_trans (by positivity) hCp
  set pc := C.pcap ξ t₀ Cp κ
  have hpc : ∀ x y, 0 ≤ pc x y := C.pcap_nonneg ξ hCp0 hκ
  set Q := thrQ ξ t
  set N := C.normQ Q
  have hdem := C.dem_normQ β Q
  have hcap := C.cap_normQ_le hβ1 hpc Q
  have hdemN := C.dem_le hβ0.le hβ1 hd N
  unfold cdef
  by_cases hfull : ∀ x y, x ∈ C.cS N 0 true → C.Act y → (labG d).Adj x y → ¬ C.M.Adj x y →
      y ∉ C.cS N 1 true → pc x y < Cp
  · have hNC := C.normCut_of_threshold ξ ht hκ hfull htrim
    have hnd := C.norm_deficit_le hβ1 hpc N (fun v hv hc => hNC.normA v hv hc) (fun v hv hc => hNC.normY v hv hc)
    rw [fwd_eq_eF] at hnd
    have hmedXY : (C.cS N 0 false).card + (C.cS N 1 false).card ≤ 2 ^ d := by
      have hdisj : Disjoint (C.cS N 0 false) (C.cS N 1 false) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [cS, mem_filter, mem_univ, true_and] at h1 h2
        rw [h1.2.1] at h2; exact absurd h2.2.1 (by decide)
      have hsub : C.cS N 0 false ∪ C.cS N 1 false ⊆ univ.filter fun v : Lab d => t < ξ (v, false) := by
        intro v hv
        have : (v, false) ∈ N := by
          rcases mem_union.mp hv with h | h <;> exact (by simpa [cS] using h : C.Act v ∧ _ ∧ (v, false) ∈ N).2.2
        rw [mem_normQ_D] at this
        simpa [Q, thrQ] using this
      rw [← card_union_of_disjoint hdisj]; exact (card_le_card hsub).trans hmed
    by_contra hpos
    rw [not_le] at hpos
    refine posDeficit_false hNC hd hθ0 hβ0 hD0 hDd hθl hθs hβs hRA hRB ka hka hka0 hka1 hr hlogK hmedXY ?_
    have e : 4 * (eF C (C.cS N 0 false) (C.cS N 1 false) : ℝ) / d =
        4 / d * (eF C (C.cS N 0 false) (C.cS N 1 false) : ℝ) := by ring
    rw [e]; linarith
  · push Not at hfull
    obtain ⟨x, y, hx, hy, hxy, hm, hyN, hfx⟩ := hfull
    have hx' : C.Act x ∧ lpar x = 0 ∧ (x, true) ∈ N := by simpa [cS] using hx
    have hy1 : lpar y = 1 := by rw [lpar_adj hxy, hx'.2.1]; rfl
    have hyQ : (y, true) ∉ N := fun h => hyN (by simp [cS, hy, hy1, h])
    have := C.cap_ge_arc hβ1 hpc N hx'.1 hy hx'.2.1 hxy hm hx'.2.2 hyQ
    linarith

end ErasedChart

end X1362
