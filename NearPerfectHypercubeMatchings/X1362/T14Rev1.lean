import X1362.T14Rev0

/-!
# The reversed network

Under `cap`, with prices `ξ' = -ξ ∘ cap` and median `-t₀`, the reversal chart
has negated demands (`rev_ndem`), reversed capacities (`rev_ncap`,
`rev_pcap`), and the complement of a threshold cut becomes a threshold cut
(`rev_thrQ`). Since the total demand is zero (`sum_ndem_zero`), a cut and the
image of its complement have the same deficit (`rev_cdef`). Hence a
threshold cut below the median is paid (**`thr_paid_below`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable (C : ErasedChart d)

lemma ite_congr_iff {α : Type*} {P Q : Prop} [hP : Decidable P] [hQ : Decidable Q] (h : P ↔ Q) (a b : α) :
    @ite α P hP a b = @ite α Q hQ a b := by
  by_cases hq : Q
  · rw [if_pos hq, if_pos (h.mpr hq)]
  · rw [if_neg hq, if_neg (mt h.mp hq)]

/-- `cap` on nodes. -/
def ncapN (n : Lab d × Bool) : Lab d × Bool := (cap n.1, n.2)

lemma ncapN_ncapN (n : Lab d × Bool) : ncapN (ncapN n) = n := by
  simp [ncapN, cap_cap]

lemma ncapN_inj : Function.Injective (ncapN : Lab d × Bool → Lab d × Bool) := fun a b h => by
  rw [← ncapN_ncapN a, h, ncapN_ncapN]

/-- The reversed prices. -/
def revP (ξ : Lab d × Bool → ℝ) (n : Lab d × Bool) : ℝ := - ξ (ncapN n)

lemma act_cap (v : Lab d) : C.Act (cap v) ↔ C.Act v := Iff.rfl

lemma rho_cap (v : Lab d) : C.rho (cap v) = C.rho v := rfl

open Classical in
lemma rev_ndem (β : ℝ) (n : Lab d × Bool) : C.rev.ndem β (ncapN n) = - C.ndem β n := by
  obtain ⟨v, b⟩ := n
  cases b
  · show (if C.rev.Act (cap v) then sig (cap v) * (1 - β + β * C.rev.rho (cap v) / d) else 0) =
      -(if C.Act v then sig v * (1 - β + β * C.rho v / d) else 0)
    rw [ite_congr_iff (show C.rev.Act (cap v) ↔ C.Act v from Iff.rfl)]
    split_ifs
    · rw [sig_cap, rev_rho, rho_cap]; ring
    · ring
  · show (if C.rev.Hole (cap v) then sig (cap v) else 0) = -(if C.Hole v then sig v else 0)
    rw [ite_congr_iff (C.rev_Hole v)]
    split_ifs
    · rw [sig_cap]
    · ring

lemma lpar_cap_zero (v : Lab d) : lpar (cap v) = 0 ↔ lpar v = 1 := by
  rcases lpar_cases v with h | h
  · rw [lpar_one_of h, h]; decide
  · rw [lpar_zero_of h, h]; decide

lemma lpar_cap_one (v : Lab d) : lpar (cap v) = 1 ↔ lpar v = 0 := by
  rcases lpar_cases v with h | h
  · rw [lpar_one_of h, h]; decide
  · rw [lpar_zero_of h, h]; decide

lemma lpar_zero_iff_of_adj {a c : Lab d} (h : (labG d).Adj c a) : lpar c = 0 ↔ lpar a = 1 := by
  rw [lpar_adj h]
  rcases lpar_cases c with h1 | h1 <;> rw [h1] <;> decide

lemma tnbr_cap_iff (a c : Lab d) :
    (∃ i, cap c = flipL (some i) (cap a)) ↔ ∃ i, a = flipL (some i) c := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← cap_flipL] at hi
    rw [cap_inj hi, flipL_flipL]
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← cap_flipL, hi, flipL_flipL]

open Classical in
lemma rev_ncap (β : ℝ) (pc : Lab d → Lab d → ℝ) (a c : Lab d × Bool) :
    C.rev.ncap β (fun x y => pc (cap y) (cap x)) (ncapN a) (ncapN c) = C.ncap β pc c a := by
  obtain ⟨a, b⟩ := a
  obtain ⟨c, b'⟩ := c
  cases b <;> cases b' <;> simp only [ncap, ncapN]
  · -- diffuse arcs
    have hiff : (C.rev.Act (cap a) ∧ C.rev.Act (cap c) ∧ lpar (cap a) = 0 ∧ ∃ i, cap c = flipL (some i) (cap a)) ↔
        (C.Act c ∧ C.Act a ∧ lpar c = 0 ∧ ∃ i, a = flipL (some i) c) := by
      rw [tnbr_cap_iff, lpar_cap_zero]
      constructor
      · rintro ⟨h1, h2, h3, i, hi⟩
        exact ⟨h2, h1, (lpar_zero_iff_of_adj ⟨some i, hi⟩).mpr h3, i, hi⟩
      · rintro ⟨h1, h2, h3, i, hi⟩
        exact ⟨h2, h1, (lpar_zero_iff_of_adj ⟨some i, hi⟩).mp h3, i, hi⟩
    exact ite_congr_iff hiff _ _
  · -- even links of the reversal: odd links of the chart
    have hiff : (cap c = cap a ∧ C.rev.Act (cap a) ∧ C.rev.Cov (cap a) ∧ lpar (cap a) = 0) ↔
        (a = c ∧ C.Act c ∧ C.Cov c ∧ lpar c = 1) := by
      rw [C.rev_Cov, lpar_cap_zero]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have := cap_inj h1; subst this; exact ⟨rfl, h2, h3, h4⟩
      · rintro ⟨rfl, h2, h3, h4⟩; exact ⟨rfl, h2, h3, h4⟩
    exact ite_congr_iff hiff _ _
  · have hiff : (cap c = cap a ∧ C.rev.Act (cap a) ∧ C.rev.Cov (cap a) ∧ lpar (cap a) = 1) ↔
        (a = c ∧ C.Act c ∧ C.Cov c ∧ lpar c = 0) := by
      rw [C.rev_Cov, lpar_cap_one]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have := cap_inj h1; subst this; exact ⟨rfl, h2, h3, h4⟩
      · rintro ⟨rfl, h2, h3, h4⟩; exact ⟨rfl, h2, h3, h4⟩
    exact ite_congr_iff hiff _ _
  · -- preparatory arcs
    have hiff : (C.rev.Act (cap a) ∧ C.rev.Act (cap c) ∧ lpar (cap a) = 0 ∧ (labG d).Adj (cap a) (cap c) ∧
        ¬ C.rev.M.Adj (cap a) (cap c)) ↔
        (C.Act c ∧ C.Act a ∧ lpar c = 0 ∧ (labG d).Adj c a ∧ ¬ C.M.Adj c a) := by
      rw [cap_adj_iff, C.rev_MAdj, lpar_cap_zero]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h2, h1, (lpar_zero_iff_of_adj h4.symm).mpr h3, h4.symm, fun h => h5 h.symm⟩
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨h2, h1, (lpar_zero_iff_of_adj h4).mp h3, h4.symm, fun h => h5 h.symm⟩
    refine (ite_congr_iff hiff _ _).trans ?_
    simp only [cap_cap]

lemma med3_neg (a b c : ℝ) : med3 (-a) (-b) (-c) = - med3 a b c := by
  unfold med3
  rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;> rcases le_total b c with h3 | h3 <;>
    simp only [min_def, max_def] <;> split_ifs <;> linarith

open Classical in
lemma rev_pr (ξ : Lab d × Bool → ℝ) (w : Lab d) : C.rev.pr (revP ξ) w = - C.pr ξ (cap w) := by
  have hc : C.rev.Cov w ↔ C.Cov (cap w) := by
    constructor
    · intro h; rw [← cap_cap w, C.rev_Cov] at h; exact h
    · intro h; rw [← cap_cap w, C.rev_Cov]; exact h
  unfold pr
  rw [ite_congr_iff hc]
  split_ifs with h1 h2 h3 h3
  · exact absurd ((lpar_cap_zero w).mp h3) (by rw [h2]; decide)
  · simp only [revP, ncapN, min_neg_neg]
  · simp only [revP, ncapN, max_neg_neg]
  · exact absurd h3 (by rw [lpar_cap_zero]; rcases lpar_cases w with h | h
                        · exact absurd h h2
                        · exact fun h' => h' h)
  · simp only [revP, ncapN]

open Classical in
lemma rev_pot (ξ : Lab d × Bool → ℝ) (t₀ : ℝ) (w : Lab d) :
    C.rev.pot (revP ξ) (-t₀) w = - C.pot ξ t₀ (cap w) := by
  have hc : C.rev.Cov w ↔ C.Cov (cap w) := by
    constructor
    · intro h; rw [← cap_cap w, C.rev_Cov] at h; exact h
    · intro h; rw [← cap_cap w, C.rev_Cov]; exact h
  have hiff : (C.rev.Cov w ∧ C.rev.Act (C.rev.mate w)) ↔ (C.Cov (cap w) ∧ C.Act (C.mate (cap w))) := by
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := hc.mp h1
      have hm : C.rev.mate w = cap (C.mate (cap w)) := by
        conv_lhs => rw [← cap_cap w]
        exact C.rev_mate h1'
      rw [hm] at h2; exact ⟨h1', h2⟩
    · rintro ⟨h1, h2⟩
      have hm : C.rev.mate w = cap (C.mate (cap w)) := by
        conv_lhs => rw [← cap_cap w]
        exact C.rev_mate h1
      exact ⟨hc.mpr h1, by rw [hm]; exact h2⟩
  unfold pot
  rw [ite_congr_iff hiff]
  split_ifs with h
  · have hm : C.rev.mate w = cap (C.mate (cap w)) := by
      conv_lhs => rw [← cap_cap w]
      exact C.rev_mate h.1
    rw [hm, rev_pr, rev_pr, cap_cap, med3_neg]
  · rw [rev_pr]

open Classical in
lemma rev_pcap (ξ : Lab d × Bool → ℝ) (t₀ Cp κ : ℝ) :
    C.rev.pcap (revP ξ) (-t₀) Cp κ = fun x y => C.pcap ξ t₀ Cp κ (cap y) (cap x) := by
  funext x y
  have hx : C.rev.Hole x ↔ C.Hole (cap x) := by
    constructor
    · intro h; rw [← cap_cap x, C.rev_Hole] at h; exact h
    · intro h; rw [← cap_cap x, C.rev_Hole]; exact h
  have hy : C.rev.Hole y ↔ C.Hole (cap y) := by
    constructor
    · intro h; rw [← cap_cap y, C.rev_Hole] at h; exact h
    · intro h; rw [← cap_cap y, C.rev_Hole]; exact h
  have hh : (C.rev.Hole x ∨ C.rev.Hole y) ↔ (C.Hole (cap y) ∨ C.Hole (cap x)) := by
    rw [hx, hy, or_comm]
  show (if C.rev.Hole x ∨ C.rev.Hole y then Cp else
      Cp * min 1 (max (C.rev.pot (revP ξ) (-t₀) x - C.rev.pot (revP ξ) (-t₀) y) 0 / κ)) =
    (if C.Hole (cap y) ∨ C.Hole (cap x) then Cp else
      Cp * min 1 (max (C.pot ξ t₀ (cap y) - C.pot ξ t₀ (cap x)) 0 / κ))
  rw [ite_congr_iff hh]
  split_ifs
  · rfl
  · rw [rev_pot, rev_pot]; congr 3; ring

open Classical in
/-- **The total demand is zero** when the active hole counts agree. -/
theorem sum_ndem_zero (β : ℝ) (hk : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card =
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card) :
    ∑ n, C.ndem β n = 0 := by
  have h := C.cut_dem β univ
  simp only [mem_univ, and_true] at h
  have hs : ∑ x ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 0), (1 - β + β * C.rho x / d) =
      ∑ y ∈ univ.filter (fun v : Lab d => C.Act v ∧ lpar v = 1), (1 - β + β * C.rho y / d) := by
    apply sum_nbij' cap cap
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, lpar_one_of hv.2⟩
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, lpar_zero_of hv.2⟩
    · intro v _; exact cap_cap v
    · intro v _; exact cap_cap v
    · intro v _; rfl
  have hk' : ((univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card : ℝ) =
      (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card := by exact_mod_cast hk
  have e : (univ : Finset (Lab d × Bool)) = univ := rfl
  rw [h, hs, hk']; ring

open Classical in
/-- **A cut and the reversed image of its complement have the same deficit.** -/
theorem rev_cdef (β : ℝ) (pc : Lab d → Lab d → ℝ) (Q : Finset (Lab d × Bool))
    (h0 : ∑ n, C.ndem β n = 0) :
    C.rev.cdef β (fun x y => pc (cap y) (cap x)) (Qᶜ.image ncapN) = C.cdef β pc Q := by
  unfold cdef
  have himg : (Qᶜ.image ncapN)ᶜ = Q.image ncapN := by
    ext n
    simp only [mem_compl, mem_image]
    constructor
    · intro h; exact ⟨ncapN n, by by_contra h'; exact h ⟨ncapN n, h', ncapN_ncapN n⟩, ncapN_ncapN n⟩
    · rintro ⟨m, hm, rfl⟩ ⟨m', hm', he⟩
      rw [ncapN_inj he] at hm'; exact hm' hm
  rw [himg, sum_image (fun a _ b _ h => ncapN_inj h), sum_image (fun a _ b _ h => ncapN_inj h)]
  simp only [sum_image (fun a _ b _ h => ncapN_inj h), rev_ndem, rev_ncap]
  rw [sum_comm (s := Qᶜ) (t := Q)]
  have hsplit := sum_add_sum_compl Q (C.ndem β)
  rw [h0] at hsplit
  rw [sum_neg_distrib]
  linarith

open Classical in
lemma rev_thrQ (ξ : Lab d × Bool → ℝ) {t : ℝ} (hgen : ∀ n, ξ n ≠ t) :
    thrQ (revP ξ) (-t) = (thrQ ξ t)ᶜ.image ncapN := by
  ext n
  constructor
  · intro h
    have h' : -t < revP ξ n := (mem_filter.mp h).2
    refine mem_image.mpr ⟨ncapN n, ?_, ncapN_ncapN n⟩
    rw [mem_compl]
    intro hq
    have := (mem_filter.mp hq).2
    simp only [revP] at h'
    linarith
  · intro h
    obtain ⟨m, hm, rfl⟩ := mem_image.mp h
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [revP, ncapN_ncapN]
    have hm' : ¬ t < ξ m := fun h' => (mem_compl.mp hm) (mem_filter.mpr ⟨mem_univ _, h'⟩)
    push Not at hm'
    have := lt_of_le_of_ne hm' (hgen m)
    linarith

set_option maxHeartbeats 2000000 in
open Classical in
/-- **A threshold cut below the median, outside the trim intervals, is paid.** -/
theorem thr_paid_below (ξ : Lab d × Bool → ℝ) {t t₀ Cp κ θ β D : ℝ} (ht : t < t₀) (hκ : 0 < κ)
    (hgen : ∀ n, ξ n ≠ t)
    (hCp : 2 * (Fintype.card (Lab d) : ℝ) ≤ Cp)
    (htrim : ∀ x y, C.Cov x → C.Cov y → 0 < C.pot ξ t₀ x - C.pot ξ t₀ y → C.pot ξ t₀ x - C.pot ξ t₀ y < κ →
      ¬ (C.pot ξ t₀ y ≤ t ∧ t ≤ C.pot ξ t₀ x))
    (hmed : (univ.filter fun v : Lab d => ξ (v, false) < t).card ≤ 2 ^ d)
    (hd : 0 < d) (hθ0 : 0 ≤ θ) (hβ0 : 0 < β) (hD0 : 0 < D) (hDd : D ≤ d)
    (hθl : ∀ v, C.Act v → ((univ.filter fun i : Fin d => flip i v.2 ∈ C.Om ∪ C.PO).card : ℝ) ≤ θ * d)
    (hθs : θ ≤ (D / d) ^ 2 / 10000) (hβs : β ≤ (D / d) ^ 2 / 10000)
    (hRA : 2000 * d * R0 d + 200 * d ≤ D ^ 2) (hRB : 30000 * d * R7 d + 3000 * d ≤ D ^ 2)
    (ka : ℕ) (hka : 0 < ka)
    (hka0 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 0).card = ka)
    (hka1 : (univ.filter fun v : Lab d => C.Hole v ∧ lpar v = 1).card = ka)
    (hr : (C.Om.card : ℝ) ≤ θ * ka) (hlogK : logb 2 (64 * d * ka) ≤ d - D / 2) :
    C.cdef β (C.pcap ξ t₀ Cp κ) (thrQ ξ t) ≤ 0 := by
  have h0 := C.sum_ndem_zero β (hka0.trans hka1.symm)
  have hrev := C.rev.thr_paid (revP ξ) (t := -t) (t₀ := -t₀) (Cp := Cp) (κ := κ) (θ := θ) (β := β) (D := D)
    (by linarith) hκ hCp ?_ ?_ hd hθ0 hβ0 hD0 hDd ?_ hθs hβs hRA hRB ka hka ?_ ?_ hr hlogK
  · rw [rev_pcap, rev_thrQ ξ hgen, rev_cdef C β _ _ h0] at hrev
    exact hrev
  · -- trim intervals
    intro x y hx hy hdrop hk ⟨h1, h2⟩
    simp only [rev_pot] at hdrop hk h1 h2
    have hx' : C.Cov (cap x) := (C.rev_Cov (cap x)).mp (by rw [cap_cap]; exact hx)
    have hy' : C.Cov (cap y) := (C.rev_Cov (cap y)).mp (by rw [cap_cap]; exact hy)
    exact htrim (cap y) (cap x) hy' hx' (by linarith) (by linarith) ⟨by linarith, by linarith⟩
  · -- the median
    have : (univ.filter fun v : Lab d => -t < revP ξ (v, false)).card =
        (univ.filter fun v : Lab d => ξ (v, false) < t).card := by
      apply card_bij (fun v _ => cap v)
      · intro v hv
        have h := (mem_filter.mp hv).2
        simp only [revP, ncapN] at h
        exact mem_filter.mpr ⟨mem_univ _, by linarith⟩
      · intro a _ b _ h; exact cap_inj h
      · intro w hw
        have h := (mem_filter.mp hw).2
        refine ⟨cap w, mem_filter.mpr ⟨mem_univ _, ?_⟩, cap_cap w⟩
        simp only [revP, ncapN, cap_cap]
        linarith
    rw [this]; exact hmed
  · intro v hv
    rw [rev_PO, rev_Om]; exact hθl v hv
  · rw [rev_holes]; simpa using hka1
  · rw [rev_holes]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this]; exact hka0

end ErasedChart

end X1362
