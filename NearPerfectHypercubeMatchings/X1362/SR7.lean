import X1362.SR6

/-!
# Weak axis, part 4: the repair hypotheses on a slab

`X1362-proof.md` l. 3176–3187, 3300–3305. For a weak axis `k = inO O j₀` of the matching,
the repair is run on each `k`-slab `s` separately. **`slab_repair`**: in the regime, each
slab carries a `RepairHyp (n-1) |Ob| (n-1-|Ob|) h` on the chart `slabIn s` (identified with
`Q_{n-1}` by `slabPsi`), with the common reserve `F`, the pairing and the internal labels
read through the chart, and seed bound at most `10^24 n^3 · 2 Jmax`.

The slab has no weak axis (`noweak_of_class`): by `weak_slab_class`, one parity class of the
slab is almost entirely matched along `k`, hence almost unmatched inside the slab.
-/

namespace X1362

open Finset SimpleGraph Real

set_option maxHeartbeats 8000000 in
open Classical in
/-- **The repair hypotheses on the two slabs of a weak axis.** -/
theorem slab_repair {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) {B : ℝ} (hB : 0 ≤ B) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ δ : ℝ, δ = (n : ℝ) ^ (-ε) →
    ∀ (Ob O : Finset (Fin n)) (hOO : Ob ⊆ O) (j₀ : Fin (n - O.card)) (F : Finset (Cube Ob.card))
      (Wn : Finset (Cube n)) (Pn Mn : SimpleGraph (Cube n)) (Nw : Finset (Cube n))
      (t sF Jmax sX h K : ℕ) (c₀ : Bool) (ηr dem u κ δ₄ ηn : ℝ),
    O.card = Ob.card + t → 3 ≤ n → IsMatchingGraph Pn → IsMatchingGraph Mn →
    (∀ x y, Pn.Adj x y → ¬ Mn.Adj x y → x ∈ Nw) → Nw.card ≤ 2 * Jmax →
    (univ.filter fun u : Cube n => u ∉ Wn).card ≤ 2 * Jmax →
    (∀ x, (flagD F x).card ≤ sF) → (∀ v, (splitO Ob v).1 ∈ F → v ∈ Wn) →
    ((univ.filter fun u : Cube n => (splitO Ob u).1 ∈ F).card : ℝ) ≤ ηr * 2 ^ n →
    (∀ s : Bool, ∑ v ∈ univ.filter (fun v : Cube n => v (inO O j₀) = s),
      (if v ∈ Wn then psg v else 0) = 0) →
    (∀ (s p : Bool) (X : Finset (Cube n)),
      (∀ x ∈ X, x ∈ Wn ∧ (splitO Ob x).1 ∉ F ∧ x (inO O j₀) = s ∧ decide (IsEven x) = p) →
      X.card ≤ sX →
      ∃ g : Cube n → Cube n → ℝ, (∀ x y, 0 ≤ g x y) ∧ (∀ x y, g x y ≤ κ) ∧
        (∀ x y, g x y ≠ 0 → x ∈ X ∧ (cubeGraph n).Adj x y ∧ y (inO O j₀) = x (inO O j₀) ∧
          y ∈ Wn ∧ (splitO Ob y).1 ∉ F ∧ ¬ Pn.Adj x y) ∧
        (∀ x ∈ X, ∑ y, g x y = dem) ∧ (∀ y, ∑ x, g x y ≤ u)) →
    99 / 100 * ((2 : ℝ) ^ n / 4) <
      ((phaseSet (inO O j₀) c₀).filter fun x => Mn.Adj x (flip (inO O j₀) x)).card →
    (t : ℝ) ≤ n * δ ^ 20 → ((n - O.card : ℕ) : ℝ) + 1 ≤ δ⁻¹ → (sF : ℝ) ≤ 2 * δ ^ 40 * Ob.card →
    n * δ ^ 30 ≤ ((n - 1 - Ob.card : ℕ) : ℝ) →
    2 * (Jmax : ℝ) ≤ (n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n) →
    (2 : ℝ) ^ ((n : ℝ) - δ * n / 2) ≤ sX → δ ^ 4 ≤ δ₄ →
    2 * (Jmax : ℝ) ≤ ηn * 2 ^ (n - 1) → ηn ≤ (n : ℝ) ^ B * 2 ^ (-(δ * n)) →
    ηr ≤ (((n - O.card : ℕ) : ℝ) + 1) * 2 * δ ^ 40 →
    0 < h → 2 * h ≤ n - 1 - Ob.card → δ⁻¹ ^ 5 / n ≤ (K : ℝ) / h →
    0 < u → u * (1 + δ₄) ≤ dem → κ / u ≤ (K : ℝ) / h →
    ∀ s : Bool, ∃ X : RepairHyp (n - 1) Ob.card (n - 1 - Ob.card) h,
      X.F = F ∧ X.sF = sF ∧ X.K = K ∧
      (∀ p q, X.P.Adj p q ↔ Pn.Adj (slabIn hOO j₀ s p) (slabIn hOO j₀ s q)) ∧
      (∀ p, p ∈ X.Int' ↔ slabIn hOO j₀ s p ∉ Wn) ∧
      (seedBound X : ℝ) ≤ 10 ^ 24 * (n : ℝ) ^ 3 * (2 * Jmax) := by
  obtain ⟨n₁, hRN⟩ := repair_numerics hε0 (by linarith : ε < 1) hB
  refine ⟨max n₁ 1, ?_⟩
  intro n hn δ hδ Ob O hOO j₀ F Wn Pn Mn Nw t sF Jmax sX h K c₀ ηr dem u κ δ₄ ηn hOt hn3 hPm hMm
    hNwP hNw hI0 hsF' hFexp hres hbal hcl hw ht hmδ hsF hTc hJB hsX hδ₄ hηn hηn' hηr hh hh2 hK hu
    hud hκu s
  have hn₁ : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hOn : O.card ≤ n := by simpa using card_le_univ O
  have hObn : Ob.card + 1 ≤ n := (card_slabRest (inO_notMem_sub hOO j₀)).2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ₄0 : 0 < δ₄ := lt_of_lt_of_le (by positivity) hδ₄
  have hR : n - 1 = Ob.card + (n - 1 - Ob.card) := by omega
  set ψ := slabPsi Ob.card (n - 1 - Ob.card) (n - 1) hR with hψ
  set ι := slabIn hOO j₀ s with hιdef
  set k := inO O j₀ with hkdef
  have hιinj : Function.Injective ι := slabIn_injective hOO j₀ s
  -- the internal labels of the slab
  set Int' := univ.filter fun a : Cube Ob.card × Cube (n - 1 - Ob.card) => ι a ∉ Wn with hInt'
  have hIle : Int'.card ≤ 2 * Jmax := by
    refine le_trans (card_le_card_of_injOn ι ?_ (fun a _ b _ h => hιinj h)) hI0
    intro a ha
    simp only [Int', Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    exact ha
  have hIR : (Int'.card : ℝ) ≤ (n : ℝ) ^ B * 2 ^ ((n : ℝ) - δ * n) := by
    have : (Int'.card : ℝ) ≤ 2 * Jmax := by exact_mod_cast hIle
    linarith
  obtain ⟨c₁, c₂, κr, ηi, q, lam₂, εX, hD10, hs₀0, hc₁, hc₂, hNw1, hκr, hκ0, hκ1, hIc, hnumr, hq0,
    hq1, hqδ, hq2, hlam₁, hlam₂, hX, hεX, hfc, hrg1, hrg2, hK1, hqinv⟩ :=
    hRN n hn₁ δ hδ (n - 1) Ob.card (n - 1 - Ob.card) (n - O.card) t sF n Int'.card K h
      ((Ob.card : ℝ) + ((n - 1 - Ob.card : ℕ) : ℝ)) ((n - 1 - Ob.card : ℕ) : ℝ)
      ((sF : ℝ) / ((n - 1 - Ob.card : ℕ) : ℝ)) sX δ₄ ηn ηr
      (by omega) ht hmδ hR (by omega) rfl hsF hTc le_rfl (by positivity) le_rfl hIR hsX
      hδ₄0 hηn' hηr hh hK
  -- the reserve weights
  have hT : 0 < (univ : Finset (Fin (n - 1 - Ob.card))).card := by
    rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨w1, w2, w3, w4, w5⟩ :=
    reserve_weights F (univ : Finset (Fin (n - 1 - Ob.card))) hT sF hsF'
  rw [card_univ, Fintype.card_fin] at w4
  -- the colouring
  set col : Cube Ob.card × Cube (n - 1 - Ob.card) → Bool := fun a => decide (IsEven (ψ.symm a))
    with hcoldef
  have hbipS : ∀ a b, (boxHost Ob.card (n - 1 - Ob.card)).Adj a b → col a ≠ col b := by
    intro a b hab
    have h1 := (ψ.symm.map_adj_iff (v := a) (w := b)).mpr hab
    obtain ⟨i, hi⟩ := cubeGraph_adj_iff_flip.mp h1
    simp only [col]
    rw [hi]
    by_cases he : IsEven (ψ.symm a) <;> simp [he, isEven_flip]
  have hcolS : ∀ x, col (ψ x) = true ↔ IsEven x := by
    intro x; simp [col]
  have hInt : Int' ⊆ univ.filter fun q : Cube Ob.card × Cube (n - 1 - Ob.card) => q.1 ∉ F := by
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨mem_univ _, fun hF => ha' (hFexp _ ?_)⟩
    rw [splitO_slabIn_fst]; exact hF
  -- the parity balance of the slab internal labels
  have hpar : ∀ a, IsEven (ι a) ↔ (col a = true ↔ s = false) := by
    intro a
    have := isEven_slabIn_psi hOO j₀ s hR (ψ.symm a)
    rw [show ψ (ψ.symm a) = a from ψ.apply_symm_apply a] at this
    rw [this]; simp [col]
  set IS := univ.filter fun v : Cube n => v k = s ∧ v ∉ Wn with hIS
  have bal := slab_internal_balanced (by omega) Wn k hbal s
  have hbij : ∀ b : Bool, (Int'.filter fun a => col a = b).card =
      (IS.filter fun v => (IsEven v ↔ s = false) ↔ b = true).card := by
    intro b
    apply card_bij (fun a _ => ι a)
    · intro a ha
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      have ha1' := (Finset.mem_filter.mp ha1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, slabIn_k hOO j₀ s a, ha1'⟩, ?_⟩
      rw [hpar, ha2]
      cases b <;> cases s <;> simp
    · intro a _ b' _ h; exact hιinj h
    · intro v hv
      obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
      obtain ⟨-, hvk, hvW⟩ := Finset.mem_filter.mp hv1
      refine ⟨(slabRead hOO j₀ v).2, ?_, slabIn_of hOO j₀ s v hvk⟩
      have hιv : ι (slabRead hOO j₀ v).2 = v := slabIn_of hOO j₀ s v hvk
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, by rw [hιv]; exact hvW⟩, ?_⟩
      have := hpar (slabRead hOO j₀ v).2
      rw [hιv] at this
      rw [this] at hv2
      cases b <;> cases s <;> cases h : col (slabRead hOO j₀ v).2 <;> simp [h] at hv2 ⊢
  have hIb : (Int'.filter fun a => col a = true).card = (Int'.filter fun a => col a = false).card := by
    rw [hbij true, hbij false]
    cases s
    · simp only [iff_true]
      convert bal using 3; simp
    · convert bal.symm using 3 <;> simp
  have hshores := shores_of_int col hbipS (by omega : 1 ≤ n - 1 - Ob.card) F Int' hInt hIb
  -- no weak axis inside the slab
  set Ms := Mn.comap (fun x : Cube (n - 1) => ι (ψ x)) with hMs
  have hιψ : Function.Injective (fun x : Cube (n - 1) => ι (ψ x)) := fun a b h =>
    ψ.injective (hιinj h)
  have hMsm : IsMatchingGraph Ms := fun x y z h1 h2 => hιψ (hMm _ _ _ h1 h2)
  set bS : Bool := decide ((s = false) ↔ (s = c₀))
  have hTs := weak_slab_class Mn hMm (by omega) k c₀ hw s
  have hclass : (((univ.filter fun y : Cube (n - 1) => decide (IsEven y) = bS ∧ ∃ z, Ms.Adj y z).card : ℝ) ≤
      1 / 100 * 2 ^ (n - 1 - 1)) := by
    have h1 : (univ.filter fun y : Cube (n - 1) => decide (IsEven y) = bS ∧ ∃ z, Ms.Adj y z).card ≤
        (univ.filter fun u : Cube n => u k = s ∧ (IsEven u ↔ s = c₀) ∧
          ∃ z, z k = s ∧ Mn.Adj u z).card := by
      refine card_le_card_of_injOn (fun y => ι (ψ y)) ?_ (fun a _ b _ h => hιψ h)
      intro y hy
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hy ⊢
      obtain ⟨hyb, z, hz⟩ := hy
      have hp := isEven_slabIn_psi hOO j₀ s hR y
      refine ⟨slabIn_k hOO j₀ s _, ?_, ι (ψ z), slabIn_k hOO j₀ s _, hz⟩
      show IsEven (slabIn hOO j₀ s (slabPsi _ _ _ hR y)) ↔ s = c₀
      rw [hp]
      simp only [bS] at hyb
      by_cases he : IsEven y <;> cases s <;> cases c₀ <;> simp [he] at hyb ⊢
    have h2 : (2 : ℝ) ^ n = 4 * 2 ^ (n - 1 - 1) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    have h3 : (((univ.filter fun y : Cube (n - 1) => decide (IsEven y) = bS ∧ ∃ z, Ms.Adj y z).card : ℝ) ≤
        (univ.filter fun u : Cube n => u k = s ∧ (IsEven u ↔ s = c₀) ∧
          ∃ z, z k = s ∧ Mn.Adj u z).card) := by exact_mod_cast h1
    rw [h2] at hTs
    linarith
  have hnwS : ∀ (i : Fin (n - 1)) (c : Bool), (((phaseSet i c).filter fun x =>
      (Mn.comap ι).Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤ 99 / 100 * (2 ^ (n - 1) / 4) :=
    fun i c => noweak_of_class Ms hMsm bS hclass (by omega) i c
  have hnewS : ∀ (i : Fin (n - 1)) (c : Bool), (((phaseSet i c).filter fun x =>
      (Pn.comap ι).Adj (ψ x) (ψ (flip i x)) ∧ ¬ (Mn.comap ι).Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤
        ηn * 2 ^ (n - 1) := by
    intro i c
    have h1 : ((phaseSet i c).filter fun x =>
        (Pn.comap ι).Adj (ψ x) (ψ (flip i x)) ∧ ¬ (Mn.comap ι).Adj (ψ x) (ψ (flip i x))).card ≤ Nw.card := by
      refine card_le_card_of_injOn (fun y => ι (ψ y)) ?_ (fun a _ b _ h => hιψ h)
      intro x hx
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      simp only [comap_adj] at hx'
      exact hNwP _ _ hx'.1 hx'.2
    have h2 : (((phaseSet i c).filter fun x =>
        (Pn.comap ι).Adj (ψ x) (ψ (flip i x)) ∧ ¬ (Mn.comap ι).Adj (ψ x) (ψ (flip i x))).card : ℝ) ≤
        Nw.card := by exact_mod_cast h1
    have h3 : (Nw.card : ℝ) ≤ 2 * Jmax := by exact_mod_cast hNw
    linarith
  have hresS : ((univ.filter fun q : Cube Ob.card × Cube (n - 1 - Ob.card) => q.1 ∈ F).card : ℝ) ≤
      ηr * 2 ^ (n - 1) := by
    rw [card_reserve_labels]
    rw [card_rows_split] at hres
    have e1 : (2 : ℝ) ^ (n - Ob.card) = 2 * 2 ^ (n - 1 - Ob.card) := by
      rw [← pow_succ']; congr 1; omega
    have e2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ']; congr 1; omega
    push_cast at hres ⊢
    rw [e1, e2] at hres
    linarith
  have hΔm : ∀ v : Cube Ob.card × Cube (n - 1 - Ob.card),
      (univ.filter fun u => (boxHost Ob.card (n - 1 - Ob.card)).Adj v u).card ≤ n := by
    intro v; have := card_box_nbrs_le (d := Ob.card) (m := n - 1 - Ob.card) v; omega
  have hk : ∀ a, ι a k = s := slabIn_k hOO j₀ s
  have hsurj : ∀ y : Cube n, y k = s → ∃ b, ι b = y := exists_slabIn hOO j₀ s
  have hadj : ∀ a b, (cubeGraph n).Adj (ι a) (ι b) → (boxHost Ob.card (n - 1 - Ob.card)).Adj a b :=
    fun a b h => (slabIn_adj_iff hOO j₀ s).mpr h
  have hrow : ∀ a, (splitO Ob (ι a)).1 = a.1 := splitO_slabIn_fst hOO j₀ s
  have hNwn : (Ob.card : ℝ) + ((n - 1 - Ob.card : ℕ) : ℝ) ≤ n := by
    rw [← Nat.cast_add]; exact_mod_cast (by omega)
  refine ⟨{ ψ := ψ
            hN2 := by omega
            F := F
            sF := sF
            hsF := hsF'
            hD := hD10
            P := Pn.comap ι
            M := Mn.comap ι
            hP := fun x y z h1 h2 => hιinj (hPm _ _ _ h1 h2)
            col := col
            hbip := hbipS
            hcol := hcolS
            Int' := Int'
            hInt := hInt
            w := resW F univ
            Nw := (Ob.card : ℝ) + ((n - 1 - Ob.card : ℕ) : ℝ)
            ω := (sF : ℝ) / ((n - 1 - Ob.card : ℕ) : ℝ)
            hsymm := w1
            hsupp := w2
            hw1 := w3
            hwω := w4
            hω := by positivity
            hdeg := w5
            Δm := n
            hΔm := hΔm
            tp := thickStd (n - 1 - Ob.card) h hh2
            K := K
            s₀ := sX
            c₁ := c₁
            c₂ := c₂
            κ := κr
            η := ηn
            ηr := ηr
            ηi := ηi
            q := q
            δ₄ := δ₄
            lam₂ := lam₂
            ε := εX
            hs₀ := hs₀0
            hc₁ := hc₁
            hc₂ := hc₂
            hNw := hNw1
            hκ := hκr
            hκ0 := hκ0
            hκ1 := hκ1
            hnoweak := hnwS
            hnew := hnewS
            hres := hresS
            hIc := hIc
            hnum := hnumr
            hshores := hshores
            hsmallS := fun S T _ _ hS => slab_small_S ι hιinj k s hk hsurj hadj hrow Wn F Pn hcl hu hud
              hκu le_rfl S T hS
            hsmallT := by
              have hs : ((univ.filter fun q : Cube Ob.card × Cube (n - 1 - Ob.card) => q.1 ∉ F) \ Int') =
                  liveS ι Wn F := rfl
              have hsh := hshores
              rw [hs] at hsh ⊢
              intro S T hS hT hTc
              convert slab_small_T ι hιinj k s hk hsurj hadj hrow Wn F Pn hcl col hbipS hu hud hκu le_rfl
                (by convert hsh) S T hS hT (by convert hTc)
            hδ := hδ₄0.le
            hq0 := hq0
            hq1 := hq1
            hqδ := hqδ
            hq2 := hq2
            hlam₁ := hlam₁
            hlam₂ := hlam₂
            hX := hX
            hε := hεX
            hfc := hfc
            hrg1 := hrg1
            hrg2 := hrg2
            hK := hK1
            hh := hh }, rfl, rfl, rfl, fun p q => Iff.rfl, fun p => by simp [Int'], ?_⟩
  -- the seed bound
  have hI2 : (Int'.card : ℝ) ≤ 2 * Jmax := by exact_mod_cast hIle
  unfold seedBound
  calc _ ≤ 10 ^ 24 * (n : ℝ) ^ 3 * Int'.card := by
        refine seed_regime hε0 hε1 (by omega) hδ hq0 hqinv hδ₄ hNwn (by omega : h ≤ n)
          (by omega : n - 1 ≤ n) ?_
        refine (card_filter_univ_subtype_le (α := Cube Ob.card × Cube (n - 1 - Ob.card)) _ _).trans
          (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        rw [← pow_add]; congr 1; omega
    _ ≤ 10 ^ 24 * (n : ℝ) ^ 3 * (2 * Jmax) := by gcongr

end X1362
