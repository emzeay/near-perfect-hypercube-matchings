import X1362.T7Process

/-!
# Theorem 7: the preparation of the base and buffer coordinates

`sparse-signed-completion.md` l. 62–164, assembled: the first base, the centers,
the promotions, and the return of reserved axes to the buffer.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ}

/-! ## Parities of the base and buffer parts -/

/-- Parity of a label restricted to a set of coordinates. -/
def parOn (U : Finset (Fin n)) (x : Cube n) : ZMod 2 := ∑ i ∈ U, if x i then 1 else 0

lemma parity_eq_parOn_univ (x : Cube n) : parity x = parOn univ x := rfl

lemma parity_bufProj (S : Finset (Fin n)) (x : Cube n) : parity (bufProj S x) = parOn Sᶜ x := by
  unfold parity parOn bufProj
  rw [← Finset.sum_coe_sort Sᶜ]
  exact Fintype.sum_equiv (bufEquiv S) _ _ (fun _ => rfl)

lemma parity_baseProj (S : Finset (Fin n)) (x : Cube n) : parity (baseProj S x) = parOn S x := by
  unfold parity parOn baseProj
  rw [← Finset.sum_coe_sort S]
  exact Fintype.sum_equiv (baseEquiv S) _ _ (fun _ => rfl)

lemma parity_split (S : Finset (Fin n)) (x : Cube n) :
    parity x = parity (baseProj S x) + parity (bufProj S x) := by
  rw [parity_baseProj, parity_bufProj, parity_eq_parOn_univ]
  unfold parOn
  rw [← sum_union disjoint_compl_right, union_compl]

lemma parOn_sub (U : Finset (Fin n)) (x y : Cube n) :
    parOn U x + parOn U y = ((U.filter fun i => x i ≠ y i).card : ZMod 2) := by
  unfold parOn
  rw [← sum_add_distrib, card_filter, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases x i <;> cases y i <;> decide

lemma isEven_iff_parity {n : ℕ} (x : Cube n) : IsEven x ↔ parity x = 0 := Iff.rfl

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- Equal buffer parity iff an even number of buffer differences. -/
lemma bufEven_iff (S : Finset (Fin n)) (x y : Cube n) :
    (IsEven (bufProj S x) ↔ IsEven (bufProj S y)) ↔
      Even ((Sᶜ.filter fun i => x i ≠ y i).card) := by
  rw [isEven_iff_parity, isEven_iff_parity, parity_bufProj, parity_bufProj,
    ← ZMod.natCast_eq_zero_iff_even, ← parOn_sub]
  rcases zmod2_cases (parOn Sᶜ x) with h1 | h1 <;> rcases zmod2_cases (parOn Sᶜ y) with h2 | h2 <;>
    rw [h1, h2] <;> decide

/-- On a row of `S`, buffer parity is global parity up to a constant. -/
lemma bufEven_iff_isEven_row {S : Finset (Fin n)} {t y : Cube n} (hy : y ∈ rowOf S t) :
    (IsEven (bufProj S y) ↔ (IsEven y ↔ IsEven (baseProj S t))) := by
  have hb : baseProj S y = baseProj S t := by
    funext k; exact (mem_rowOf.mp hy) _ (baseEquiv S k).2
  rw [isEven_iff_parity, isEven_iff_parity, isEven_iff_parity, parity_split S y, hb]
  rcases zmod2_cases (parity (baseProj S t)) with h1 | h1 <;>
    rcases zmod2_cases (parity (bufProj S y)) with h2 | h2 <;> rw [h1, h2] <;> decide

/-! ## The preparation theorem -/

lemma four_sq_lt_two_pow : ∀ k : ℕ, 9 ≤ k → 4 * k ^ 2 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 4 * (k + 1) ^ 2 ≤ 2 * (4 * k ^ 2) := by nlinarith
    rw [pow_succ 2 k]; omega

variable {H A : Finset (Cube n)}

/-- `B_* = 14 r + 12`. -/
def Bstar (r : ℕ) : ℕ := 14 * r + 12

/-- `R_* = 8 · 2^{B_*} n²`. -/
def Rstar (n r : ℕ) : ℕ := 8 * 2 ^ Bstar r * n ^ 2

/-- The centers of a direction assignment. -/
noncomputable def centersOf (H : Finset (Cube n)) (dir : Cube n → Fin n) : Finset (Cube n) :=
  H.image fun u => flip (dir u) u

open Classical in
/-- The output of the preparation (l. 62–164). -/
structure PrepOK (P : SimpleGraph (SignedVert H A)) (E : Finset (Cube n))
    (Ev : Finset (SignedVert H A)) (r : ℕ) (S : Finset (Fin n)) (dir : Cube n → Fin n)
    (q : Bool) : Prop where
  card_lo : r + 9 ≤ S.card
  card_hi : S.card ≤ Bstar r
  heavy : ∀ j, Heavy P j → j ∈ S
  dir_mem : ∀ u ∈ H, dir u ∈ S
  dir_light : ∀ u ∈ H, ¬ Heavy P (dir u)
  sep : Separates S (H ∪ A ∪ E ∪ centersOf H dir)
  centers_inj : ∀ u ∈ H, ∀ u' ∈ H, flip (dir u) u = flip (dir u') u' → u = u'
  centers : ∀ u ∈ H, flip (dir u) u ∉ H ∪ A ∪ E ∧
    (∀ (hc : flip (dir u) u ∉ A) y, P.Adj (origV (flip (dir u) u) hc) y → y.proj ∉ H ∧ y ∉ Ev) ∧
    ∀ u' ∈ H, u' ≠ u → ∀ (hc : flip (dir u) u ∉ A) (hc' : flip (dir u') u' ∉ A),
      ¬ P.Adj (origV (flip (dir u) u) hc) (origV (flip (dir u') u') hc')
  par : ∀ x ∈ H ∪ A ∪ E ∪ centersOf H dir, (IsEven (bufProj S x) ↔ q = true)
  term : ∀ t ∈ A ∪ centersOf H dir, ∀ k, k ∉ S → ∀ e : Bool, Rstar n r <
    ((rowOf S t).filter fun y => y k = false ∧ (IsEven (bufProj S y) ↔ e = true) ∧
      ¬ origAdj P y (flip k y)).card

open Classical in
/-- **The preparation exists** (l. 62–164). -/
theorem prep_exists {P : SimpleGraph (SignedVert H A)} (hP : IsPairing P)
    {r : ℕ} (hr : 1 ≤ r) (hHA : H.card + A.card = 2 * r) (hn : 64 * r + 256 ≤ n)
    (E : Finset (Cube n)) (hE : E.card ≤ 2 * r) (Ev : Finset (SignedVert H A))
    (hEv : Ev.card ≤ 2 * r) :
    ∃ S dir q, PrepOK P E Ev r S dir q := by
  set Dl := H ∪ A ∪ E
  have hDl : Dl.card ≤ 4 * r := by
    have h1 : Dl.card ≤ (H ∪ A).card + E.card := card_union_le _ _
    have h2 : (H ∪ A).card ≤ H.card + A.card := card_union_le _ _
    omega
  obtain ⟨Sep, hSepc, hSep⟩ := exists_separating Dl
  set Hv := univ.filter fun j : Fin n => Heavy P j
  have hHv : Hv.card ≤ 8 := card_heavy_le P hP
  set B₁ := Hv ∪ Sep
  have hB₁ : B₁.card ≤ 4 * r + 8 := by
    have h1 : B₁.card ≤ Hv.card + Sep.card := card_union_le _ _
    omega
  obtain ⟨B₀, hB₁₀, -, hB₀c⟩ := exists_subsuperset_card_eq (s := B₁)
    (t := (univ : Finset (Fin n))) (n := max B₁.card (r + 9)) (subset_univ _)
    (le_max_left _ _) (by rw [card_univ, Fintype.card_fin]; omega)
  have hB₀ : B₀.card ≤ 4 * r + 8 := by rw [hB₀c]; omega
  have hsep₀ : Separates B₀ Dl := hSep.mono (subset_union_right.trans hB₁₀)
  obtain ⟨dir, hdir⟩ := exists_centers hP B₀ E Ev hsep₀ (by omega)
  set Perm₀ := B₀ ∪ H.image dir
  have hPerm₀ : Perm₀.card ≤ 6 * r + 8 := by
    have h1 : Perm₀.card ≤ B₀.card + (H.image dir).card := card_union_le _ _
    have h2 : (H.image dir).card ≤ H.card := card_image_le
    omega
  set Term := A ∪ centersOf H dir
  have hTerm : Term.card ≤ 2 * r := by
    have h1 : Term.card ≤ A.card + (centersOf H dir).card := card_union_le _ _
    have h2 : (centersOf H dir).card ≤ H.card := card_image_le
    omega
  set x₀ : Cube n := fun _ => false
  set R := Rstar n r
  obtain ⟨Res₀, hRes₀⟩ := exists_resOK (Dl := Dl) (x₀ := x₀) (univ \ Perm₀)
  have hinv₀ : PInv P Dl x₀ Term Perm₀ R ⟨Perm₀, Res₀, fun _ => ∅⟩ :=
    ⟨subset_rfl, hRes₀, subset_union_left, by simp, by simp⟩
  have hB : Perm₀.card + 2 * Term.card + Dl.card ≤ 14 * r + 8 := by omega
  have hsize : 4 * R < 2 ^ (n - (Perm₀.card + 2 * Term.card + Dl.card) - 1) := by
    have h1 : 2 ^ (n - (14 * r + 8) - 1) ≤
        2 ^ (n - (Perm₀.card + 2 * Term.card + Dl.card) - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    refine lt_of_lt_of_le ?_ h1
    set k := n - 28 * r - 26
    have hk : 9 ≤ k := by omega
    have hnk : n ≤ 2 * k := by omega
    have h2 := four_sq_lt_two_pow k hk
    have h3 : n ^ 2 ≤ 4 * k ^ 2 := by nlinarith
    have h4 : 2 ^ (n - (14 * r + 8) - 1) = 2 ^ k * 2 ^ (14 * r + 17) := by
      rw [← pow_add]; congr 1; omega
    simp only [R, Rstar, Bstar]
    rw [h4]
    have h5 : (2 : ℕ) ^ (14 * r + 17) = 32 * 2 ^ (14 * r + 12) := by
      rw [show 14 * r + 17 = 5 + (14 * r + 12) by ring, pow_add]; norm_num
    rw [h5]
    have h6 : 0 < 2 ^ (14 * r + 12) := Nat.two_pow_pos _
    nlinarith
  obtain ⟨st, hst, hnf⟩ := hinv₀.stable hP hsize (by omega)
  obtain ⟨R', hR'sub, hR'⟩ := hst.res.return_subset
  set S := st.perm ∪ (st.res \ R')
  set T := st.perm ∪ st.res
  have hST : S ⊆ T := union_subset_union subset_rfl sdiff_subset
  have hPermS : st.perm ⊆ S := subset_union_left
  have hPerm₀S : Perm₀ ⊆ S := hst.perm₀.trans hPermS
  have hB₀S : B₀ ⊆ S := subset_union_left.trans hPerm₀S
  have hdirS : ∀ u ∈ H, dir u ∈ S := fun u hu =>
    hPerm₀S (mem_union_right _ (mem_image_of_mem dir hu))
  have hdisjPR : ∀ k ∈ st.res, k ∉ st.perm := fun k hk hkP =>
    (mem_sdiff.mp (hst.res.1 hk)).2 hkP
  -- the buffer
  have hbuf : ∀ i, i ∉ S ↔ i ∈ ((univ \ st.perm) \ st.res) ∪ R' := by
    intro i
    simp only [S, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_and, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : i ∈ st.res
      · exact Or.inr (h2 h3)
      · exact Or.inl ⟨h1, h3⟩
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨h1, fun h => absurd h h2⟩
      · exact ⟨hdisjPR i (hR'sub h1), fun _ => h1⟩
  have hbufeq : Sᶜ = ((univ \ st.perm) \ st.res) ∪ R' := by
    ext i; rw [mem_compl]; exact hbuf i
  have hcenter₀ : ∀ u ∈ H, ∀ i ∈ Sep, flip (dir u) u i = u i := by
    intro u hu i hi
    exact flip_apply_ne (by rintro rfl; exact (hdir u hu).1 (hB₁₀ (mem_union_right _ hi))) u
  refine ⟨S, dir, decide (IsEven (bufProj S x₀)), ⟨?_, ?_, ?_, hdirS, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (show r + 9 ≤ B₀.card by rw [hB₀c]; omega).trans (card_le_card hB₀S)
  · have h1 : S.card ≤ T.card := card_le_card hST
    have h2 : T.card ≤ Perm₀.card + 2 * Term.card + Dl.card := hst.card_le
    simp only [Bstar]; omega
  · intro j hj
    exact hB₀S (hB₁₀ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hj⟩)))
  · intro u hu hheavy
    exact (hdir u hu).1 (hB₁₀ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hheavy⟩)))
  · -- separation of the distinguished labels and the centers
    have hSepS : Separates S Dl := hSep.mono (subset_union_right.trans (hB₁₀.trans hB₀S))
    have hcenter : ∀ u ∈ H, ∀ i ∈ Sep, flip (dir u) u i = u i := by
      intro u hu i hi
      exact flip_apply_ne (by rintro rfl; exact (hdir u hu).1 (hB₁₀ (mem_union_right _ hi))) u
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hSepS x hx y hy hxy
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hy
      by_cases hxu : x = u
      · subst hxu
        exact ⟨dir x, hdirS x hu, by rw [flip_apply_self]; cases x (dir x) <;> simp⟩
      · obtain ⟨i, hi, hne⟩ := hSep x hx u (mem_union_left _ (mem_union_left _ hu)) hxu
        exact ⟨i, hB₀S (hB₁₀ (mem_union_right _ hi)), by rw [hcenter u hu i hi]; exact hne⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      by_cases hyu : y = u
      · subst hyu
        exact ⟨dir y, hdirS y hu, by rw [flip_apply_self]; cases y (dir y) <;> simp⟩
      · obtain ⟨i, hi, hne⟩ := hSep y hy u (mem_union_left _ (mem_union_left _ hu)) hyu
        exact ⟨i, hB₀S (hB₁₀ (mem_union_right _ hi)),
          by rw [hcenter u hu i hi]; exact fun h => hne h.symm⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨u', hu', rfl⟩ := mem_image.mp hy
      have huu : u ≠ u' := by rintro rfl; exact hxy rfl
      obtain ⟨i, hi, hne⟩ := hSep u (mem_union_left _ (mem_union_left _ hu)) u'
        (mem_union_left _ (mem_union_left _ hu')) huu
      exact ⟨i, hB₀S (hB₁₀ (mem_union_right _ hi)),
        by rw [hcenter u hu i hi, hcenter u' hu' i hi]; exact hne⟩
  · intro u hu u' hu' heq
    by_contra hne
    obtain ⟨i, hi, h⟩ := hSep u (mem_union_left _ (mem_union_left _ hu)) u'
      (mem_union_left _ (mem_union_left _ hu')) hne
    apply h
    rw [← hcenter₀ u hu i hi, ← hcenter₀ u' hu' i hi, heq]
  · intro u hu
    obtain ⟨h1, h2, h3, h4⟩ := hdir u hu
    exact ⟨h2, h3, h4⟩
  · -- one buffer parity
    have hDlpar : ∀ x ∈ Dl, (IsEven (bufProj S x) ↔ IsEven (bufProj S x₀)) := by
      intro x hx
      rw [bufEven_iff, hbufeq]
      exact hR' x hx
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rw [hDlpar x hx]; simp
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      rw [flip_bufProj_of_mem (hdirS u hu), hDlpar u (mem_union_left _ (mem_union_left _ hu))]
      simp
  · -- no nearly full half-layer at a terminal
    simp only [Fires, not_or, not_exists, not_and, not_le] at hnf
    obtain ⟨hnf₁, hnf₂⟩ := hnf
    intro t ht k hkS e
    have hpar : ∀ y ∈ rowOf S t, ∀ f : Bool,
        ((IsEven (bufProj S y) ↔ f = true) ↔
          (IsEven y ↔ decide (IsEven (baseProj S t) ↔ f = true) = true)) := by
      intro y hy f
      rw [bufEven_iff_isEven_row hy]
      by_cases h1 : IsEven y <;> by_cases h2 : IsEven (baseProj S t) <;> cases f <;>
        simp [h1, h2]
    rcases mem_union.mp ((hbuf k).mp hkS) with hk | hk
    · -- a buffer direction: test 1 did not fire
      have hkT : k ∉ T := by
        simp only [mem_sdiff, mem_univ, true_and] at hk
        simp only [T, mem_union, not_or]; exact hk
      have h1 := hnf₁ t ht k hkT (decide (IsEven (baseProj S t) ↔ e = true))
      refine lt_of_lt_of_le h1 (card_le_card ?_)
      intro y hy
      have hyT := (mem_filter.mp hy).1
      obtain ⟨hyk, hye, hyP⟩ := (mem_filter.mp hy).2
      have hyS : y ∈ rowOf S t := rowOf_anti hST t hyT
      exact mem_filter.mpr ⟨hyS, hyk, (hpar y hyS e).mpr hye, hyP⟩
    · -- a returned reserved direction: test 2 did not fire
      have hkR : k ∈ st.res := hR'sub hk
      by_cases htk : t k = false
      · have h1 := hnf₂ t ht k hkR (decide (IsEven (baseProj S t) ↔ e = true))
        refine lt_of_lt_of_le h1 (card_le_card ?_)
        intro y hy
        simp only [mem_filter] at hy
        obtain ⟨⟨hyT, hye⟩, hyP⟩ := hy
        have hyS : y ∈ rowOf S t := rowOf_anti hST t hyT
        have hyk : y k = false := by
          rw [mem_rowOf] at hyT; rw [hyT k (mem_union_right _ hkR), htk]
        exact mem_filter.mpr ⟨hyS, hyk, (hpar y hyS e).mpr hye, hyP⟩
      · have h1 := hnf₂ t ht k hkR (decide (IsEven (baseProj S t) ↔ (!e) = true))
        refine lt_of_lt_of_le h1 (card_le_card_of_injOn (flip k) ?_ (fun a _ b _ h =>
          flip_injective k h))
        intro y hy
        simp only [coe_filter, mem_filter, Set.mem_ofPred_eq] at hy ⊢
        obtain ⟨⟨hyT, hye⟩, hyP⟩ := hy
        have hyS : y ∈ rowOf S t := rowOf_anti hST t hyT
        have hfS : flip k y ∈ rowOf S t := flip_mem_rowOf hkS hyS
        have hyk : y k = true := by
          rw [mem_rowOf] at hyT; rw [hyT k (mem_union_right _ hkR)]; simpa using htk
        refine ⟨hfS, by rw [flip_apply_self, hyk]; rfl, ?_, ?_⟩
        · rw [flip_bufProj_of_notMem hkS, isEven_flip]
          have := (hpar y hyS (!e)).mpr hye
          cases e <;> simp_all
        · rw [flip_flip]; exact fun h => hyP (origAdj_symm h)

end X1362
