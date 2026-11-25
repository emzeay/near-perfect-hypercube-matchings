import X1362.PathSplice1

/-!
# The path case of tree splicing

`tree-splice.md` l. 88–96. Take a path of phase-balanced, purely deleted
rows, each allowed up to two additional groups (one per incident interface),
with at most `2R` deletions per row including the groups, and
`m ≥ 64R + 256`. The row tree is then pairing-Hamiltonian. Root selection
uses the whole row.
-/

namespace X1362

open SimpleGraph Finset

variable {m : ℕ}

lemma phaseBal_union {F G : Finset (Cube m)} (hF : PhaseBal F) (hG : PhaseBal G)
    (hd : Disjoint F G) : PhaseBal (F ∪ G) := by
  classical
  refine ⟨?_, fun j e => ?_⟩
  · rw [filter_union, filter_union, card_union_of_disjoint (disjoint_filter_filter hd),
      card_union_of_disjoint (disjoint_filter_filter hd), hF.1, hG.1]
  · rw [filter_union, filter_union, card_union_of_disjoint (disjoint_filter_filter hd),
      card_union_of_disjoint (disjoint_filter_filter hd), hF.2 j e, hG.2 j e]

lemma outEven_of_false {j : Fin m} {w : Cube m} (h : w j = false) : outEven j w ↔ IsEven w := by
  unfold outEven
  rw [show Function.update w j false = w by funext k; by_cases hk : k = j <;> simp_all]

/-- The group of two opposite-phase roots is phase-balanced and has four
labels. -/
lemma group_phaseBal {j : Fin m} {w₁ w₂ : Cube m} (hj₁ : w₁ j = false) (hj₂ : w₂ j = false)
    (he₁ : IsEven w₁) (he₂ : ¬ IsEven w₂) :
    PhaseBal (rootGroup w₁ (flip j w₁) w₂ (flip j w₂)) ∧
      (rootGroup w₁ (flip j w₁) w₂ (flip j w₂)).card = 4 := by
  classical
  have hd : w₁ ≠ w₂ := fun h => he₂ (h ▸ he₁)
  have hph : outEven j w₁ ↔ ¬ outEven j w₂ := by
    rw [outEven_of_false hj₁, outEven_of_false hj₂]; tauto
  obtain ⟨h4, h2, hph2⟩ := balanced_group hj₁ hj₂ hph hd
  refine ⟨⟨?_, fun i e => by rw [hph2, hph2]⟩, h4⟩
  have := card_filter_add_card_filter_not (s := rootGroup w₁ (flip j w₁) w₂ (flip j w₂))
    (fun x => IsEven x)
  omega

/-- Admissibility for the path case: at most two groups, phase balance, and
room for the remaining groups within `2R` deletions. -/
def pathAdm (R : ℕ) {ι : Type*} : ι → ℕ → Finset (Cube m) → Prop :=
  fun _ g F => g ≤ 2 ∧ PhaseBal F ∧ F.card + 4 * (2 - g) ≤ 2 * R

lemma two_pow_big {R : ℕ} (hm : 64 * R + 256 ≤ m) : 4 * R + 8 < 2 ^ (m - 3) := by
  have h1 : m - 3 < 2 ^ (m - 3) := Nat.lt_two_pow_self
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pathAdm_rowGood (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {R : ℕ}
    (hm : 64 * R + 256 ≤ m) : RowGood (pathAdm (m := m) R (ι := ι)) := by
  classical
  intro a g F ⟨hg, hbal, hcard⟩
  have hF : F.card ≤ 2 * R := by omega
  have hU : (univ \ F).card = 2 ^ m - F.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_cube]
  have hbig := two_pow_big hm
  have h3 : 2 ^ (m - 3) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨by omega, ?_, phaseBal_row hFink hFM F hbal hF hm⟩
  rw [hU]
  have hFe : Even F.card := by
    have := card_filter_add_card_filter_not (s := F) (fun x => IsEven x)
    exact ⟨(F.filter fun x => IsEven x).card, by rw [← this, hbal.1]⟩
  have hme : Even (2 ^ m) := (Nat.even_pow' (by omega)).mpr even_two
  exact (Nat.even_sub (by have := card_le_card (subset_univ F); rw [card_cube] at this; exact this)).mpr
    ⟨fun _ => hFe, fun _ => hme⟩

theorem pathAdm_sel {Tr : SimpleGraph ι} {R : ℕ} (hm : 64 * R + 256 ≤ m) :
    SelProp Tr (pathAdm (m := m) R (ι := ι)) (fun _ => 2) := by
  classical
  intro a b _ F g hF hga hgb A B _ _ _ PA PB hPA hPB
  have hm16 : 16 < (univ : Finset (Fin m)).card := by rw [card_univ, Fintype.card_fin]; omega
  obtain ⟨-, -, hFa⟩ := hF a
  obtain ⟨-, -, hFb⟩ := hF b
  have hD : ((F a ∪ F b).filter fun w => w ∈ rowOf (univ : Finset (Fin m))ᶜ (fun _ => false)).card
      ≤ 4 * R := by
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_); omega
  have hroom : 4 * R + 2 < 2 ^ ((univ : Finset (Fin m)).card - 3) := by
    rw [card_univ, Fintype.card_fin]; have := two_pow_big hm; omega
  obtain ⟨j, -, w₁, w₂, -, -, hj₁, hj₂, he₁, he₂, hlive, hfa₁, hfa₂, hfb₁, hfb₂, hacA, hacB⟩ :=
    local_roots hPA.isMatchingGraph hPB.isMatchingGraph a b univ (fun _ => false) hm16
      (F a ∪ F b) hD hroom
  obtain ⟨hGbal, hG4⟩ := group_phaseBal hj₁ hj₂ he₁ he₂
  have hd : w₁ ≠ w₂ := fun h => he₂ (h ▸ he₁)
  have hdist : w₁ ≠ w₂ ∧ w₁ ≠ flip j w₂ ∧ flip j w₁ ≠ w₂ ∧ flip j w₁ ≠ flip j w₂ :=
    ⟨hd, flip_ne_of_false hj₁ hj₂, fun h => flip_ne_of_false hj₂ hj₁ h.symm,
      fun h => hd (flip_injective j h)⟩
  have hliveA : ∀ w ∈ rootGroup w₁ (flip j w₁) w₂ (flip j w₂), w ∉ F a :=
    fun w hw h => hlive w hw (mem_union_left _ h)
  have hliveB : ∀ w ∈ rootGroup w₁ (flip j w₁) w₂ (flip j w₂), w ∉ F b :=
    fun w hw h => hlive w hw (mem_union_right _ h)
  have hadm : ∀ c, g c + 1 ≤ 2 → (∀ w ∈ rootGroup w₁ (flip j w₁) w₂ (flip j w₂), w ∉ F c) →
      pathAdm R c (g c + 1) (F c ∪ rootGroup w₁ (flip j w₁) w₂ (flip j w₂)) := by
    intro c hgc hl
    obtain ⟨-, hbal, hcard⟩ := hF c
    have hdj : Disjoint (F c) (rootGroup w₁ (flip j w₁) w₂ (flip j w₂)) :=
      Finset.disjoint_left.mpr fun w hw hwG => hl w hwG hw
    refine ⟨hgc, phaseBal_union hbal hGbal hdj, ?_⟩
    rw [card_union_of_disjoint hdj, hG4]; omega
  exact ⟨w₁, flip j w₁, w₂, flip j w₂, ⟨adj_flip j w₁, adj_flip j w₂, hdist, hliveA, hliveB,
    ⟨hfa₁, hfa₂⟩, ⟨hfb₁, hfb₂⟩, hacA, hacB, hadm a hga hliveA, hadm b hgb hliveB⟩⟩

open Classical in
/-- **The path case of tree splicing** (`tree-splice.md` l. 88–96): rows
along a connected interface graph of maximum degree two (a path), each with a
phase-balanced deleted set of at most `2R - 8` labels, form a
pairing-Hamiltonian host when `m ≥ 64R + 256`. -/
theorem path_splice (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault)
    {Tr : SimpleGraph ι} (hTr : Tr.Connected)
    (hdeg : ∀ c, (univ.filter fun d => Tr.Adj c d).card ≤ 2) {R : ℕ} (hm : 64 * R + 256 ≤ m)
    (F : ι → Finset (Cube m)) (hbal : ∀ c, PhaseBal (F c)) (hcard : ∀ c, (F c).card + 8 ≤ 2 * R)
    (P : SimpleGraph (ι × Cube m)) (hP : IsPairingOn (liveSet F univ) P) :
    ∃ C, IsCompanionOn (rowHost Tr m) (liveSet F univ) P C :=
  lemma10_tree (pathAdm_rowGood hFink hFM hm) (pathAdm_sel hm) hTr hdeg F
    (fun c => ⟨by omega, hbal c, by have := hcard c; omega⟩) P hP

end X1362
