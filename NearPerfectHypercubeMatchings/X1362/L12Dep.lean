import X1362.L12Expo

/-!
# Dependency degrees of sampler tests

`X1362-proof.md` l. 2641–2672. A seed `z` is read by the exposure of `y` only
when `y` is a descendant of `z` within `W = 4L + 3` generations; with at most
`c` children per vertex there are at most `(c+1)^W` such `y` (`card_desc_le`).
Hence a test on `N` meets at most `|N|(W+1)(c+1)^W τ` other tests when every
vertex lies in at most `τ` test supports (**`card_depNbr_le`**).
-/

namespace X1362

open Finset

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

open Classical in
/-- Descendants within `k` generations. -/
noncomputable def desc (k : ℕ) (z : V) : Finset V := univ.filter fun y => z ∈ insert y (F.ancK k y)

open Classical in
lemma desc_succ (k : ℕ) (z : V) : F.desc (k + 1) z ⊆ F.desc k z ∪ (F.desc k z).biUnion F.ch := by
  intro y hy
  simp only [desc, mem_filter, mem_univ, true_and, mem_insert] at hy
  rcases hy with rfl | hy
  · exact mem_union_left _ (by simp [desc])
  · simp only [ancK] at hy
    split at hy
    · simp at hy
    · rename_i u hu
      rcases mem_insert.mp hy with rfl | hy'
      · refine mem_union_right _ (mem_biUnion.mpr ⟨z, by simp [desc], mem_filter.mpr ⟨mem_univ _, hu⟩⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨u, ?_, mem_filter.mpr ⟨mem_univ _, hu⟩⟩)
        simp only [desc, mem_filter, mem_univ, true_and, mem_insert]; exact Or.inr hy'

lemma card_desc_le {c : ℕ} (hc : ∀ u, (F.ch u).card ≤ c) : ∀ k z, (F.desc k z).card ≤ (c + 1) ^ k := by
  classical
  intro k
  induction k with
  | zero =>
    intro z
    have : F.desc 0 z ⊆ {z} := by
      intro y hy; simp only [desc, ancK, mem_filter, mem_univ, true_and] at hy; simp_all
    simpa using card_le_card this
  | succ k ih =>
    intro z
    refine (card_le_card (F.desc_succ k z)).trans ((card_union_le _ _).trans ?_)
    have h2 : ((F.desc k z).biUnion F.ch).card ≤ (F.desc k z).card * c :=
      card_biUnion_le.trans (by rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun u _ => hc u)
    have := ih z
    calc (F.desc k z).card + ((F.desc k z).biUnion F.ch).card ≤ (F.desc k z).card * (c + 1) := by
          rw [mul_add, mul_one]; omega
      _ ≤ (c + 1) ^ k * (c + 1) := Nat.mul_le_mul_right _ this
      _ = (c + 1) ^ (k + 1) := by ring

lemma card_vbl_le (L : ℕ) (N : Finset V) : (F.vbl L N).card ≤ N.card * (4 * L + 4) := by
  unfold vbl
  refine card_biUnion_le.trans ?_
  calc ∑ y ∈ N, (insert y (F.ancK (4 * L + 3) y)).card ≤ ∑ y ∈ N, (4 * L + 4) :=
        sum_le_sum fun y _ => (card_insert_le _ _).trans (by have := F.card_ancK (4 * L + 3) y; omega)
    _ = N.card * (4 * L + 4) := by rw [sum_const, smul_eq_mul]

open Classical in
/-- **The dependency degree of a test.** -/
theorem card_depNbr_le {L c τ : ℕ} (hc : ∀ u, (F.ch u).card ≤ c) {I : Type} [Fintype I] [DecidableEq I]
    (N : I → Finset V) (hτ : ∀ y, (univ.filter fun j => y ∈ N j).card ≤ τ) (k : I) :
    (depNbr (fun k => F.vbl L (N k)) k).card ≤ (N k).card * (4 * L + 4) * ((c + 1) ^ (4 * L + 3) * τ) := by
  have hsub : depNbr (fun k => F.vbl L (N k)) k ⊆
      (F.vbl L (N k)).biUnion fun z => (F.desc (4 * L + 3) z).biUnion fun y => univ.filter fun j => y ∈ N j := by
    intro j hj
    obtain ⟨-, hnd⟩ := (mem_filter.mp hj).2
    obtain ⟨z, hzj, hzk⟩ := not_disjoint_iff.mp hnd
    obtain ⟨y, hy, hzy⟩ := mem_biUnion.mp hzj
    refine mem_biUnion.mpr ⟨z, hzk, mem_biUnion.mpr ⟨y, ?_, mem_filter.mpr ⟨mem_univ _, hy⟩⟩⟩
    simp only [desc, mem_filter, mem_univ, true_and]; exact hzy
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ z ∈ F.vbl L (N k), ((F.desc (4 * L + 3) z).biUnion fun y => univ.filter fun j => y ∈ N j).card
      ≤ ∑ z ∈ F.vbl L (N k), ((c + 1) ^ (4 * L + 3) * τ) := by
        refine sum_le_sum fun z _ => card_biUnion_le.trans ?_
        calc ∑ y ∈ F.desc (4 * L + 3) z, (univ.filter fun j => y ∈ N j).card
            ≤ ∑ y ∈ F.desc (4 * L + 3) z, τ := sum_le_sum fun y _ => hτ y
          _ = (F.desc (4 * L + 3) z).card * τ := by rw [sum_const, smul_eq_mul]
          _ ≤ (c + 1) ^ (4 * L + 3) * τ := Nat.mul_le_mul_right _ (F.card_desc_le hc _ z)
    _ = (F.vbl L (N k)).card * ((c + 1) ^ (4 * L + 3) * τ) := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (F.card_vbl_le L (N k))

open Classical in
/-- **All local tests at once** (symmetric local lemma). -/
theorem sampler_tests_symm (hI : F.Indep) {x : V → ℝ} {c : ℝ} (hx : F.Params x c) (L : ℕ)
    {I : Type} [Fintype I] [DecidableEq I] (N : I → Finset V) (a : I → V → ℝ) (A : I → ℝ)
    (hA : ∀ k y, |a k y| ≤ A k) (hA0 : ∀ k, 0 < A k) (hN : ∀ k, (N k).Nonempty)
    (tol : I → ℝ) (htol : ∀ k, 0 < tol k) {qb : ℝ} {Dg : ℕ}
    (hdeg : ∀ k, (depNbr (fun k => F.vbl L (N k)) k).card ≤ Dg)
    (hq : ∀ k, 2 * Real.exp (-2 * tol k ^ 2 / (A k ^ 2 * (8 * L + 8) ^ 2 * (F.vbl L (N k)).card)) ≤ qb)
    (hqD : Real.exp 1 * qb * ((Dg : ℝ) + 2) ≤ 1) :
    ∃ ω : V → Option V, ∀ k, |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))| ≤ tol k := by
  have hp0 : ∀ i o, 0 ≤ F.plaw x i o := fun i o => plaw_nonneg hx i o
  have hp1 : ∀ i, ∑ o, F.plaw x i o = 1 := fun i => plaw_sum i
  set E : I → (V → Option V) → Prop := fun k ω =>
    tol k < |F.test L (N k) (a k) ω - pE (F.plaw x) (F.test L (N k) (a k))|
  have hdet : ∀ k, DetBy (F.vbl L (N k)) (E k) := by
    intro k ω z o hz
    simp only [E, F.test_depOn hI L (N k) (a k) ω z o hz]
  obtain ⟨ω, hω⟩ := lll_symm (p := F.plaw x) (E := E) (vbl := fun k => F.vbl L (N k)) hp0 hp1 hdet hdeg
    (fun k => (F.test_tail hI hx L (N k) (a k) (hA k) (hA0 k) (hN k) (htol k)).trans (hq k)) hqD
  exact ⟨ω, fun k => not_lt.mp (hω k)⟩

end RForest

end X1362
