import X1362.Tough

/-!
# The directed finish

`directed-finish.md` l. 1–206. The input:
* surviving rows `Q_d \ U` of `Q_d □ Q_m`, with at most two deleted labels
  `A x` per surviving row, balanced in parity and in every inner phase;
* a pairing `P` of the live labels;
* the row certificate;
* bounded outer prescribed densities;
* the numerical conditions, all stated as hypotheses.

The output is a companion of `P` in the box. The steps:
* routing on the kept interfaces (`finish_oracle`);
* planning (`request_planG`);
* simultaneous choice (`choose_finish`);
* realization (`realize_moments`, `realize_supp`, `realize_card`);
* a Win tree (`surv_tree`);
* splicing with secondary cells and Theorem 11 (`cell_splice`);
* expansion.
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

lemma hammingDist_le_of_rowOf {B : Finset (Fin m)} {ζ w w' : Cube m}
    (hw : w ∈ rowOf Bᶜ ζ) (hw' : w' ∈ rowOf Bᶜ ζ) : hammingDist w w' ≤ B.card := by
  classical
  unfold hammingDist
  apply card_le_card
  intro i hi
  have hne := (mem_filter.mp hi).2
  by_contra hB
  have h1 := (mem_rowOf.mp hw) i (by simpa using hB)
  have h2 := (mem_rowOf.mp hw') i (by simpa using hB)
  exact hne (h1.trans h2.symm)

/-- The embedding of the surviving rows into the box. -/
def survEmb (U : Finset (Cube d)) : SurvRow U × Cube m ↪ Cube d × Cube m :=
  ⟨fun p => (p.1.1, p.2), fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) h.2⟩

lemma liveSet_survEmb (U : Finset (Cube d)) (D : Cube d → Finset (Cube m)) :
    (liveSet (fun c : SurvRow U => D c.1) univ).map (survEmb U) = liveU U D := by
  ext ⟨x, w⟩
  simp only [mem_map, mem_liveSet, mem_univ, true_and, mem_liveU, survEmb, Function.Embedding.coeFn_mk,
    Prod.exists]
  constructor
  · rintro ⟨c, w', hw', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨c.2, hw'⟩
  · rintro ⟨hx, hw⟩
    exact ⟨⟨x, hx⟩, w, hw, rfl⟩

open Classical in
/-- **The directed finish** (`directed-finish.md`). -/
theorem directed_finish (hBB : BonamiBeckner) (hHax : HaxellIT) (hWin : WinTree) (h11 : Theorem11) :
    ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (d m : ℕ) (U : Finset (Cube d)) (A : Cube d → Finset (Cube m))
      (P : SimpleGraph (Cube d × Cube m)), IsPairingOn (liveU U A) P →
      (∀ x, x ∉ U → (A x).card ≤ 2) →
      (∀ k, ∑ x : SurvRow U, rowMoment x.1 (A x.1) k = 0) →
      ∀ (a₀ γ : ℝ) (sc M Kc Atot ρ Δ L Rep T₀ : ℕ) (B : Finset (Fin m)),
      (∀ X : Finset (Cube d), Disjoint X U → X.card ≤ sc → a₀ * d * X.card ≤ survBdry U X) →
      (∀ i : Fin d, (16 * pairsDir P i : ℝ) ≤ β * 2 ^ d * 2 ^ m) →
      1 ≤ d → 4 ≤ m → U.card + 2 ≤ 2 ^ d →
      28 ≤ a₀ * d → 28 ≤ γ * d → 0 < γ → 0 < a₀ → a₀ ≤ 1 →
      Real.logb 2 M ≤ (1 - γ) * d → 28 * sc + 2 * d * U.card ≤ γ * d * sc →
      2 ≤ Kc * a₀ → 2 ≤ Kc * γ →
      (Atot : ℝ) ≤ 2 * Kc * (M / (2 * Real.pi * √d) - U.card) →
      2 * ∑ x : SurvRow U, (A x.1).card ≤ Atot →
      L = 2 * (Kc * 2 + 2) + 8 * (Kc * 8 + 8) → Rep = L + 2 →
      T₀ = 2 + 2 * (L + 2 * m * Rep) + 4 * Δ →
      64 * (16 * (L + 2 * m * Rep) * (hball (fun _ : Fin m => false) ρ).card + 4) ≤ 2 ^ m →
      2 * d * U.card ≤ sc → 3 ≤ Δ → 2 + 1 / a₀ ≤ (Δ : ℝ) - 2 →
      B.card ≤ ρ → 16 < B.card → C * (3 * √((Bᶜ).card + 1) + Real.log (T₀ + 2)) ≤ B.card →
      T₀ + 4 ≤ 2 ^ m → 2 * T₀ < 2 ^ (Bᶜ).card →
      ∃ F, IsCompanionOn (boxHost d m) (liveU U A) P F := by
  classical
  obtain ⟨β, hβ, horacle⟩ := finish_oracle hBB
  obtain ⟨C, hC, hsplice⟩ := cell_splice h11
  refine ⟨β, hβ, C, hC, ?_⟩
  intro d m U A P hP hA2 hsum a₀ γ sc M Kc Atot ρ Δ L Rep T₀ B hcert hdens hd hm4 hUlt
    ha0 hγd hγ ha0p ha1 hM hUsc hK1 hK2 hlarge hAt hL hRep hT₀ hroom hU2 hΔ3 hka hBρ hB16 hℓ hT4 hcells
  have hPm := hP.isMatchingGraph
  set mk : Cube d → Option (Fin m) := fun x => markAxis15 (P.comap (rowEmb x)) with hmkdef
  have hRm2 := blockG_vertex_le (by omega) hPm mk
  have hRm3 : ∀ i : Fin d, ((univ.filter fun x => (blockG P mk).Adj x (flip i x)).card : ℝ) ≤ β * 2 ^ d := by
    intro i
    have h1 := blockG_dir_le (P := P) mk i
    have h2 : ((univ.filter fun x => (blockG P mk).Adj x (flip i x)).card : ℝ) * 2 ^ m ≤ 16 * pairsDir P i := by
      exact_mod_cast h1
    have h3 := hdens i
    have hpos : (0 : ℝ) < 2 ^ m := by positivity
    nlinarith
  have hO := horacle d hd U (blockG P mk) (blockG_le P mk) hRm2 hRm3 a₀ γ sc M Kc Atot hcert ha0 hγd hγ
    ha0p hM hUsc hK1 hK2 hlarge
  -- the surviving rows
  have hcard2 : 2 ≤ Fintype.card (SurvRow U) := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    omega
  obtain ⟨x₀⟩ : Nonempty (SurvRow U) := Fintype.card_pos_iff.mp (by omega)
  haveI : Inhabited (SurvRow U) := ⟨x₀⟩
  -- planning
  obtain ⟨c, X, hcG, hpar, hmark, -, -, hload⟩ := request_planG hO hcard2 (r := 1)
    (fun x k => rowMoment x.1 (A x.1) k) (fun x => (A x.1).card) (fun x => hA2 x.1 x.2)
    (fun x k => abs_rowMoment_le x.1 (A x.1) k) hAt (fun x k => even_rowMoment_add x.1 (A x.1) k)
    hsum (fun x => mk x.1) (fun _ => false)
  have hload' : ∀ x, loadG c x ≤ L := by intro x; have := hload x; omega
  have hkept : ∀ x y t, 0 < c x y t → (keptG U (blockG P mk)).Adj x y := fun x y t h => (hcG x y t h).1
  -- the simultaneous choice
  obtain ⟨f, hcand, hf⟩ := choose_finish (Rep := Rep) hHax hm4 (by omega) P hPm A hA2 (fun x => rfl) hkept L hload' ρ
    hroom
  have hRep' : ∀ x : SurvRow U, (A x.1).card + loadG c x ≤ 2 * Rep := by
    intro x; have := hA2 x.1 x.2; have := hload' x; omega
  have hbal := realize_moments hkept hcand hf hpar (fun x j hj => hmark x j hj) hRep'
  obtain ⟨hS, hunm, hcell⟩ := realize_supp hP hkept hcand hf
  have hcardD := realize_card (A := A) (f := f) hload'
  set P₀ := suppressed (liveU U A) P (realJ A f)
  have hP₀ : IsPairingOn (liveU U (newDel A f)) P₀ := by rw [← hunm]; exact hS.suppressed_isPairing
  -- the tree
  obtain ⟨T, hTle, hTtree, hTdeg⟩ := surv_tree hWin hd U (by omega) ha0p ha1 hcert hU2 Δ hΔ3 hka
  -- the row splice
  set F : SurvRow U → Finset (Cube m) := fun c => newDel A f c.1
  have hFadm : ∀ c, cellAdm B T₀ (fun _ : SurvRow U => Δ) c 0 (F c) := by
    intro c
    refine ⟨Nat.zero_le _, hbal c, fun ζ => ?_, ?_⟩
    · set S := univ.filter fun w : Cube m => w ∈ rowOf Bᶜ ζ
      have hdiam : ∀ a ∈ S, ∀ b ∈ S, hammingDist a b ≤ ρ := by
        intro a ha b hb
        exact (hammingDist_le_of_rowOf (mem_filter.mp ha).2 (mem_filter.mp hb).2).trans hBρ
      have h1 := hcell c.1 S hdiam
      have hsub : (F c).filter (fun w => w ∈ rowOf Bᶜ ζ) ⊆ A c.1 ∪ ((newDel A f c.1 \ A c.1) ∩ S) := by
        intro w hw
        obtain ⟨hwF, hwr⟩ := mem_filter.mp hw
        by_cases hA : w ∈ A c.1
        · exact mem_union_left _ hA
        · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hwF, hA⟩, mem_filter.mpr ⟨mem_univ _, hwr⟩⟩)
      have := card_le_card hsub
      have := card_union_le (A c.1) ((newDel A f c.1 \ A c.1) ∩ S)
      have := hA2 c.1 c.2
      omega
    · have := hcardD c.1; have := hA2 c.1 c.2; simp only [F]; omega
  have hdegT : ∀ c, (univ.filter fun d' => T.Adj c d').card ≤ Δ := by
    intro c
    have h := hTdeg c
    have e : (T.neighborSet c).ncard = (univ.filter fun d' => T.Adj c d').card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext d'; simp
    omega
  have hmap := liveSet_survEmb (m := m) U (newDel A f)
  have hL0 : IsPairingOn ((liveSet F univ).map (survEmb U)) P₀ := by rw [hmap]; exact hP₀
  obtain ⟨C', hC'⟩ := hsplice m B T₀ T (fun _ => Δ) hℓ hT4 hB16 hcells hTtree.1 hdegT F hFadm
    _ (isPairingOn_comap hL0)
  have hcomp := companion_map (survEmb U) (rowHost T m) (boxHost d m) (by
    rintro ⟨a, w⟩ ⟨b, w'⟩ (⟨hab, hw⟩ | ⟨hab, hw⟩)
    · simp only at hab hw; subst hab
      exact boxProd_adj.mpr (Or.inr ⟨hw, rfl⟩)
    · simp only at hab hw; subst hw
      exact boxProd_adj.mpr (Or.inl ⟨hTle hab, rfl⟩)) hL0 hC'
  rw [hmap, ← hunm] at hcomp
  exact ⟨_, hS.expand hcomp⟩

end X1362
