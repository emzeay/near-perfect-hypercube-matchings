import X1362.T14Aux
import X1362.T14Loc2
import X1362.SmallSide

/-!
# Growth of the good stars

`X1362-proof.md` l. 2276–2283. Every active transverse incidence of a good
source enters `B`, and at most `θd` incidences per source are erased. By
`star_growth` in each slab (tags of the good sources against tags of `B`),
`(1 + D/(2d) - 4θ)|G| ≤ |B|` when `log₂ |G ∪ B| ≤ d - D/2` in each slab
(**`good_growth`**).
-/

namespace X1362

open Finset Real

variable {d : ℕ}

namespace ErasedChart

variable {C : ErasedChart d} {ev : Lab d → Prop} {X Y A B : Finset (Lab d)}

lemma card_image_slab (S : Finset (Lab d)) (s : Bool) : ((slab S s).image Prod.snd).card = (slab S s).card := by
  apply card_image_of_injOn
  intro a ha b hb h
  exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h

lemma mem_image_slab {S : Finset (Lab d)} {s : Bool} {t : Cube d} :
    t ∈ (slab S s).image Prod.snd ↔ (s, t) ∈ S := by
  constructor
  · intro h; obtain ⟨v, hv, rfl⟩ := mem_image.mp h
    have := (mem_filter.mp hv).2
    rw [show v = (s, v.2) from Prod.ext this rfl] at hv
    exact (mem_filter.mp hv).1
  · intro h; exact mem_image.mpr ⟨(s, t), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

open Classical in
/-- **Growth of the good stars.** -/
theorem good_growth (hN : C.NormCut ev X Y A B) {θ D : ℝ} (hθ0 : 0 ≤ θ)
    (hρ : ∀ v, C.Act v → (C.rho v : ℝ) ≤ θ * d) (hd : 0 < d) (hD0 : 0 ≤ D) (hDd : D ≤ d)
    (hlog : ∀ s : Bool, logb 2 (((slab (A.filter fun a => C.Good B a) s).card : ℝ) + (slab B s).card) ≤ d - D / 2) :
    (1 + D / (2 * d) - 4 * θ) * (A.filter fun a => C.Good B a).card ≤ B.card := by
  set G := A.filter fun a => C.Good B a
  have hslab : ∀ s : Bool, (1 + D / (2 * d)) * (slab G s).card - 4 * (θ * d * (slab G s).card) / d ≤
      (slab B s).card := by
    intro s
    set S := (slab G s).image Prod.snd
    set T := (slab B s).image Prod.snd
    have hS := card_image_slab G s
    have hT := card_image_slab B s
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have a1 := mem_image_slab.mp h1; have a2 := mem_image_slab.mp h2
      have e1 := (hN.hA _ (mem_filter.mp a1).1).2
      have e2 := (hN.hB _ a2).2
      exact e2 e1
    have hinc : (d : ℝ) * S.card - θ * d * (slab G s).card ≤ eST S T := by
      have : ∀ t ∈ S, (d : ℝ) - θ * d ≤ ((univ.filter fun i : Fin d => flip i t ∈ T).card : ℝ) := by
        intro t ht
        have hg := mem_image_slab.mp ht
        have hgA := (mem_filter.mp hg).1
        have hgG := (mem_filter.mp hg).2
        have hsub : (univ.filter fun i : Fin d => flip i t ∉ C.Om) ⊆ univ.filter fun i : Fin d => flip i t ∈ T := by
          intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi ⊢
          rw [mem_image_slab]
          exact hN.close _ hgA hgG _ ⟨some i, rfl⟩ hi
        have hc := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i => flip i t ∈ C.Om)
        rw [card_univ, Fintype.card_fin] at hc
        have h1 := hρ (s, t) (hN.hA _ hgA).1
        have h2 := card_le_card hsub
        have : ((univ.filter fun i : Fin d => flip i t ∈ C.Om).card : ℝ) = C.rho (s, t) := rfl
        have h3 : ((univ.filter fun i : Fin d => flip i t ∉ C.Om).card : ℝ) + C.rho (s, t) = d := by
          rw [← this]; exact_mod_cast (by omega : _ = d)
        have : ((univ.filter fun i : Fin d => flip i t ∉ C.Om).card : ℝ) ≤
            (univ.filter fun i : Fin d => flip i t ∈ T).card := by exact_mod_cast h2
        linarith
      have := sum_le_sum this
      simp only [sum_const, nsmul_eq_mul] at this
      unfold eST; push_cast
      rw [hS] at this ⊢
      nlinarith
    have hb0 : 0 ≤ θ * d * (slab G s).card := by positivity
    have hg := star_growth S T hdisj hb0 hd hD0 hDd (by rw [hS] at hinc ⊢; exact hinc)
      (by rw [hS, hT]; exact hlog s)
    rw [hS, hT] at hg
    exact hg
  have hG : (G.card : ℝ) = (slab G false).card + (slab G true).card := by
    rw [← Nat.cast_add]; congr 1
    rw [← card_filter_add_card_filter_not (s := G) (fun v => v.1 = false)]
    congr 2; ext v; simp [slab]
  have hB : (B.card : ℝ) = (slab B false).card + (slab B true).card := by
    rw [← Nat.cast_add]; congr 1
    rw [← card_filter_add_card_filter_not (s := B) (fun v => v.1 = false)]
    congr 2; ext v; simp [slab]
  have h0 := hslab false
  have h1 := hslab true
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd
  have e : ∀ s : Bool, 4 * (θ * d * (slab G s).card) / d = 4 * θ * (slab G s).card := by
    intro s; field_simp
  rw [e] at h0 h1
  rw [hG, hB]
  nlinarith

end ErasedChart

end X1362
