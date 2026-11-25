import X1362.RepairBase
import X1362.RepairLive

/-!
# The baseline on the box chart

`X1362-proof.md` l. 3309–3317. In the box `Q_D □ Q_R` each background
address `b` carries the flat `{b} × Q_R`. Inside each flat pair the
thickening coordinates (a `ThickPairs R h`) and take in every square the
parallel class avoiding the restriction of `P` to the flat (`baseG`). This
gives `boxBase`: every label has exactly `h` baseline neighbours, all in its
own flat, none a pair of `P`. On the live labels `NR \ Int` it lies in the
live graph, and the total deficit of the truncated baseline on the even
shore is at most `h |Int|`.
-/

namespace X1362

open Finset SimpleGraph

variable {D R h : ℕ}

/-- The restriction of a graph on the box to one flat. -/
def flatG (P : SimpleGraph (Cube D × Cube R)) (b : Cube D) : SimpleGraph (Cube R) :=
  P.comap fun y => (b, y)

lemma flatG_matching {P : SimpleGraph (Cube D × Cube R)} (hP : IsMatchingGraph P) (b : Cube D) :
    IsMatchingGraph (flatG P b) := by
  intro x y z h1 h2
  have := hP _ _ _ h1 h2
  exact (Prod.ext_iff.mp this).2

/-- **The box baseline.** -/
def boxBase (tp : ThickPairs R h) (P : SimpleGraph (Cube D × Cube R)) :
    SimpleGraph (Cube D × Cube R) where
  Adj p q := p.1 = q.1 ∧ (baseG tp (flatG P p.1)).Adj p.2 q.2
  symm := ⟨fun p q hpq => ⟨hpq.1.symm, by rw [← hpq.1]; exact hpq.2.symm⟩⟩
  loopless := ⟨fun p hp => (baseG tp (flatG P p.1)).loopless.1 p.2 hp.2⟩

lemma boxBase_le (tp : ThickPairs R h) (P : SimpleGraph (Cube D × Cube R)) :
    boxBase tp P ≤ boxHost D R := by
  intro p q hpq
  rw [boxHost, boxProd_adj]
  right
  exact ⟨baseG_le tp _ hpq.2, hpq.1⟩

lemma boxBase_free (tp : ThickPairs R h) {P : SimpleGraph (Cube D × Cube R)} (hP : IsMatchingGraph P)
    {p q : Cube D × Cube R} (hpq : (boxBase tp P).Adj p q) : ¬ P.Adj p q := by
  have := baseG_free tp (flatG_matching hP p.1) hpq.2
  intro h; apply this
  have e : ((p.1, q.2) : Cube D × Cube R) = q := Prod.ext hpq.1 rfl
  show P.Adj (p.1, p.2) (p.1, q.2)
  rw [e]; exact h

open Classical in
lemma card_boxBase (tp : ThickPairs R h) (P : SimpleGraph (Cube D × Cube R)) (p : Cube D × Cube R) :
    (univ.filter fun q => (boxBase tp P).Adj p q).card = h := by
  refine Eq.trans ?_ (card_baseG tp (flatG P p.1) p.2)
  apply card_bij (fun q _ => q.2)
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; exact hq.2
  · intro q hq q' hq' he
    simp only [mem_filter, mem_univ, true_and] at hq hq'
    exact Prod.ext (hq.1.symm.trans hq'.1) he
  · intro y hy
    refine ⟨(p.1, y), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨rfl, hy⟩

open Classical in
/-- **The truncated baseline on the live labels.** -/
theorem live_base (tp : ThickPairs R h) (P : SimpleGraph (Cube D × Cube R)) (hP : IsMatchingGraph P)
    (col : Cube D × Cube R → Bool) (F : Finset (Cube D)) (Int' : Finset (Cube D × Cube R)) :
    let Lv := (univ.filter fun q : Cube D × Cube R => q.1 ∉ F) \ Int'
    let Bg := (boxBase tp P).comap (Function.Embedding.subtype fun q => q ∈ Lv)
    Bg ≤ (liveG (boxHost D R) P Lv).comap (Function.Embedding.subtype fun q => q ∈ Lv) ∧
    (∀ u, (univ.filter fun v => Bg.Adj u v).card ≤ h) ∧
    (∀ u v, Bg.Adj u v → (u : Cube D × Cube R).1 = (v : Cube D × Cube R).1) ∧
    ∑ u ∈ univ.filter (fun v : {q // q ∈ Lv} => col v = true),
      (h - (univ.filter fun v => Bg.Adj u v).card) ≤ h * Int'.card := by
  intro Lv Bg
  set emb := Function.Embedding.subtype fun q => q ∈ Lv
  -- the baseline neighbours of a live label, inside the box
  have hdegu : ∀ u : {q // q ∈ Lv}, (univ.filter fun v => Bg.Adj u v).card +
      ((univ.filter fun q => (boxBase tp P).Adj u q).filter fun q => q ∈ Int').card = h := by
    intro u
    have hc := card_boxBase tp P u
    have hs := card_filter_add_card_filter_not (s := univ.filter fun q => (boxBase tp P).Adj u q)
      (fun q => q ∈ Int')
    suffices hh : (univ.filter fun v => Bg.Adj u v).card =
        ((univ.filter fun q => (boxBase tp P).Adj u q).filter fun q => q ∉ Int').card by omega
    refine card_bij (fun v _ => (v : Cube D × Cube R)) ?_ ?_ ?_
    · intro v hv
      rw [mem_filter] at hv; rw [mem_filter, mem_filter]
      exact ⟨⟨mem_univ _, hv.2⟩, (mem_sdiff.mp v.2).2⟩
    · intro a _ b _ he; exact Subtype.ext he
    · intro q hq
      simp only [mem_filter, mem_univ, true_and] at hq
      have hu := mem_sdiff.mp u.2
      have hqL : q ∈ Lv := by
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hq.2⟩
        rw [← hq.1.1]; exact (mem_filter.mp hu.1).2
      exact ⟨⟨q, hqL⟩, by rw [mem_filter]; exact ⟨mem_univ _, hq.1⟩, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact ⟨u.2, v.2, boxBase_le tp P huv, boxBase_free tp hP huv⟩
  · intro u; have := hdegu u; omega
  · intro u v huv; exact huv.1
  · -- the deficit: count baseline edges into `Int`
    calc ∑ u ∈ univ.filter (fun v : {q // q ∈ Lv} => col v = true),
          (h - (univ.filter fun v => Bg.Adj u v).card)
        ≤ ∑ u : {q // q ∈ Lv}, ((univ.filter fun q => (boxBase tp P).Adj u q).filter
            fun q => q ∈ Int').card := by
          refine (sum_le_sum fun u _ => ?_).trans (sum_le_sum_of_subset (subset_univ _))
          have := hdegu u; omega
      _ ≤ ∑ u : Cube D × Cube R, ((univ.filter fun q => (boxBase tp P).Adj u q).filter
            fun q => q ∈ Int').card := by
          rw [Finset.sum_coe_sort Lv (fun u => ((univ.filter fun q => (boxBase tp P).Adj u q).filter
            fun q => q ∈ Int').card)]
          exact sum_le_sum_of_subset (subset_univ _)
      _ = ∑ v ∈ Int', (univ.filter fun u => (boxBase tp P).Adj v u).card := by
          simp only [filter_filter, card_eq_sum_ones, sum_filter]
          rw [sum_comm]
          rw [← sum_filter_add_sum_filter_not univ (fun v => v ∈ Int')]
          rw [sum_eq_zero (s := univ.filter fun v => v ∉ Int') (fun v hv => by
            apply sum_eq_zero; intro u _; rw [if_neg]; rintro ⟨-, h'⟩; exact (mem_filter.mp hv).2 h')]
          rw [add_zero]
          have : univ.filter (fun v => v ∈ Int') = Int' := by ext; simp
          rw [this]
          apply sum_congr rfl; intro v hv; apply sum_congr rfl; intro u _
          by_cases ha : (boxBase tp P).Adj u v
          · rw [if_pos ⟨ha, hv⟩, if_pos ha.symm]
          · rw [if_neg (fun h' => ha h'.1), if_neg (fun h' => ha h'.symm)]
      _ = h * Int'.card := by
          rw [sum_congr rfl fun v _ => card_boxBase tp P v, sum_const, smul_eq_mul, mul_comm]

end X1362
