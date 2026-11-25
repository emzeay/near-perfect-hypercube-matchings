import X1362.ChartPay
import X1362.ClassAssign

/-!
# Survivor assembly, part 1: the source classes and the minimizing set

`X1362-proof.md` l. 3036–3064. A source class is one slab `s` and one parity
`p` of labels (`SrcCls s p`, a subtype). The capped capacity of a set of
sources of a class in the intact transverse chart is the capped cube
capacity of its tags (`gT_cls_eq`), so the intact chart pays for every small
source set (`cls_pays`), and `exists_minZ` gives the minimizing set `Z` of the
class with its size and increment bounds (**`choose_Z`**).
-/

namespace X1362

open Finset

variable {d : ℕ}

/-- The labels of one slab and parity. -/
abbrev SrcCls (d : ℕ) (s : Bool) (p : ZMod 2) : Type := {v : Lab d // v.1 = s ∧ lpar v = p}

/-- Transverse adjacency from a class source. -/
def adjC {s : Bool} {p : ZMod 2} (x : SrcCls d s p) (y : Lab d) : Prop := adjT x.1 y

open Classical in
lemma gT_cls_eq {s : Bool} {p : ZMod 2} {κ u : ℝ} (Tb : Finset (Lab d)) (S : Finset (SrcCls d s p)) :
    gT (adjC (s := s) (p := p)) κ u Tb S = gT (adjT (d := d)) κ u Tb (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  unfold gT adjC
  apply sum_congr rfl; intro y _
  congr 2
  rw [Finset.filter_map, card_map]
  rfl

open Classical in
/-- **The intact chart pays for a class.** -/
theorem cls_pays (hd : 1 ≤ d) {s : Bool} {p : ZMod 2} (S : Finset (SrcCls d s p)) {κ u dem γ : ℝ}
    (hκ : 0 < κ) (hu : 0 < u) (hdem : 0 ≤ dem)
    (hlog : Real.logb 2 (S.card * (1 + dem / u)) ≤ d - γ)
    (hnum : dem ≤ κ * (d - (1 + dem / u) * (d - γ) / 2)) :
    dem * S.card ≤ gT (adjC (s := s) (p := p)) κ u ∅ S := by
  rw [gT_cls_eq]
  have := chart_pays hd (S := S.map ⟨Subtype.val, Subtype.val_injective⟩) (s := s) (p := p)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := mem_map.mp hx; exact y.2) hκ hu hdem
    (by rw [card_map]; exact hlog) hnum
  rwa [card_map] at this

open Classical in
/-- **The minimizing set of a class.** -/
theorem choose_Z (hd : 1 ≤ d) (s : Bool) (p : ZMod 2) {κ u e γ : ℝ} (hκ : 0 < κ) (hu : 0 < u) (he : 0 < e)
    (Tb : Finset (Lab d)) (sBig : ℕ)
    (hlog : Real.logb 2 (sBig * (1 + (1 + 8 * e) / u)) ≤ d - γ)
    (hnum : 1 + 8 * e ≤ κ * (d - (1 + (1 + 8 * e) / u) * (d - γ) / 2)) :
    ∃ Z : Finset (SrcCls d s p), Z.card ≤ sBig ∧ (Z.card : ℝ) ≤ u * Tb.card / (4 * e) ∧
      ∀ X : Finset (SrcCls d s p), (Z ∪ X).card ≤ sBig →
        (1 + 4 * e) * (X \ Z).card ≤ gT (adjC (s := s) (p := p)) κ u Tb (Z ∪ X) -
          gT (adjC (s := s) (p := p)) κ u Tb Z := by
  obtain ⟨Z, hZc, -, hZs, hZi⟩ := exists_minZ (adjC (s := s) (p := p)) hu.le he Tb sBig
  refine ⟨Z, hZc, hZs fun S hS => ?_, hZi⟩
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp only [card_empty, Nat.cast_zero, mul_zero]
    unfold gT
    exact sum_nonneg fun y _ => le_min hu.le (mul_nonneg hκ.le (Nat.cast_nonneg _))
  apply cls_pays hd S hκ hu (by linarith)
  · refine le_trans (Real.logb_le_logb_of_le (by norm_num) ?_ ?_) hlog
    · have : (0 : ℝ) < S.card := by exact_mod_cast h.card_pos
      positivity
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
  · exact hnum

end X1362
