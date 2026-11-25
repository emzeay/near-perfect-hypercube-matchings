import X1362.ExceptionalRow
import X1362.FlowPaths

/-!
# Exceptional rows as cells of the box

`guarded-pure-deletions.md` l. 186–196, in the coordinates of
`Q_d □ Q_m`. An exceptional row `x` with deleted set `D` is one gluing cell.
In every unmarked phase `(j, e)` it carries a matching `H j e` of live rungs
of that phase, which are its guards. If at least `2R` guards of every unmarked
phase are missing from a pairing `L` of the row, `L` has a companion in the
box host (Theorem 7 through `exceptional_row`).
-/

namespace X1362

open SimpleGraph Finset

variable {d m : ℕ}

/-- A phase is *marked-safe* when its reserve is nonnegative. -/
def ReserveOK (D : Finset (Cube m)) (j : Fin m) (e : Bool) : Prop :=
  (D.filter fun x => IsEven x).card ≤ (D.filter (inPhase j e)).card

instance (D : Finset (Cube m)) (j : Fin m) (e : Bool) : Decidable (ReserveOK D j e) := by
  unfold ReserveOK; infer_instance

/-- Guards of the phase `(j, e)` in row `x`: a matching of live rungs. -/
def RowGuards (x : Cube d) (D : Finset (Cube m)) (j : Fin m) (e : Bool)
    (H : Finset (Sym2 (Cube d × Cube m))) : Prop :=
  IsMatchingSet H ∧ ∀ g ∈ H, ∃ w, inPhase j e w ∧ w ∉ D ∧ flip j w ∉ D ∧
    g = s((x, w), (x, flip j w))

open Classical in
/-- **An exceptional cell is completed** (l. 186–196). -/
theorem exceptional_cell (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {R : ℕ}
    (x : Cube d) (D : Finset (Cube m))
    (hpar : (D.filter fun x => IsEven x).card = (D.filter fun x => ¬ IsEven x).card)
    (hD : D.card ≤ 2 * R) (hm : 64 * R + 256 ≤ m)
    (H : Fin m → Bool → Finset (Sym2 (Cube d × Cube m)))
    (hH : ∀ j e, ¬ ReserveOK D j e → RowGuards x D j e (H j e))
    (L : SimpleGraph (Cube d × Cube m)) (hL : IsPairingOn ((univ \ D).map (rowEmb x)) L)
    (hmiss : ∀ j e, ¬ ReserveOK D j e → 2 * R ≤ ((H j e).filter fun g => g ∉ L.edgeSet).card) :
    ∃ F, IsCompanionOn (boxHost d m) ((univ \ D).map (rowEmb x)) L F := by
  classical
  set Q := L.comap (rowEmb x)
  have hQ : IsPairingOn (univ \ D) Q := isPairingOn_comap hL
  let Gd : Fin m → Bool → SimpleGraph (Cube m) := fun j e =>
    { Adj := fun a b => a ≠ b ∧ s((x, a), (x, b)) ∈ H j e ∧ s((x, a), (x, b)) ∉ L.edgeSet
      symm := ⟨fun a b h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2.1,
        by rw [Sym2.eq_swap]; exact h.2.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hphase : ∀ j e, (D.filter fun x => IsEven x : Finset _).card ≤ (D.filter (inPhase j e)).card ∨
      (PhaseGuards D j e (Gd j e) ∧ 2 * R ≤ (Gd j e).edgeFinset.card) := by
    intro j e
    by_cases hok : ReserveOK D j e
    · exact Or.inl hok
    right
    obtain ⟨hmat, hrung⟩ := hH j e hok
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro a b ⟨hab, hg, -⟩
      obtain ⟨w, hw, -, -, he⟩ := hrung _ hg
      rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha : a = w := (Prod.ext_iff.mp h1).2
        have hb : b = flip j w := (Prod.ext_iff.mp h2).2
        subst ha hb; exact ⟨Or.inl rfl, hw⟩
      · have ha : a = flip j w := (Prod.ext_iff.mp h1).2
        have hb : b = w := (Prod.ext_iff.mp h2).2
        subst ha hb; exact ⟨Or.inr rfl, inPhase_flip_self.mpr hw⟩
    · rintro a b ⟨hab, hg, -⟩
      obtain ⟨w, -, hw1, hw2, he⟩ := hrung _ hg
      rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨h1, -⟩
      · obtain rfl : a = w := (Prod.ext_iff.mp h1).2; exact hw1
      · obtain rfl : a = flip j w := (Prod.ext_iff.mp h1).2; exact hw2
    · rintro a b c ⟨-, hb, -⟩ ⟨-, hc, -⟩
      by_contra hne
      have hne' : s((x, a), (x, b)) ≠ s((x, a), (x, c)) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, h2⟩
        · exact hne (Prod.ext_iff.mp h2).2
        · exact hne ((Prod.ext_iff.mp h2).2.trans (Prod.ext_iff.mp h1).2)
      exact hmat _ hb _ hc hne' (x, a) (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
    · refine (hmiss j e hok).trans ?_
      have hsub : ((H j e).filter fun g => g ∉ L.edgeSet) ⊆
          (Gd j e).edgeFinset.image (Sym2.map (rowEmb x)) := by
        intro g hg
        obtain ⟨hgH, hgL⟩ := mem_filter.mp hg
        obtain ⟨w, -, -, -, rfl⟩ := hrung _ hgH
        refine mem_image.mpr ⟨s(w, flip j w), ?_, rfl⟩
        rw [mem_edgeFinset, mem_edgeSet]
        exact ⟨(flip_ne_self j w).symm, hgH, hgL⟩
      exact (card_le_card hsub).trans card_image_le
  have hfree : ∀ j e a b, (Gd j e).Adj a b → ¬ Q.Adj a b := fun j e a b h hq => h.2.2 hq
  obtain ⟨C, hC⟩ := exceptional_row hFink hFM D hpar hD hm Gd
    (by intro j e; convert hphase j e using 4; ext g; simp only [mem_edgeFinset]) Q hQ hfree
  exact ⟨_, companion_map (rowEmb x) (cubeGraph m) (boxHost d m)
    (fun a b h => boxProd_adj.mpr (Or.inr ⟨h, rfl⟩)) hL hC⟩

end X1362
