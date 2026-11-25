import X1362.Gluing
import X1362.Published
import X1362.CubeTools

/-!
# Rows of `Q_d □ Q_m` as punctured cubes

`signed-row-routing.md` l. 23–25 and l. 124–133: rows `Q_m` indexed by the
base `Q_d`.  A row with two deleted labels of opposite buffer parity is a
punctured cube, and the Fink–Mütze two-fault theorem supplies the `good`
hypothesis of Lemma 4 for it, with its intact half-layers as forbidden sets.
-/

namespace X1362

open SimpleGraph Finset

/-! ## Transport of companions along an injective map -/

section Transport

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma isPairingOn_comap {φ : α ↪ β} {W : Finset α} {L : SimpleGraph β}
    (hL : IsPairingOn (W.map φ) L) : IsPairingOn W (L.comap φ) := by
  constructor
  · intro x y h
    obtain ⟨a, ha, hax⟩ := mem_map.mp (hL.supp _ _ h)
    rw [φ.injective hax] at ha; exact ha
  · intro x hx
    obtain ⟨z, hz, hzu⟩ := hL.unique (φ x) (mem_map_of_mem φ hx)
    obtain ⟨y, -, rfl⟩ := mem_map.mp (hL.mem_right hz)
    exact ⟨y, hz, fun y' hy' => φ.injective (hzu _ hy')⟩

lemma reachable_map_of {φ : α → β} {G : SimpleGraph α} {H : SimpleGraph β}
    (hφ : ∀ a b, G.Adj a b → H.Adj (φ a) (φ b)) {u v : α} (h : G.Reachable u v) :
    H.Reachable (φ u) (φ v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (Adj.reachable (hφ _ _ hadj)).trans ih

/-- Push a graph forward along an embedding. -/
def pushGraph (φ : α ↪ β) (F : SimpleGraph α) : SimpleGraph β where
  Adj x y := ∃ a b, F.Adj a b ∧ φ a = x ∧ φ b = y
  symm := ⟨fun _ _ ⟨a, b, h, ha, hb⟩ => ⟨b, a, h.symm, hb, ha⟩⟩
  loopless := ⟨fun _ ⟨a, b, h, ha, hb⟩ => h.ne (φ.injective (ha.trans hb.symm))⟩

/-- A companion on `W` for the pulled-back pairing pushes forward to a
companion on `φ(W)`. -/
lemma companion_map (φ : α ↪ β) (G : SimpleGraph α) (host : SimpleGraph β)
    (hhost : ∀ a b, G.Adj a b → host.Adj (φ a) (φ b)) {W : Finset α} {L : SimpleGraph β}
    (hL : IsPairingOn (W.map φ) L) {F : SimpleGraph α} (hF : IsCompanionOn G W (L.comap φ) F) :
    IsCompanionOn host (W.map φ) L (pushGraph φ F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨a, b, hab, rfl, rfl⟩; exact hhost a b (hF.le hab)
  · constructor
    · rintro _ _ ⟨a, b, hab, rfl, rfl⟩; exact mem_map_of_mem φ (hF.pairing.supp _ _ hab)
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      obtain ⟨b, hb, hbu⟩ := hF.pairing.unique a ha
      refine ⟨φ b, ⟨a, b, hb, rfl, rfl⟩, ?_⟩
      rintro _ ⟨a', b', hab', ha', rfl⟩
      have := φ.injective ha'; subst this
      rw [hbu b' hab']
  · rw [disjoint_iff_inf_le]
    rintro _ _ ⟨hL', ⟨a, b, hab, rfl, rfl⟩⟩
    exact (disjoint_iff_inf_le.mp hF.disj) (show (L.comap φ ⊓ F).Adj a b from ⟨hL', hab⟩)
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
    refine reachable_map_of (G := L.comap φ ⊔ F) ?_ (hF.conn a ha b hb)
    rintro x y (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨x, y, h, rfl, rfl⟩

end Transport

/-! ## Rows -/

section Rows

variable {d m : ℕ}

/-- The host `Q_d □ Q_m`. -/
abbrev boxHost (d m : ℕ) : SimpleGraph (Cube d × Cube m) := cubeGraph d □ cubeGraph m

/-- The embedding of row `r`. -/
def rowEmb (r : Cube d) : Cube m ↪ Cube d × Cube m := ⟨fun a => (r, a), fun _ _ h => (Prod.ext_iff.mp h).2⟩

open Classical in
/-- The edge set of a half-layer `(j, e)` of row `r`. -/
noncomputable def rowHalfLayer (r : Cube d) (j : Fin m) (e : Bool) :
    Finset (Sym2 (Cube d × Cube m)) :=
  (univ.filter fun v : Cube m => v j = false ∧ (IsEven v ↔ e = true)).image
    (fun v => s((r, v), (r, flip j v)))

/-- A half-layer of `Q_m` survives the deletion of `x, y` intact. -/
def HalfLayerIntact (x y : Cube m) (j : Fin m) (e : Bool) : Prop :=
  ∀ v : Cube m, v j = false → (IsEven v ↔ e = true) → v ≠ x ∧ v ≠ y ∧ flip j v ≠ x ∧ flip j v ≠ y

open Classical in
/-- The forbidden sets of a punctured row: its intact half-layers. -/
noncomputable def rowForb (r : Cube d) (x y : Cube m) :
    Finset (Finset (Sym2 (Cube d × Cube m))) :=
  ((univ : Finset (Fin m × Bool)).filter fun p => HalfLayerIntact x y p.1 p.2).image
    (fun p => rowHalfLayer r p.1 p.2)

lemma mem_rowHalfLayer {r : Cube d} {j : Fin m} {e : Bool} {g : Sym2 (Cube d × Cube m)} :
    g ∈ rowHalfLayer r j e ↔ ∃ v : Cube m, v j = false ∧ (IsEven v ↔ e = true) ∧
      g = s((r, v), (r, flip j v)) := by
  classical
  simp only [rowHalfLayer, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨v, h1, h2, rfl⟩
  · rintro ⟨v, h1, h2, rfl⟩; exact ⟨v, ⟨h1, h2⟩, rfl⟩

lemma mem_rowForb {r : Cube d} {x y : Cube m} {H : Finset (Sym2 (Cube d × Cube m))} :
    H ∈ rowForb r x y ↔ ∃ j e, HalfLayerIntact x y j e ∧ H = rowHalfLayer r j e := by
  classical
  simp only [rowForb, mem_image, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨j, e, h, rfl⟩; exact ⟨j, e, h, rfl⟩
  · rintro ⟨j, e, h, rfl⟩; exact ⟨j, e, h, rfl⟩

/-- The punctured row as a vertex set. -/
noncomputable def rowCell (r : Cube d) (x y : Cube m) : Finset (Cube d × Cube m) :=
  (punctured x y).map (rowEmb r)

lemma mem_punctured {x y v : Cube m} : v ∈ punctured x y ↔ v ≠ x ∧ v ≠ y := by
  simp [punctured, and_comm]

/-- **Punctured rows are good** (Fink–Mütze, Theorem 12): a pairing of a row
`Q_m - {x, y}`, `m ≥ 5`, `x` even and `y` odd, that contains none of the
row's intact half-layers has a companion in the row. -/
theorem row_good (hFM : FinkMutzeTwoFault) (hm : 5 ≤ m) {x y : Cube m} (hx : IsEven x)
    (hy : ¬ IsEven y) (r : Cube d) (L : SimpleGraph (Cube d × Cube m))
    (hL : IsPairingOn (rowCell r x y) L)
    (hno : ∀ H ∈ rowForb r x y, ∃ e ∈ H, e ∉ L.edgeSet) :
    ∃ F, IsCompanionOn (boxHost d m) (rowCell r x y) L F := by
  classical
  have hM := isPairingOn_comap hL
  have hnohl : ∀ j e, ¬ ContainsHalfLayer (L.comap (rowEmb r)) j e := by
    intro j e hc
    have hint : HalfLayerIntact x y j e := by
      intro v hv he
      have hadj := hc v hv he
      have h1 := mem_punctured.mp (hM.supp _ _ hadj)
      have h2 := mem_punctured.mp (hM.mem_right hadj)
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    obtain ⟨g, hg, hgL⟩ := hno _ (mem_rowForb.mpr ⟨j, e, hint, rfl⟩)
    obtain ⟨v, hv, he, rfl⟩ := mem_rowHalfLayer.mp hg
    exact hgL ((mem_edgeSet _).mpr (hc v hv he))
  obtain ⟨F, hF⟩ := hFM m hm x y hx hy _ hM hnohl
  exact ⟨_, companion_map (rowEmb r) (cubeGraph m) (boxHost d m)
    (fun a b h => Or.inr ⟨h, rfl⟩) hL hF⟩

/-- At most one half-layer per axis survives two opposite-parity deletions, so
a punctured row has at most `m` intact half-layers. -/
lemma rowForb_card_le (r : Cube d) {x y : Cube m} (hx : IsEven x) (hy : ¬ IsEven y) :
    (rowForb r x y).card ≤ m := by
  classical
  refine card_image_le.trans ?_
  have hinj : Set.InjOn (fun p : Fin m × Bool => p.1)
      (((univ : Finset (Fin m × Bool)).filter fun p => HalfLayerIntact x y p.1 p.2) : Set _) := by
    rintro ⟨j, e⟩ h1 ⟨j', e'⟩ h2 hjj
    simp only at hjj; subst hjj
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
    by_contra hne
    have hee : e' = !e := by cases e <;> cases e' <;> simp_all
    subst hee
    -- one of the two phases on axis `j` meets `x`
    have kill : ∀ f : Bool, HalfLayerIntact x y j f → HalfLayerIntact x y j (!f) → False := by
      intro f hf hf'
      by_cases hxj : x j = false
      · cases f
        · exact (hf' x hxj (by simpa using hx)).1 rfl
        · exact (hf x hxj (by simpa using hx)).1 rfl
      · have hxj' : (flip j x) j = false := by simp [flip_apply_self]; simpa using hxj
        have hev : ¬ IsEven (flip j x) := by rw [isEven_flip]; simpa using hx
        cases f
        · exact (hf (flip j x) hxj' (by simpa using hev)).2.2.1 (flip_flip j x)
        · exact (hf' (flip j x) hxj' (by simpa using hev)).2.2.1 (flip_flip j x)
    exact kill e h1 h2
  have := card_le_card_of_injOn _ (fun p _ => mem_univ p.1) hinj
  simpa using this

end Rows

end X1362
