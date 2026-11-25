import X1362.T7Hall6

/-!
# Theorem 7, stage F: used witnesses and relocations

`sparse-signed-completion.md` l. 243–254. The used witnesses are the witness
rungs at blocked interfaces of the base matching. The relocation rung of a
cloned label `u` joins one copy of `u` to the center `c_u`. It uses the copy
that is not a used witness end. Together they form a matching that is
acyclic with `P`.
-/

namespace X1362

open SimpleGraph Finset

/-! ## Adding pendant edges keeps a graph acyclic -/

/-- `b` lies on a pendant edge `b c` of `K`, reached from `a`. -/
def Pendant {V : Type*} (K : SimpleGraph V) (a b : V) : Prop :=
  ∃ c, (∀ z, K.Adj c z → z = b) ∧ ∀ z, K.Adj b z → z = c ∨ z = a

/-- Adding edges `a b` with an end on a pendant edge (`c` has no other
neighbour, `b` no neighbour except `c` and `a`) keeps a graph acyclic. -/
lemma isAcyclic_sup_pendant {V : Type*} {G R : SimpleGraph V} (hG : G.IsAcyclic)
    (hR : ∀ a b, R.Adj a b → Pendant (G ⊔ R) a b ∨ Pendant (G ⊔ R) b a) :
    (G ⊔ R).IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v cyc hc
  -- a pendant end of a cycle edge is impossible
  have key : ∀ a b, Pendant (G ⊔ R) a b → b ∈ cyc.support → False := by
    intro a b ⟨c, hc1, hc2⟩ hb
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hb
    have hsub : cyc.toSubgraph.neighborSet b ⊆ {c, a} := by
      intro z hz
      have := cyc.toSubgraph.adj_sub hz
      rcases hc2 z this with h | h <;> simp [h]
    have hcmem : c ∈ cyc.toSubgraph.neighborSet b := by
      by_contra hcn
      have hsub' : cyc.toSubgraph.neighborSet b ⊆ {a} := by
        intro z hz
        rcases hsub hz with h | h
        · exact absurd (h ▸ hz) hcn
        · exact h
      have := Set.ncard_le_ncard hsub' (Set.finite_singleton a)
      rw [Set.ncard_singleton] at this
      omega
    have hcs : c ∈ cyc.support := by
      have := cyc.toSubgraph.edge_vert (cyc.toSubgraph.adj_symm hcmem)
      rwa [Walk.verts_toSubgraph] at this
    have h2c := hc.ncard_neighborSet_toSubgraph_eq_two hcs
    have hsubc : cyc.toSubgraph.neighborSet c ⊆ {b} := by
      intro z hz
      exact hc1 z (cyc.toSubgraph.adj_sub hz)
    have := Set.ncard_le_ncard hsubc (Set.finite_singleton b)
    rw [Set.ncard_singleton] at this
    omega
  have hall : ∀ e ∈ cyc.edges, e ∈ G.edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
    have hab : (G ⊔ R).Adj a b := cyc.adj_of_mem_edges he
    rcases hab with hab | hab
    · exact hab
    exfalso
    rcases hR a b hab with h | h
    · exact key a b h (cyc.snd_mem_support_of_mem_edges he)
    · exact key b a h (cyc.fst_mem_support_of_mem_edges he)
  exact hG _ (hc.transfer hall)

variable {n : ℕ} {H A : Finset (Cube n)}

/-! ## The selection -/

/-- The used witnesses: witness rungs at blocked interfaces of the base
matching. -/
def usedW (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (q : Bool)
    (Jw : SimpleGraph (SignedVert H A)) (Mb : SimpleGraph (Cube S.card)) :
    SimpleGraph (SignedVert H A) where
  Adj x y := Jw.Adj x y ∧ Mb.Adj (baseProj S x.proj) (baseProj S y.proj) ∧
    Blocked P S (baseProj S x.proj) (baseProj S y.proj) q
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h2.symm, blocked_symm h3⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- The copy of a cloned label used by its relocation: the new copy, unless the
new copy is a used witness end, in which case the original. -/
def RelocV (Ju : SimpleGraph (SignedVert H A)) : SignedVert H A → Prop
  | Sum.inr v => ¬ ∃ z, Ju.Adj (Sum.inr v) z
  | Sum.inl v => ∃ (hv : v.1 ∈ H) (z : SignedVert H A), Ju.Adj (copyV v.1 hv) z

/-- The center of a cloned label. -/
def cen (dir : Cube n → Fin n) (u : Cube n) : Cube n := flip (dir u) u

/-- The relocation rungs. -/
def relocG (Ju : SimpleGraph (SignedVert H A)) (dir : Cube n → Fin n) :
    SimpleGraph (SignedVert H A) where
  Adj x y := x ≠ y ∧ ∃ u ∈ H, (x.proj = u ∧ RelocV Ju x ∧ y.proj = cen dir u) ∨
    (y.proj = u ∧ RelocV Ju y ∧ x.proj = cen dir u)
  symm := ⟨fun _ _ ⟨hne, u, hu, h⟩ => ⟨hne.symm, u, hu, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The whole selection. -/
def selG (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (dir : Cube n → Fin n)
    (q : Bool) (Jw : SimpleGraph (SignedVert H A)) (Mb : SimpleGraph (Cube S.card)) :
    SimpleGraph (SignedVert H A) :=
  usedW P S q Jw Mb ⊔ relocG (usedW P S q Jw Mb) dir

/-! ## Properties of the selection -/

lemma AcyclicSel.proj_flip {P Jm : SimpleGraph (SignedVert H A)} {j : Fin n} {e : Bool}
    (h : AcyclicSel P j e Jm) {x y : SignedVert H A} (hxy : Jm.Adj x y) :
    y.proj = flip j x.proj := by
  rcases (h.rung x y hxy).1 with h1 | h1
  · exact h1
  · rw [h1, flip_flip]

lemma proj_notMem_of_adj_H {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {u v : Cube n} (hu : u ∈ H)
    (huv : (cubeGraph n).Adj u v) : v ∉ H := fun hv => hyp.indep u hu v hv huv

section Sel

variable {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
  (hP : IsPairing P) {Jw : SimpleGraph (SignedVert H A)} {I : Fin n} {e : Bool}
  (hJw : AcyclicSel P I e Jw) {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
  (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) {Mb : SimpleGraph (Cube S.card)}

include hyp hJw in
/-- The two copies of a cloned label are not both witness ends. -/
lemma copies_not_both {u : Cube n} (hu : u ∈ H) (hA : u ∉ A) {z z' : SignedVert H A}
    (h1 : Jw.Adj (copyV u hu) z) (h2 : Jw.Adj (origV u hA) z') : False := by
  have hz := hJw.proj_flip h1
  have hz' := hJw.proj_flip h2
  have hzH : z.proj ∉ H := by
    rw [hz]; exact proj_notMem_of_adj_H hyp hu (adj_flip I _)
  have : z = z' := eq_of_proj_eq_of_notMem (by rw [hz, hz']; rfl) hzH
  subst this
  have := hJw.matching z _ _ h1.symm h2.symm
  simp [copyV, origV] at this

lemma usedW_le : usedW P S q Jw Mb ≤ Jw := fun _ _ h => h.1

include hyp hJw in
lemma relocV_not_end {x : SignedVert H A} (hx : RelocV (usedW P S q Jw Mb) x) :
    ¬ ∃ z, (usedW P S q Jw Mb).Adj x z := by
  rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
  · obtain ⟨hvH, z, hz⟩ := hx
    rintro ⟨z', hz'⟩
    exact copies_not_both hyp hJw hvH hv (usedW_le hz) (usedW_le hz')
  · exact hx

include hyp hJw in
lemma relocV_eq {x y : SignedVert H A} (hxy : x.proj = y.proj)
    (hx : RelocV (usedW P S q Jw Mb) x) (hy : RelocV (usedW P S q Jw Mb) y) : x = y := by
  rcases x with ⟨v, hv⟩ | ⟨v, hv⟩ <;> rcases y with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
    simp only [SignedVert.proj] at hxy <;> subst hxy
  · rfl
  · obtain ⟨hvH, z, hz⟩ := hx
    exact absurd ⟨z, hz⟩ hy
  · obtain ⟨hvH, z, hz⟩ := hy
    exact absurd ⟨z, hz⟩ hx
  · rfl

lemma relocV_proj {x : SignedVert H A} (hx : RelocV (usedW P S q Jw Mb) x) : x.proj ∈ H := by
  rcases x with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact hx.1
  · exact hv

include hprep in
lemma cen_notMem {u : Cube n} (hu : u ∈ H) : cen dir u ∉ H ∪ A ∪ endLabels Jw :=
  (hprep.centers u hu).1

include hprep in
open Classical in
lemma center_not_end {u : Cube n} (hu : u ∈ H) {y : SignedVert H A} (hy : y.proj = cen dir u) :
    ¬ ∃ z, Jw.Adj y z := by
  rintro ⟨z, hz⟩
  apply cen_notMem hprep hu
  rw [← hy]
  exact mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, z, hz⟩, rfl⟩)

include hprep in
lemma cen_notMem_H {u : Cube n} (hu : u ∈ H) : cen dir u ∉ H :=
  fun h => cen_notMem hprep hu (mem_union_left _ (mem_union_left _ h))

include hprep in
lemma cen_notMem_A {u : Cube n} (hu : u ∈ H) : cen dir u ∉ A :=
  fun h => cen_notMem hprep hu (mem_union_left _ (mem_union_right _ h))

include hyp hJw hprep in
/-- The relocation rungs form a matching. -/
lemma relocG_matching : IsMatchingGraph (relocG (usedW P S q Jw Mb) dir) := by
  rintro x y y' ⟨-, u, hu, h⟩ ⟨-, u', hu', h'⟩
  rcases h with ⟨hx, hxr, hy⟩ | ⟨hy, hyr, hx⟩ <;> rcases h' with ⟨hx', hxr', hy'⟩ | ⟨hy', hyr', hx'⟩
  · have huu : u = u' := hx.symm.trans hx'
    subst huu
    exact eq_of_proj_eq_of_notMem (hy.trans hy'.symm) (by rw [hy]; exact cen_notMem_H hprep hu)
  · exact (cen_notMem_H hprep hu' (by rw [← hx', hx]; exact hu)).elim
  · exact (cen_notMem_H hprep hu (by rw [← hx, hx']; exact hu')).elim
  · have : u = u' := hprep.centers_inj u hu u' hu' (hx.symm.trans hx')
    subst this
    exact relocV_eq hyp hJw (hy.trans hy'.symm) hyr hyr'

include hyp hJw hprep in
/-- Relocation rungs and used witnesses share no vertex. -/
lemma reloc_not_used {x y : SignedVert H A} (h : (relocG (usedW P S q Jw Mb) dir).Adj x y) :
    ¬ ∃ z, (usedW P S q Jw Mb).Adj x z := by
  obtain ⟨-, u, hu, h⟩ := h
  rcases h with ⟨hx, hxr, -⟩ | ⟨-, -, hx⟩
  · exact relocV_not_end hyp hJw hxr
  · rintro ⟨z, hz⟩; exact center_not_end hprep hu hx ⟨z, usedW_le hz⟩

include hyp hJw hprep in
/-- The selection is a matching. -/
lemma selG_matching : IsMatchingGraph (selG P S dir q Jw Mb) := by
  rintro x y y' (h | h) (h' | h')
  · exact hJw.matching x y y' (usedW_le h) (usedW_le h')
  · exact absurd ⟨y, h⟩ (reloc_not_used hyp hJw hprep h')
  · exact absurd ⟨y', h'⟩ (reloc_not_used hyp hJw hprep h)
  · exact relocG_matching hyp hJw hprep x y y' h h'

/-- The selection uses host edges. -/
lemma selG_le_host (hJw : AcyclicSel P I e Jw) :
    selG P S dir q Jw Mb ≤ signedHost (cubeGraph n) H A := by
  rintro x y (h | ⟨-, u, hu, h⟩)
  · exact hJw.host (usedW_le h)
  · show (cubeGraph n).Adj x.proj y.proj
    rcases h with ⟨hx, -, hy⟩ | ⟨hy, -, hx⟩
    · rw [hx, hy]; exact adj_flip _ _
    · rw [hx, hy]; exact (adj_flip _ _).symm

include hprep in
/-- The vertex of a center. -/
lemma center_eq {u : Cube n} (hu : u ∈ H) {y : SignedVert H A} (hy : y.proj = cen dir u) :
    y = origV (cen dir u) (cen_notMem_A hprep hu) :=
  eq_of_proj_eq_of_notMem hy (by rw [hy]; exact cen_notMem_H hprep hu)

include hJw hprep in
/-- The selection is disjoint from `P`. -/
lemma selG_disj : Disjoint P (selG P S dir q Jw Mb) := by
  unfold selG
  rw [disjoint_sup_right]
  refine ⟨hJw.disj.mono_right usedW_le, ?_⟩
  rw [disjoint_iff_inf_le]
  rintro x y ⟨hP', -, u, hu, h⟩
  rcases h with ⟨hx, hxr, hy⟩ | ⟨hy, hyr, hx⟩
  · have hy' := center_eq hprep hu hy
    subst hy'
    exact ((hprep.centers u hu).2.1 (cen_notMem_A hprep hu) x hP'.symm).1 (hx ▸ hu)
  · have hx' := center_eq hprep hu hx
    subst hx'
    exact ((hprep.centers u hu).2.1 (cen_notMem_A hprep hu) y hP').1 (hy ▸ hu)

include hyp hP hJw hprep in
/-- A center end of a relocation rung lies on a pendant edge: its `P` mate. -/
lemma pendant_center {x y : SignedVert H A} (hxy : (relocG (usedW P S q Jw Mb) dir).Adj x y)
    {u : Cube n} (hu : u ∈ H) (hy : y.proj = cen dir u) :
    Pendant ((P ⊔ usedW P S q Jw Mb) ⊔ relocG (usedW P S q Jw Mb) dir) x y := by
  classical
  have hyc := center_eq hprep hu hy
  obtain ⟨c, hc, hcu⟩ := hP y
  have hc' : P.Adj (origV (cen dir u) (cen_notMem_A hprep hu)) c := hyc ▸ hc
  obtain ⟨hcH, hcEv⟩ := (hprep.centers u hu).2.1 (cen_notMem_A hprep hu) c hc'
  refine ⟨c, ?_, ?_⟩
  · rintro z ((h | h) | h)
    · exact (hP c).unique h hc.symm
    · exact absurd (mem_filter.mpr ⟨mem_univ _, z, usedW_le h⟩) hcEv
    · exfalso
      obtain ⟨-, u', hu', h⟩ := h
      rcases h with ⟨hc1, -, -⟩ | ⟨-, -, hc1⟩
      · exact hcH (hc1 ▸ hu')
      · by_cases huu : u' = u
        · subst huu
          have : c = y := eq_of_proj_eq_of_notMem (hc1.trans hy.symm) hcH
          subst this
          exact hc.ne rfl
        · have hcc := center_eq hprep hu' hc1
          subst hcc
          exact (hprep.centers u hu).2.2 u' hu' huu _ _ hc'
  · rintro z ((h | h) | h)
    · exact Or.inl (hcu z h)
    · exact absurd ⟨z, usedW_le h⟩ (center_not_end hprep hu hy)
    · exact Or.inr (relocG_matching hyp hJw hprep y z x h hxy.symm)

include hyp hP hJw hprep in
/-- **The selection is acyclic with `P`** (l. 246–250). -/
lemma selG_acyclic : (P ⊔ selG P S dir q Jw Mb).IsAcyclic := by
  unfold selG
  rw [← sup_assoc]
  refine isAcyclic_sup_pendant (hJw.acyclic.anti (sup_le_sup_left usedW_le P)) ?_
  intro a b hab
  obtain ⟨-, u, hu, h⟩ := id hab
  rcases h with ⟨-, -, hb⟩ | ⟨-, -, ha⟩
  · exact Or.inl (pendant_center hyp hP hJw hprep hab hu hb)
  · exact Or.inr (pendant_center hyp hP hJw hprep hab.symm hu ha)

end Sel

end X1362
