import X1362.FR5
import X1362.GluingPairs

/-!
# Flat reserve, part 6: rearming on the chosen reserve (combinatorics)

`X1362-proof.md` l. 2832–2870 ("Rearming on the chosen reserve"), the
deterministic part. Data: a host graph `G`, the matching `M` and the sampled
selected matching `J` (a matching, `M ⊔ J` acyclic, no edge in both), the old
holes (unmatched by `M`, all saturated by `J`), the reserve labels `Rs`, and
receivers `r h` for the retargeted holes `Rt = retarg J holes Rs` (holes whose
`J`-arm meets the reserve): distinct, adjacent to their hole, covered,
originally exposed (unmatched by `J`) and outside the reserve.

The rearmed matching `rearmG` removes every `J` edge meeting the reserve and
adds the arms `h – r h`. **`rearm_props`**: it is a matching inside `G`,
saturates the old holes, has no edge in common with `M`, `M ⊔ rearmG` is
acyclic (each reattached hole is a leaf), every covered reserve label is
unused, every reserve hole has its arm to a nonreserve receiver, and a covered
label outside the reserve whose `J` mate (if any) is outside the reserve and
which is not a receiver keeps exactly its `J` edges (so the exposure flags
change only at the ends of removed edges and at the receivers).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace X1362

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding edges each of which has a leaf end keeps a graph acyclic. -/
lemma isAcyclic_sup_leaf {G R : SimpleGraph V} (hG : G.IsAcyclic)
    (hR : ∀ a b, R.Adj a b → (∀ z, (G ⊔ R).Adj a z → z = b) ∨ (∀ z, (G ⊔ R).Adj b z → z = a)) :
    (G ⊔ R).IsAcyclic := by
  rw [isAcyclic_iff_forall_not_isCycle]
  intro v cyc hc
  have key : ∀ a b, (∀ z, (G ⊔ R).Adj b z → z = a) → b ∈ cyc.support → False := by
    intro a b hb hbs
    have h2 := hc.ncard_neighborSet_toSubgraph_eq_two hbs
    have hsub : cyc.toSubgraph.neighborSet b ⊆ {a} := by
      intro z hz
      exact hb z (cyc.toSubgraph.adj_sub hz)
    have := Set.ncard_le_ncard hsub (Set.finite_singleton a)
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
    · exact key b a h (cyc.fst_mem_support_of_mem_edges he)
    · exact key a b h (cyc.snd_mem_support_of_mem_edges he)
  exact hG _ (hc.transfer hall)

/-- The retained part of `J`: edges not meeting the reserve. -/
def keepG (J : SimpleGraph V) (Rs : Finset V) : SimpleGraph V where
  Adj x y := J.Adj x y ∧ x ∉ Rs ∧ y ∉ Rs
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

open Classical in
/-- The retargeted holes: holes whose `J` arm meets the reserve. -/
noncomputable def retarg (J : SimpleGraph V) (holes Rs : Finset V) : Finset V :=
  holes.filter fun h => h ∈ Rs ∨ ∃ u ∈ Rs, J.Adj h u

/-- The new arms. -/
def newG (Rt : Finset V) (r : V → V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => x ∈ Rt ∧ y = r x

/-- The rearmed selected matching. -/
noncomputable def rearmG (J : SimpleGraph V) (holes Rs : Finset V) (r : V → V) : SimpleGraph V :=
  keepG J Rs ⊔ newG (retarg J holes Rs) r

lemma mem_retarg {J : SimpleGraph V} {holes Rs : Finset V} {h : V} :
    h ∈ retarg J holes Rs ↔ h ∈ holes ∧ (h ∈ Rs ∨ ∃ u ∈ Rs, J.Adj h u) := by
  unfold retarg; simp

/-- **The rearmed matching.** -/
theorem rearm_props (G M J : SimpleGraph V) (holes Rs : Finset V) (r : V → V)
    (hJ : IsMatchingGraph J) (hJG : J ≤ G) (hMJ : ∀ x y, J.Adj x y → ¬ M.Adj x y)
    (hacyc : (M ⊔ J).IsAcyclic) (hHM : ∀ h ∈ holes, ∀ u, ¬ M.Adj h u)
    (hsat : ∀ h ∈ holes, ∃ u, J.Adj h u)
    (hrinj : ∀ h ∈ retarg J holes Rs, ∀ h' ∈ retarg J holes Rs, r h = r h' → h = h')
    (hrG : ∀ h ∈ retarg J holes Rs, G.Adj h (r h))
    (hrhole : ∀ h ∈ retarg J holes Rs, r h ∉ holes)
    (hrexp : ∀ h ∈ retarg J holes Rs, ∀ u, ¬ J.Adj (r h) u)
    (hrout : ∀ h ∈ retarg J holes Rs, r h ∉ Rs) :
    let J' := rearmG J holes Rs r
    IsMatchingGraph J' ∧ J' ≤ G ∧ (∀ h ∈ holes, ∃ u, J'.Adj h u) ∧
      (∀ x y, J'.Adj x y → ¬ M.Adj x y) ∧ (M ⊔ J').IsAcyclic ∧
      (∀ v ∈ Rs, v ∉ holes → ∀ u, ¬ J'.Adj v u) ∧
      (∀ h ∈ holes, h ∈ Rs → J'.Adj h (r h) ∧ r h ∉ Rs) ∧
      (∀ v, v ∉ holes → v ∉ Rs → (∀ u, J.Adj v u → u ∉ Rs) →
        (∀ h ∈ retarg J holes Rs, r h ≠ v) → ∀ u, (J'.Adj v u ↔ J.Adj v u)) := by
  intro J'
  set Rt := retarg J holes Rs
  have hRt : ∀ h ∈ Rt, h ∈ holes := fun h hh => (mem_retarg.mp hh).1
  -- no retained edge at a retargeted hole or a receiver
  have hk1 : ∀ h ∈ Rt, ∀ y, ¬ (keepG J Rs).Adj h y := by
    intro h hh y ⟨hJy, hhR, hyR⟩
    rcases (mem_retarg.mp hh).2 with h1 | ⟨u, hu, hJu⟩
    · exact hhR h1
    · exact hyR (hJ h y u hJy hJu ▸ hu)
  have hk2 : ∀ h ∈ Rt, ∀ y, ¬ (keepG J Rs).Adj (r h) y := fun h hh y hk => hrexp h hh y hk.1
  have hne : ∀ h ∈ Rt, h ≠ r h := fun h hh he => hrhole h hh (he ▸ hRt h hh)
  have hadj : ∀ x y, J'.Adj x y ↔ (keepG J Rs).Adj x y ∨ (x ∈ Rt ∧ y = r x) ∨ (y ∈ Rt ∧ x = r y) := by
    intro x y
    simp only [J', rearmG, newG, sup_adj, fromRel_adj]
    constructor
    · rintro (h | ⟨-, h⟩)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · right; refine ⟨?_, h⟩
        rcases h with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
        · exact hne x hx
        · exact (hne y hy).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- matching
    intro x y z hxy hxz
    rw [hadj] at hxy hxz
    rcases hxy with k1 | ⟨hx, rfl⟩ | ⟨hy, rfl⟩ <;> rcases hxz with k2 | ⟨hx', rfl⟩ | ⟨hz, he⟩
    · exact hJ x y z k1.1 k2.1
    · exact absurd k1 (hk1 x hx' y)
    · exact absurd (he ▸ k1) (hk2 z hz y)
    · exact absurd k2 (hk1 x hx z)
    · rfl
    · exact absurd (he ▸ hRt x hx) (hrhole z hz)
    · exact absurd k2 (hk2 y hy z)
    · exact absurd (hRt _ hx') (hrhole y hy)
    · exact hrinj y hy z hz he
  · -- inside the host
    intro x y hxy
    rw [hadj] at hxy
    rcases hxy with k | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hJG k.1
    · exact hrG x hx
    · exact (hrG y hy).symm
  · -- saturation
    intro h hh
    by_cases hR : h ∈ Rt
    · exact ⟨r h, (hadj _ _).mpr (Or.inr (Or.inl ⟨hR, rfl⟩))⟩
    · obtain ⟨u, hu⟩ := hsat h hh
      have hhR : h ∉ Rs := fun h1 => hR (mem_retarg.mpr ⟨hh, Or.inl h1⟩)
      have huR : u ∉ Rs := fun h1 => hR (mem_retarg.mpr ⟨hh, Or.inr ⟨u, h1, hu⟩⟩)
      exact ⟨u, (hadj _ _).mpr (Or.inl ⟨hu, hhR, huR⟩)⟩
  · -- disjoint from `M`
    intro x y hxy
    rw [hadj] at hxy
    rcases hxy with k | ⟨hx, rfl⟩ | ⟨hy, rfl⟩
    · exact hMJ x y k.1
    · exact hHM x (hRt x hx) _
    · exact fun hM => hHM y (hRt y hy) _ hM.symm
  · -- acyclic
    have e : M ⊔ J' = (M ⊔ keepG J Rs) ⊔ newG Rt r := by
      simp only [J', rearmG, sup_assoc]; rfl
    rw [e]
    have hle : M ⊔ keepG J Rs ≤ M ⊔ J := sup_le_sup_left (fun x y h => h.1) M
    apply isAcyclic_sup_leaf (hacyc.anti hle)
    intro a b hab
    simp only [newG, fromRel_adj] at hab
    have hfull : ∀ x z, ((M ⊔ keepG J Rs) ⊔ newG Rt r).Adj x z ↔ M.Adj x z ∨ J'.Adj x z := by
      intro x z
      simp only [sup_adj, J', rearmG]
      tauto
    rcases hab.2 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
    · left
      intro z hz
      rw [hfull, hadj] at hz
      rcases hz with hM | k | ⟨-, rfl⟩ | ⟨hz, he⟩
      · exact absurd hM (hHM a (hRt a ha) z)
      · exact absurd k (hk1 a ha z)
      · rfl
      · exact absurd (he ▸ hRt a ha) (hrhole z hz)
    · right
      intro z hz
      rw [hfull, hadj] at hz
      rcases hz with hM | k | ⟨-, rfl⟩ | ⟨hz, he⟩
      · exact absurd hM (hHM b (hRt b hb) z)
      · exact absurd k (hk1 b hb z)
      · rfl
      · exact absurd (he ▸ hRt b hb) (hrhole z hz)
  · -- covered reserve labels are unused
    intro v hv hvh u hvu
    rw [hadj] at hvu
    rcases hvu with k | ⟨hx, -⟩ | ⟨hu, rfl⟩
    · exact k.2.1 hv
    · exact hvh (hRt v hx)
    · exact hrout u hu hv
  · -- reserve holes are armed outside the reserve
    intro h hh hR
    have hRt' : h ∈ Rt := mem_retarg.mpr ⟨hh, Or.inl hR⟩
    exact ⟨(hadj _ _).mpr (Or.inr (Or.inl ⟨hRt', rfl⟩)), hrout h hRt'⟩
  · -- unchanged labels
    intro v hvh hvR hJR hnr u
    rw [hadj]
    constructor
    · rintro (k | ⟨hx, -⟩ | ⟨hu, rfl⟩)
      · exact k.1
      · exact absurd (hRt v hx) hvh
      · exact absurd rfl (hnr u hu)
    · intro hJu
      exact Or.inl ⟨hJu, hvR, hJR u hJu⟩

end X1362
