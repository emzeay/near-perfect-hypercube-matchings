import X1362.ClockFinal

/-!
# From the box to the cube

A path forest in the box `Q_d □ Q_m` given by an outer coordinate set `O`
transports to `Q_n` along `splitO O`. `finishReady_of_box` turns the box
output of the clock opening, together with the hypotheses of the directed
finish, into `FinishReady`.
-/

namespace X1362

open Finset SimpleGraph

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

lemma ncard_neighborSet_comap (e : α ≃ β) (G : SimpleGraph β) (v : α) :
    ((G.comap e).neighborSet v).ncard = (G.neighborSet (e v)).ncard := by
  have : (G.comap e).neighborSet v = e ⁻¹' (G.neighborSet (e v)) := by
    ext w; simp [SimpleGraph.mem_neighborSet]
  rw [this, Set.ncard_preimage_of_injective_subset_range e.injective]
  intro x _; exact ⟨e.symm x, by simp⟩

/-- **Transport of a path forest.** -/
theorem PathData.comap (e : α ≃ β) {G P : SimpleGraph β} {E : Finset β} (h : PathData G P E) :
    PathData (G.comap e) (P.comap e) (E.map e.symm.toEmbedding) := by
  have hmem : ∀ v, v ∈ E.map e.symm.toEmbedding ↔ e v ∈ E := by
    intro v; simp only [mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using hu
    · intro hv; exact ⟨e v, hv, by simp⟩
  have hreach : ∀ u v, G.Reachable (e u) (e v) → (G.comap e).Reachable u v := by
    intro u v huv
    have := (Iso.reachable_iff (φ := Iso.comap e G) (u := u) (v := v)).mp
    simpa using this huv
  refine ⟨fun v hv => ?_, fun v hv => ?_, ?_, fun u v huv => ?_, fun u hu v hv huv => ?_, fun v => ?_⟩
  · rw [ncard_neighborSet_comap]; exact h.deg_end _ ((hmem v).mp hv)
  · rw [ncard_neighborSet_comap]; exact h.deg_int _ (fun h' => hv ((hmem v).mpr h'))
  · apply isPairingOn_comap (φ := e.toEmbedding)
    have : (E.map e.symm.toEmbedding).map e.toEmbedding = E := by
      rw [Finset.map_map]; convert map_refl (s := E) using 2; ext x; simp
    rw [this]; exact h.pairing
  · exact hreach u v (h.reach _ _ huv)
  · exact h.short _ ((hmem u).mp hu) _ ((hmem v).mp hv) huv
  · obtain ⟨u, hu, hvu⟩ := h.to_end (e v)
    refine ⟨e.symm u, (hmem _).mpr (by simpa using hu), hreach _ _ (by simpa using hvu)⟩

variable {n : ℕ}

/-- **A finish-ready forest from the box.** -/
theorem finishReady_of_box {β' C : ℝ} (M : (cubeGraph n).Subgraph) (O : Finset (Fin n))
    {Fpb Pb : SimpleGraph (Cube O.card × Cube (n - O.card))} {U : Finset (Cube O.card)}
    {A : Cube O.card → Finset (Cube (n - O.card))}
    (hPD : PathData Fpb Pb (liveU U A)) (hle : Fpb ≤ boxHost O.card (n - O.card))
    (hM : ∀ u v, M.Adj u v → Fpb.Adj (splitO O u) (splitO O v))
    (hin : FinishInput β' C O.card (n - O.card) U A Pb) : FinishReady β' C n M := by
  refine ⟨O, Fpb.comap (splitO O), Pb.comap (splitO O), (liveU U A).map (splitO O).symm.toEmbedding,
    U, A, hPD.comap (splitO O), ?_, fun u v h => hM u v h, ?_, ?_⟩
  · intro u v huv
    exact ((splitIsoO O).map_adj_iff).mp (hle huv)
  · rw [Finset.map_map]; convert map_refl (s := liveU U A) using 2; ext x <;> simp
  · have : (Pb.comap (splitO O)).comap (splitO O).symm = Pb := by
      ext x y; simp
    rw [this]; exact hin

end X1362
