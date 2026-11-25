import X1362.T7Fin8

/-!
# Theorem 7, stage F: Lemma 6 and expansion

`sparse-signed-completion.md` l. 268–287. The prepared pairing satisfies the
hypotheses of Lemma 6, which gives one cycle on the box. Pulling it back to
the surviving vertices and expanding the suppressed paths gives the companion.
This discharges `T7Finish` and hence the sufficiency half of Theorem 7.
-/

namespace X1362

open SimpleGraph Finset

/-- Pull a companion back along a map that is injective on the vertex set. -/
lemma companion_pullback {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β) {U : Finset α} (hinj : Set.InjOn f (U : Set α)) {G : SimpleGraph α}
    {host : SimpleGraph β} (hhost : ∀ x ∈ U, ∀ y ∈ U, host.Adj (f x) (f y) → G.Adj x y)
    {Q : SimpleGraph α} (hQ : IsPairingOn U Q) {Qb : SimpleGraph β}
    (hQb : ∀ p p', Qb.Adj p p' ↔ p ≠ p' ∧ ∃ x y, Q.Adj x y ∧ f x = p ∧ f y = p')
    {Fb : SimpleGraph β} (hF : IsCompanionOn host (U.image f) Qb Fb) :
    ∃ F, IsCompanionOn G U Q F := by
  let F : SimpleGraph α :=
    { Adj := fun x y => x ∈ U ∧ y ∈ U ∧ Fb.Adj (f x) (f y)
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2.2.ne rfl⟩ }
  refine ⟨F, ⟨fun x y h => hhost x h.1 y h.2.1 (hF.le h.2.2), ⟨fun x y h => h.1, ?_⟩, ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨p, hp, hpu⟩ := hF.pairing.unique (f x) (mem_image_of_mem f hx)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (hF.pairing.mem_right hp)
    refine ⟨y, ⟨hx, hy, hp⟩, fun y' hy' => ?_⟩
    exact hinj hy'.2.1 hy (hpu _ hy'.2.2)
  · rw [disjoint_iff_inf_le]
    rintro x y ⟨hq, hx, hy, hfb⟩
    have hqb : Qb.Adj (f x) (f y) :=
      (hQb _ _).mpr ⟨fun h => hq.ne (hinj hx hy h), x, y, hq, rfl, rfl⟩
    exact (disjoint_iff_inf_le.mp hF.disj) ⟨hqb, hfb⟩
  · have key : ∀ (p p' : β) (w : (Qb ⊔ Fb).Walk p p'), ∀ x ∈ U, f x = p → ∀ y ∈ U, f y = p' →
        (Q ⊔ F).Reachable x y := by
      intro p p' w
      induction w with
      | nil =>
        intro x hx hxp y hy hyp
        rw [hinj hx hy (hxp.trans hyp.symm)]
      | @cons p p₁ p' h w ih =>
        intro x hx hxp y hy hyp
        rcases h with h | h
        · obtain ⟨-, x', y', hq, hx', hy'⟩ := (hQb _ _).mp h
          have hx'U := hQ.supp _ _ hq
          have hy'U := hQ.mem_right hq
          have : x' = x := hinj hx'U hx (hx'.trans hxp.symm)
          subst this
          exact (Adj.reachable (Or.inl hq)).trans (ih y' hy'U hy' y hy hyp)
        · obtain ⟨y', hy'U, hy'⟩ := mem_image.mp (hF.pairing.mem_right h)
          have hF' : F.Adj x y' := ⟨hx, hy'U, by rw [hxp, hy']; exact h⟩
          exact (Adj.reachable (Or.inr hF')).trans (ih y' hy'U hy' y hy hyp)
    intro u hu v hv
    obtain ⟨w⟩ := hF.conn (f u) (mem_image_of_mem f hu) (f v) (mem_image_of_mem f hv)
    exact key _ _ w u hu rfl v hv rfl

variable {n : ℕ} {H A : Finset (Cube n)}

section Final

variable {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
  (hP : IsPairing P) {Jw : SimpleGraph (SignedVert H A)} {I : Fin n} {e : Bool}
  (hJw : AcyclicSel P I e Jw) {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
  (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) {Mb : SimpleGraph (Cube S.card)}

open Classical in
include hyp hP hJw hprep in
/-- **No dangerous half-layers** at punctured rows (l. 273–285). -/
theorem noDang (hJwc : Jw.edgeFinset.card ≤ r) {ρ : Cube S.card}
    (hρ : ρ ∉ fullRows P S dir q Jw Mb) (j : Fin Sᶜ.card) (e' : Bool) :
    ¬ Dangerous (liveBox P S dir q Jw Mb) (boxP P S dir q Jw Mb) (routD S.card Sᶜ.card) ρ j e' := by
  classical
  rintro ⟨-, hle⟩
  rw [mem_fullRows, not_not] at hρ
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hρ
  rcases mem_union.mp hv with h | h
  · exact absurd hle (not_le.mpr (term_missCount hyp hP hJw hprep hJwc h j e'))
  · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    obtain ⟨z, hz⟩ := (mem_filter.mp hx).2
    exact absurd hle (not_le.mpr (sparse_missCount hyp hP hJw hprep hJwc hz j e'))

open Classical in
include hyp hP hJw hprep in
/-- **The hypotheses of Lemma 6** hold for the prepared pairing (l. 268–285). -/
theorem lemma6Hyp_holds (hFink : FinkPerfectPairing) (hMb : BaseMatchOK P S dir q Jw Mb)
    (hJwc : Jw.edgeFinset.card ≤ r) :
    ∃ F₀, Lemma6Hyp (liveBox P S dir q Jw Mb) (fullRows P S dir q Jw Mb) (misOf P S dir q Jw Mb) q
      (boxP P S dir q Jw Mb) (regMb P S q Mb) F₀ (routD S.card Sᶜ.card) := by
  obtain ⟨F₀, hF₀le, hF₀, hF₀D, hconn⟩ := exists_F₀ hyp hP hJw hprep hFink hMb hJwc
  have hdm := compl_card_add S
  have hbig := big_W hyp.r1 hyp.hn hprep.card_hi hdm
  have hD := D_bound hyp hprep
  have hD' : routD S.card Sᶜ.card ≤ 5 * (2 ^ S.card * n ^ 2) := by rw [← mul_assoc]; exact hD
  have hbig' : 64 * (5 * (2 ^ S.card * n ^ 2) + 4 * 2 ^ S.card + 16 * r + 2) <
      2 ^ (Sᶜ.card - 1) := by rw [← mul_assoc]; exact hbig
  refine ⟨F₀, ⟨?_, fun ρ a => liveBox_iff hyp hJw hprep ρ a, fun ρ hρ => misOf_par hprep hρ,
    boxP_pairing hyp hP hJw hprep, regMb_le hMb, regMb_pairing hMb, hF₀le, hF₀, hconn,
    fun ρ hρ j e' => noDang hyp hP hJw hprep hJwc hρ j e', rfl, ?_, ?_, ?_⟩⟩
  · have := hprep.card_hi; have := hyp.hn; unfold Bstar at *; omega
  · unfold routD at hD'
    generalize 2 ^ S.card * n ^ 2 = X at *
    omega
  · rintro ρ ρ' ⟨-, hnb⟩
    exact free_stock hyp hP hJw hprep hJwc q (not_lt.mp hnb)
  · intro ρ ρ' h
    have hnb : ¬ Blocked P S ρ ρ' (!q) := fun hb =>
      (disjoint_iff_inf_le.mp hF₀D) ⟨⟨hF₀le h, hb⟩, h⟩
    have := free_stock (Mb := Mb) hyp hP hJw hprep hJwc (!q) (not_lt.mp hnb)
    convert this using 3
    cases q <;> simp

open Classical in
include hyp hP hJw hprep in
/-- **The companion** (l. 284–287). -/
theorem companion_of_stages (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault)
    (hMb : BaseMatchOK P S dir q Jw Mb) (hJwc : Jw.edgeFinset.card ≤ r) :
    ∃ F, IsCompanion (signedHost (cubeGraph n) H A) P F := by
  obtain ⟨F₀, h6⟩ := lemma6Hyp_holds hyp hP hJw hprep hFink hMb hJwc
  obtain ⟨Fb, hFb⟩ := lemma6 hFM h6
  have hsupp := suppData_sel (Mb := Mb) hyp hP hJw hprep
  obtain ⟨F, hF⟩ := companion_pullback (boxOf S) (boxOf_injOn hprep)
    (G := signedHost (cubeGraph n) H A) (host := boxHost S.card Sᶜ.card)
    (fun x _ y _ h => by
      show (cubeGraph n).Adj x.proj y.proj
      exact (splitIso S).map_adj_iff.mp h)
    hsupp.suppressed_isPairing (Qb := boxP P S dir q Jw Mb) (fun _ _ => Iff.rfl) hFb
  have hexp := hsupp.expand hF
  have : Nonempty (SignedVert H A) := by
    have hA : A.card < (univ : Finset (Cube n)).card := by
      rw [card_cube]
      have h1 := hyp.hr; have h2 := hyp.hn
      have h3 : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card hA
    exact ⟨origV v hv⟩
  exact ⟨_, isCompanionOn_univ_iff.mp hexp⟩

end Final

/-- **Stage F** (l. 243–287), from the two published Fink results. -/
theorem t7Finish (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) : T7Finish := by
  intro n H A s r hyp P hP Jw j e hsel _ hcard S dir q hprep Mb hMb
  exact companion_of_stages hyp hP hsel hprep hFink hFM hMb hcard

/-- **Theorem 7, sufficiency**, depending only on the published results. -/
theorem theorem7Sufficiency_holds (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) :
    Theorem7Sufficiency :=
  theorem7Sufficiency_of_stages t7Hall (t7Finish hFink hFM)

/-- **The small-hole branch** (`main-proof.md` l. 8–26): for a maximal
matching of `Q_n`, `n ≥ 512`, with `1 ≤ k ≤ n/128` even holes, `M` extends to a
Hamiltonian cycle. It depends only on the published Fink results. -/
theorem small_hole_branch (hFink : FinkPerfectPairing) (hFM : FinkMutzeTwoFault) {n k : ℕ}
    (M : (cubeGraph n).Subgraph) (hM : IsMaximalMatching M)
    (hk : ((holes M).filter (fun x => IsEven x)).card = k)
    (hk1 : 1 ≤ k) (hkn : 128 * k ≤ n) (hn : 512 ≤ n) :
    ∃ (a : Cube n) (p : (cubeGraph n).Walk a a),
      p.IsHamiltonianCycle ∧ ∀ u v, M.Adj u v → s(u, v) ∈ p.edges :=
  small_hole_of_sufficiency (theorem7Sufficiency_holds hFink hFM) M hM hk hk1 hkn hn

end X1362
