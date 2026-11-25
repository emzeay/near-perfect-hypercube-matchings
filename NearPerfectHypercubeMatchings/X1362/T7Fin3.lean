import X1362.T7Fin2

/-!
# Theorem 7, stage F: the prepared pairing on the box

`sparse-signed-completion.md` l. 250–260. The suppressed pairing moves to
`Q_d □ Q_m` along `x ↦ (baseProj x, bufProj x)`. Its live set is everything
except one label of buffer parity `q` in each removed row.
-/

namespace X1362

open SimpleGraph Finset

variable {n : ℕ} {H A : Finset (Cube n)}

/-- The box position of a signed vertex. -/
noncomputable def boxOf (S : Finset (Fin n)) (x : SignedVert H A) : Cube S.card × Cube Sᶜ.card :=
  (baseProj S x.proj, bufProj S x.proj)

lemma assemble_boxOf (S : Finset (Fin n)) (x : SignedVert H A) :
    assemble S (boxOf S x) = x.proj := assemble_proj S x.proj

section Box

variable (P : SimpleGraph (SignedVert H A)) (S : Finset (Fin n)) (dir : Cube n → Fin n)
  (q : Bool) (Jw : SimpleGraph (SignedVert H A)) (Mb : SimpleGraph (Cube S.card))

/-- The surviving vertices. -/
noncomputable abbrev survV : Finset (SignedVert H A) := unmatchedBy (selG P S dir q Jw Mb) univ

/-- The suppressed pairing. -/
abbrev suppP : SimpleGraph (SignedVert H A) := suppressed univ P (selG P S dir q Jw Mb)

/-- The live set in the box. -/
noncomputable def liveBox : Finset (Cube S.card × Cube Sᶜ.card) :=
  (survV P S dir q Jw Mb).image (boxOf S)

/-- The rows containing a removed label. -/
noncomputable def remRows : Finset (Cube S.card) := (remL P S dir q Jw Mb).image (baseProj S)

/-- The full rows. -/
noncomputable def fullRows : Finset (Cube S.card) := univ \ remRows P S dir q Jw Mb

open Classical in
/-- The buffer label missing from a row. -/
noncomputable def misOf (ρ : Cube S.card) : Cube Sᶜ.card :=
  if h : ∃ v ∈ remL P S dir q Jw Mb, baseProj S v = ρ then bufProj S h.choose else fun _ => false

/-- The prepared pairing on the box. -/
def boxP : SimpleGraph (Cube S.card × Cube Sᶜ.card) where
  Adj p p' := p ≠ p' ∧ ∃ x y, (suppP P S dir q Jw Mb).Adj x y ∧ boxOf S x = p ∧ boxOf S y = p'
  symm := ⟨fun _ _ ⟨hne, x, y, h, hx, hy⟩ => ⟨hne.symm, y, x, h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Box

section BoxProps

variable {s : ℤ} {r : ℕ} (hyp : T7Hyp H A s r) {P : SimpleGraph (SignedVert H A)}
  (hP : IsPairing P) {Jw : SimpleGraph (SignedVert H A)} {I : Fin n} {e : Bool}
  (hJw : AcyclicSel P I e Jw) {S : Finset (Fin n)} {dir : Cube n → Fin n} {q : Bool}
  (hprep : PrepOK P (endLabels Jw) (endVerts Jw) r S dir q) {Mb : SimpleGraph (Cube S.card)}

include hprep in
lemma boxOf_injOn : Set.InjOn (boxOf S) (survV P S dir q Jw Mb : Set (SignedVert H A)) := by
  intro x hx y hy h
  have : x.proj = y.proj := by rw [← assemble_boxOf S x, ← assemble_boxOf S y, h]
  exact surv_unique hprep hx hy this

include hyp hJw hprep in
lemma mem_liveBox {p : Cube S.card × Cube Sᶜ.card} :
    p ∈ liveBox P S dir q Jw Mb ↔ assemble S p ∉ remL P S dir q Jw Mb := by
  constructor
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    rw [assemble_boxOf]
    exact proj_notMem_remL hyp hJw hprep hx
  · intro hp
    obtain ⟨x, hx, hxp⟩ := surv_exists hp
    refine mem_image.mpr ⟨x, hx, ?_⟩
    have := congrArg (splitEquiv S) hxp
    simpa [splitEquiv, boxOf] using this.trans ((splitEquiv S).right_inv p)

include hprep in
lemma misOf_spec {ρ : Cube S.card} {v : Cube n} (hv : v ∈ remL P S dir q Jw Mb)
    (hρ : baseProj S v = ρ) : misOf P S dir q Jw Mb ρ = bufProj S v := by
  classical
  have h : ∃ v ∈ remL P S dir q Jw Mb, baseProj S v = ρ := ⟨v, hv, hρ⟩
  rw [misOf, dif_pos h]
  have := h.choose_spec
  rw [remL_injOn hprep this.1 hv (this.2.trans hρ.symm)]

include hyp hJw hprep in
/-- **The live set** (l. 257–260): a row is full or misses one label. -/
lemma liveBox_iff (ρ : Cube S.card) (a : Cube Sᶜ.card) :
    (ρ, a) ∈ liveBox P S dir q Jw Mb ↔
      ρ ∈ fullRows P S dir q Jw Mb ∨ a ≠ misOf P S dir q Jw Mb ρ := by
  rw [mem_liveBox hyp hJw hprep]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    obtain ⟨hρ, ha⟩ := hc
    simp only [fullRows, mem_sdiff, mem_univ, true_and, not_not] at hρ
    obtain ⟨v, hv, hvρ⟩ := mem_image.mp hρ
    rw [misOf_spec hprep hv hvρ] at ha
    apply h
    rw [← hvρ, ha, assemble_proj]; exact hv
  · rintro (h | h) hmem
    · simp only [fullRows, mem_sdiff, mem_univ, true_and] at h
      apply h
      exact mem_image.mpr ⟨_, hmem, baseProj_assemble S (ρ, a)⟩
    · apply h
      rw [misOf_spec hprep hmem (baseProj_assemble S (ρ, a)), bufProj_assemble]

include hprep in
/-- Missing labels have buffer parity `q`. -/
lemma misOf_par {ρ : Cube S.card} (hρ : ρ ∉ fullRows P S dir q Jw Mb) :
    IsEven (misOf P S dir q Jw Mb ρ) ↔ q = true := by
  simp only [fullRows, mem_sdiff, mem_univ, true_and, not_not] at hρ
  obtain ⟨v, hv, hvρ⟩ := mem_image.mp hρ
  rw [misOf_spec hprep hv hvρ]
  exact remL_par hprep hv

include hyp hP hJw hprep in
lemma suppData_sel : SuppData (signedHost (cubeGraph n) H A) univ P (selG P S dir q Jw Mb) where
  pairing := isPairingOn_univ_iff.mpr hP
  jle := selG_le_host hJw
  jmatch := selG_matching hyp hJw hprep
  jW := fun _ _ _ => mem_univ _
  disj := selG_disj hJw hprep
  ends := ends_of_acyclic (isPairingOn_univ_iff.mpr hP) (selG_matching hyp hJw hprep)
    (fun _ _ _ => mem_univ _) (selG_disj hJw hprep) (selG_acyclic hyp hP hJw hprep)

include hyp hP hJw hprep in
lemma suppP_pairing : IsPairingOn (survV P S dir q Jw Mb) (suppP P S dir q Jw Mb) :=
  (suppData_sel hyp hP hJw hprep).suppressed_isPairing

include hyp hP hJw hprep in
/-- The prepared pairing is a pairing of the live set. -/
lemma boxP_pairing : IsPairingOn (liveBox P S dir q Jw Mb) (boxP P S dir q Jw Mb) := by
  have hpair := suppP_pairing (Mb := Mb) hyp hP hJw hprep
  have hinj := boxOf_injOn (Mb := Mb) hprep
  constructor
  · rintro _ _ ⟨-, x, y, hxy, rfl, rfl⟩
    exact mem_image_of_mem _ (hpair.supp _ _ hxy)
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    obtain ⟨y, hy, hyu⟩ := hpair.unique x hx
    have hyS := hpair.mem_right hy
    refine ⟨boxOf S y, ⟨fun h => hy.ne (hinj hx hyS h), x, y, hy, rfl, rfl⟩, ?_⟩
    rintro _ ⟨-, x', y', hxy', hx', rfl⟩
    have := hinj (hpair.supp _ _ hxy') hx hx'
    subst this
    rw [hyu y' hxy']

end BoxProps

end X1362
