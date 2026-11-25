import X1362.L12Cal

/-!
# Lemma 12: pointer paths and the clipping flags

`X1362-proof.md` l. 2584–2614. The downward pointer path from `z` is
`z, ptr z, ptr (ptr z), …` (`piter`). Along such a path of length `k` the
pointed ancestry of its end contains at least `k/2` ordinary vertices,
since mandatory vertices are not adjacent (`two_oc_ge`). Changing the seed
at `z` changes the ordinary counts only on the two pointer paths from `z`
(before and after the change), and the clipping flags only within distance
`2L + 1` of `z` on them (`clip_stable`).
-/

namespace X1362

open Finset

namespace RForest

variable {V : Type} [Fintype V] [DecidableEq V] (F : RForest V)

/-- Iterated pointers. -/
noncomputable def piter (ω : V → Option V) (z : V) : ℕ → Option V
  | 0 => some z
  | k + 1 => (piter ω z k).bind (F.ptr ω)

lemma piter_succ {ω : V → Option V} {z y : V} {k : ℕ} (h : F.piter ω z (k + 1) = some y) :
    ∃ y', F.piter ω z k = some y' ∧ F.ptr ω y' = some y := by
  simp only [piter] at h
  rcases hk : F.piter ω z k with _ | y'
  · rw [hk] at h; simp at h
  · rw [hk] at h; exact ⟨y', rfl, h⟩

lemma piter_dep {ω : V → Option V} {z y : V} : ∀ k, F.piter ω z k = some y → F.dep z + k ≤ F.dep y := by
  intro k
  induction k generalizing y with
  | zero => intro h; simp [piter] at h; subst h; simp
  | succ k ih =>
    intro h
    obtain ⟨y', h1, h2⟩ := F.piter_succ h
    have := ih h1
    have := F.hdep y y' (F.ptr_child h2)
    omega

lemma piter_ne_of_pos {ω : V → Option V} {z y : V} {k : ℕ} (hk : 0 < k) (h : F.piter ω z k = some y) :
    y ≠ z := by
  intro hyz; have := F.piter_dep k h; rw [hyz] at this; omega

/-- Mandatory vertices are not adjacent. -/
def Indep (F : RForest V) : Prop := ∀ v u, F.par v = some u → ¬ (v ∈ F.H ∧ u ∈ F.H)

lemma oc_ge_ord (ω : V → Option V) (v : V) : (if v ∈ F.H then 0 else 1) ≤ F.oc ω v := by
  rcases hp : F.par v with _ | u
  · rw [F.oc_root hp]
  · rw [F.oc_par hp]; omega

/-- **Along a pointer path of length `k`, the end has `2·oc ≥ k`.** -/
theorem two_oc_ge (hI : F.Indep) (ω : V → Option V) (z : V) :
    ∀ k y, F.piter ω z k = some y → k ≤ 2 * F.oc ω y := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro y hy
    rcases k with _ | k
    · omega
    obtain ⟨y', h1, h2⟩ := F.piter_succ hy
    have hpar := F.ptr_child h2
    have hoc : F.oc ω y = (if y ∈ F.H then 0 else 1) + F.oc ω y' := by
      rw [F.oc_par hpar, if_pos h2]
    by_cases hyH : y ∈ F.H
    · have hy'H : y' ∉ F.H := fun h => hI y y' hpar ⟨hyH, h⟩
      rw [if_pos hyH, zero_add] at hoc
      rcases k with _ | k
      · have := F.oc_ge_ord ω y'; rw [if_neg hy'H] at this; omega
      · obtain ⟨y'', h3, h4⟩ := F.piter_succ h1
        have hpar' := F.ptr_child h4
        have hoc' : F.oc ω y' = 1 + F.oc ω y'' := by
          rw [F.oc_par hpar', if_pos h4, if_neg hy'H]
        have := ih k (by omega) y'' h3
        omega
    · rw [if_neg hyH] at hoc
      have := ih k (by omega) y' h1
      omega

/-- Pointer paths away from the changed seed are unchanged. -/
lemma piter_update {ω : V → Option V} {z c : V} (o : Option V) (hc : F.dep z < F.dep c) :
    ∀ k, F.piter (Function.update ω z o) c k = F.piter ω c k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [piter, ih]
    rcases hk : F.piter ω c k with _ | y
    · rfl
    · simp only [Option.bind_some]
      have hdy := F.piter_dep k hk
      exact F.ptr_update o (by intro h; rw [← h] at hdy; omega)

lemma piter_shift {ω : V → Option V} {z : V} : ∀ k y, F.piter ω z (k + 1) = some y →
    ∃ c, F.ptr ω z = some c ∧ F.piter ω c k = some y := by
  intro k
  induction k with
  | zero => intro y h; exact ⟨y, by simpa [piter] using h, rfl⟩
  | succ k ih =>
    intro y h
    obtain ⟨y', h1, h2⟩ := F.piter_succ h
    obtain ⟨c, hc, hk⟩ := ih y' h1
    exact ⟨c, hc, by simp [piter, hk, h2]⟩

lemma piter_add {ω : V → Option V} {a c y : V} {j : ℕ} (h1 : F.piter ω a j = some c) :
    ∀ m, F.piter ω c m = some y → F.piter ω a (j + m) = some y := by
  intro m
  induction m generalizing y with
  | zero => intro h; simp [piter] at h; subst h; simpa using h1
  | succ m ih =>
    intro h
    obtain ⟨y', h2, h3⟩ := F.piter_succ h
    have := ih h2
    show F.piter ω a (j + m + 1) = some y
    simp [piter, this, h3]

/-- The effective (unclipped) pointer. -/
noncomputable def eptr (L : ℕ) (ω : V → Option V) (u : V) : Option V := by
  classical exact if F.clip L ω u then none else F.ptr ω u

lemma eptr_ptr {L : ℕ} {ω : V → Option V} {u y : V} (h : F.eptr L ω u = some y) : F.ptr ω u = some y := by
  unfold eptr at h; split_ifs at h; exact h

lemma eptr_unclip {L : ℕ} {ω : V → Option V} {u y : V} (h : F.eptr L ω u = some y) : ¬ F.clip L ω u := by
  unfold eptr at h; split_ifs at h with hc; exact hc

lemma sel_iff_eptr {L : ℕ} {ω : V → Option V} {v u : V} (h : F.par v = some u) :
    F.sel L ω v = true ↔ F.eptr L ω u = some v ∧ F.sel L ω u = false := by
  rw [F.sel_par h]
  unfold eptr
  by_cases hc : F.clip L ω u <;> simp [hc]

/-- The exposure flag: unmatched by the sample. -/
def expo (L : ℕ) (ω : V → Option V) (y : V) : Prop := F.sel L ω y = false ∧ F.eptr L ω y = none

lemma oc_stable {ω : V → Option V} {z : V} (o : Option V) :
    ∀ (n : ℕ) (y : V), F.dep y = n → (∀ j, 0 < j → F.piter ω z j ≠ some y) →
      (∀ j, 0 < j → F.piter (Function.update ω z o) z j ≠ some y) →
      F.oc ω y = F.oc (Function.update ω z o) y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hn h1 h2
    rcases hp : F.par y with _ | u
    · rw [F.oc_root hp, F.oc_root hp]
    rw [F.oc_par hp, F.oc_par hp]
    by_cases huz : u = z
    · subst huz
      have a1 : F.ptr ω u ≠ some y := fun h => h1 1 one_pos (by simp [piter, h])
      have a2 : F.ptr (Function.update ω u o) u ≠ some y := fun h => h2 1 one_pos (by simp [piter, h])
      rw [if_neg a1, if_neg a2]
    · have hpe : F.ptr (Function.update ω z o) u = F.ptr ω u := F.ptr_update o (Ne.symm huz)
      rw [hpe]
      by_cases hpu : F.ptr ω u = some y
      · rw [if_pos hpu, if_pos hpu]
        congr 1
        refine ih (F.dep u) (hn ▸ F.hdep y u hp) u rfl ?_ ?_
        · intro j hj hju; exact h1 (j + 1) (by omega) (by simp [piter, hju, hpu])
        · intro j hj hju; exact h2 (j + 1) (by omega) (by simp [piter, hju, hpe, hpu])
      · rw [if_neg hpu, if_neg hpu]

lemma oc_big (hI : F.Indep) {ω : V → Option V} {z y : V} {j : ℕ} (hj : 0 < j)
    (hp : F.piter ω z j = some y) (o : Option V) :
    j - 1 ≤ 2 * F.oc ω y ∧ j - 1 ≤ 2 * F.oc (Function.update ω z o) y := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  obtain ⟨c, hc, hk⟩ := F.piter_shift k y hp
  have hzc : F.dep z < F.dep c := F.hdep c z (F.ptr_child hc)
  refine ⟨by simpa using F.two_oc_ge hI ω c k y hk, ?_⟩
  have := F.two_oc_ge hI (Function.update ω z o) c k y (by rw [F.piter_update o hzc]; exact hk)
  simpa using this

lemma update_back (ω : V → Option V) (z : V) (o : Option V) :
    Function.update (Function.update ω z o) z (ω z) = ω := by
  rw [Function.update_idem, Function.update_eq_self]

lemma clip_stable (hI : F.Indep) {L : ℕ} {ω : V → Option V} {z y : V} (o : Option V)
    (hn : ∀ j ≤ 2 * L + 1, F.piter ω z j ≠ some y ∧ F.piter (Function.update ω z o) z j ≠ some y) :
    F.clip L ω y ↔ F.clip L (Function.update ω z o) y := by
  unfold clip
  by_cases h1 : ∃ j, 0 < j ∧ F.piter ω z j = some y
  · obtain ⟨j, hj, hpj⟩ := h1
    have hj' : 2 * L + 1 < j := by by_contra h; exact (hn j (by omega)).1 hpj
    have := F.oc_big hI hj hpj o
    constructor <;> rintro ⟨h, -⟩ <;> exact ⟨h, by omega⟩
  by_cases h2 : ∃ j, 0 < j ∧ F.piter (Function.update ω z o) z j = some y
  · obtain ⟨j, hj, hpj⟩ := h2
    have hj' : 2 * L + 1 < j := by by_contra h; exact (hn j (by omega)).2 hpj
    have := F.oc_big hI hj hpj (ω z)
    rw [update_back] at this
    constructor <;> rintro ⟨h, -⟩ <;> exact ⟨h, by omega⟩
  push Not at h1 h2
  rw [F.oc_stable o _ y rfl (fun j hj h => h1 j hj h) (fun j hj h => h2 j hj h)]

lemma eptr_stable (hI : F.Indep) {L : ℕ} {ω : V → Option V} {z y : V} (o : Option V)
    (hn : ∀ j ≤ 2 * L + 1, F.piter ω z j ≠ some y ∧ F.piter (Function.update ω z o) z j ≠ some y) :
    F.eptr L ω y = F.eptr L (Function.update ω z o) y := by
  have hzy : y ≠ z := fun h => (hn 0 (by omega)).1 (by simp [piter, h])
  have hc := F.clip_stable hI o hn
  unfold eptr
  rw [F.ptr_update o (Ne.symm hzy)]
  by_cases h : F.clip L ω y
  · rw [if_pos h, if_pos (hc.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hc.mpr h'))]

/-- Effective chains upward from `y` to `b`. -/
inductive EUp (F : RForest V) (L : ℕ) (ω : V → Option V) : V → V → Prop
  | refl (y : V) : EUp F L ω y y
  | up {y u b : V} : F.par y = some u → F.eptr L ω u = some y → EUp F L ω u b → EUp F L ω y b

lemma eup_piter {L : ℕ} {ω : V → Option V} {y b : V} (h : F.EUp L ω y b) : ∃ m, F.piter ω b m = some y := by
  induction h with
  | refl y => exact ⟨0, rfl⟩
  | up hp he _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, by simp [piter, hm, F.eptr_ptr he]⟩

lemma eup_len (hI : F.Indep) {L : ℕ} {ω : V → Option V} {y b : V} (h : F.EUp L ω y b) :
    ∃ m ≤ 2 * L + 1, F.piter ω b m = some y := by
  cases h with
  | refl => exact ⟨0, by omega, rfl⟩
  | @up _ u _ hp he hu =>
    obtain ⟨mu, hmu⟩ := F.eup_piter hu
    have hstep : F.piter ω b (mu + 1) = some y := by simp [piter, hmu, F.eptr_ptr he]
    have hcl := F.eptr_unclip he
    by_cases huH : u ∈ F.H
    · cases hu with
      | refl => exact ⟨1, by omega, by simp [piter, F.eptr_ptr he]⟩
      | @up _ u2 _ hp2 he2 hu2 =>
        obtain ⟨m2, hm2⟩ := F.eup_piter hu2
        have hu2H : u2 ∉ F.H := fun h => hI u u2 hp2 ⟨huH, h⟩
        have hcl2 := F.eptr_unclip he2
        have h2 := F.two_oc_ge hI ω b m2 u2 hm2
        have hoc : F.oc ω u2 < L := by by_contra h; exact hcl2 ⟨hu2H, by omega⟩
        refine ⟨m2 + 2, by omega, ?_⟩
        have : F.piter ω b (m2 + 1) = some u := by simp [piter, hm2, F.eptr_ptr he2]
        show F.piter ω b (m2 + 1 + 1) = some y
        have h3 : F.piter ω b (m2 + 1 + 1) = (F.piter ω b (m2 + 1)).bind (F.ptr ω) := rfl
        rw [h3, this]; simpa using F.eptr_ptr he
    · have h1 := F.two_oc_ge hI ω b mu u hmu
      have hoc : F.oc ω u < L := by by_contra h; exact hcl ⟨huH, by omega⟩
      exact ⟨mu + 1, by omega, hstep⟩

lemma sel_eq_of {L : ℕ} {ω ω' : V → Option V} :
    ∀ (n : ℕ) (y : V), F.dep y = n →
      (∀ b a, F.EUp L ω y b → F.par b = some a → (F.eptr L ω a = some b ↔ F.eptr L ω' a = some b)) →
      F.sel L ω y = F.sel L ω' y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro y hn hyp
    rcases hp : F.par y with _ | u
    · rw [F.sel_root hp, F.sel_root hp]
    have h0 := hyp y u (EUp.refl y) hp
    apply Bool.eq_iff_iff.mpr
    rw [F.sel_iff_eptr hp, F.sel_iff_eptr hp]
    by_cases he : F.eptr L ω u = some y
    · have hsu := ih (F.dep u) (hn ▸ F.hdep y u hp) u rfl
        (fun b a hb hba => hyp b a (EUp.up hp he hb) hba)
      rw [hsu, ← h0]
    · constructor
      · rintro ⟨h, -⟩; exact absurd h he
      · rintro ⟨h, -⟩; exact absurd (h0.mpr h) he

/-- **The sample is stable away from the pointer paths of the changed seed.** -/
theorem sel_stable (hI : F.Indep) {L : ℕ} {ω : V → Option V} {z y : V} (o : Option V)
    (hn : ∀ j ≤ 4 * L + 3, F.piter ω z j ≠ some y ∧ F.piter (Function.update ω z o) z j ≠ some y) :
    F.sel L ω y = F.sel L (Function.update ω z o) y := by
  set ω' := Function.update ω z o
  refine F.sel_eq_of _ y rfl fun b a hb hba => ?_
  by_contra hne
  obtain ⟨m, hm, hmy⟩ := F.eup_len hI hb
  have hdiff : F.eptr L ω a ≠ F.eptr L ω' a := fun h => hne (by rw [h])
  have hnear : ∃ j ≤ 2 * L + 1, F.piter ω z j = some a ∨ F.piter ω' z j = some a := by
    by_contra h
    push Not at h
    exact hdiff (F.eptr_stable hI o fun j hj => h j hj)
  obtain ⟨j, hj, hja⟩ := hnear
  have hK : F.ptr ω a = some b ∨ (a = z ∧ F.ptr ω' z = some b) := by
    by_cases h1 : F.eptr L ω a = some b
    · exact Or.inl (F.eptr_ptr h1)
    · have h2 : F.eptr L ω' a = some b := by tauto
      by_cases haz : a = z
      · subst haz; exact Or.inr ⟨rfl, F.eptr_ptr h2⟩
      · left; rw [← F.ptr_update (ω := ω) o (Ne.symm haz)]; exact F.eptr_ptr h2
  rcases hK with hK | ⟨haz, hK⟩
  · have hay : F.piter ω a (1 + m) = some y := F.piter_add (by simp [piter, hK]) m hmy
    rcases hja with hja | hja
    · exact (hn (j + (1 + m)) (by omega)).1 (F.piter_add hja _ hay)
    · rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp [piter] at hja; subst hja
        exact (hn (0 + (1 + m)) (by omega)).1 (F.piter_add rfl _ hay)
      · have hza : F.dep z < F.dep a := by have := F.piter_dep j hja; omega
        have : F.piter ω' a (1 + m) = some y := by rw [F.piter_update o hza]; exact hay
        exact (hn (j + (1 + m)) (by omega)).2 (F.piter_add hja _ this)
  · subst haz
    have hzb : F.dep a < F.dep b := F.hdep b a (F.ptr_child hK)
    have : F.piter ω' b m = some y := by rw [F.piter_update o hzb]; exact hmy
    exact (hn (1 + m) (by omega)).2 (F.piter_add (by simp [piter, hK]) _ this)

theorem expo_stable (hI : F.Indep) {L : ℕ} {ω : V → Option V} {z y : V} (o : Option V)
    (hn : ∀ j ≤ 4 * L + 3, F.piter ω z j ≠ some y ∧ F.piter (Function.update ω z o) z j ≠ some y) :
    F.expo L ω y ↔ F.expo L (Function.update ω z o) y := by
  unfold expo
  rw [F.sel_stable hI o hn, F.eptr_stable hI o fun j hj => hn j (by omega)]

/-- The first `k` strict ancestors. -/
noncomputable def ancK : ℕ → V → Finset V
  | 0, _ => ∅
  | k + 1, y => match F.par y with
    | none => ∅
    | some u => insert u (ancK k u)

lemma card_ancK : ∀ k y, (F.ancK k y).card ≤ k := by
  intro k
  induction k with
  | zero => intro y; simp [ancK]
  | succ k ih =>
    intro y
    simp only [ancK]
    split
    · simp
    · rename_i u _
      exact (card_insert_le _ _).trans (by have := ih u; omega)

lemma ancK_mono : ∀ k y, F.ancK k y ⊆ F.ancK (k + 1) y := by
  intro k
  induction k with
  | zero => intro y; simp [ancK]
  | succ k ih =>
    intro y
    simp only [ancK]
    split
    · exact le_rfl
    · exact insert_subset_insert _ (ih _)

lemma ancK_mono' {k k' : ℕ} (h : k ≤ k') (y : V) : F.ancK k y ⊆ F.ancK k' y := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (F.ancK_mono _ y)

lemma piter_ancK {ω : V → Option V} {z : V} : ∀ j y, 0 < j → F.piter ω z j = some y → z ∈ F.ancK j y := by
  intro j
  induction j with
  | zero => intro y h; omega
  | succ k ih =>
    intro y _ h
    obtain ⟨y', h1, h2⟩ := F.piter_succ h
    have hp := F.ptr_child h2
    simp only [ancK, hp]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [piter] at h1; subst h1; exact mem_insert_self _ _
    · exact mem_insert_of_mem (ih y' hk h1)

/-- **Locality**: the exposure of `y` is determined by the seeds at `y` and its first
`4L + 3` ancestors. -/
theorem expo_detBy (hI : F.Indep) (L : ℕ) (y : V) :
    DetBy (insert y (F.ancK (4 * L + 3) y)) (fun ω : V → Option V => F.expo L ω y) := by
  intro ω a o ha
  have hn : ∀ j ≤ 4 * L + 3, F.piter ω a j ≠ some y ∧ F.piter (Function.update ω a o) a j ≠ some y := by
    have key : ∀ ω₀ : V → Option V, ∀ j ≤ 4 * L + 3, F.piter ω₀ a j ≠ some y := by
      intro ω₀ j hj h
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0; simp [piter] at h; exact ha (by rw [h]; exact mem_insert_self _ _)
      · exact ha (mem_insert_of_mem (F.ancK_mono' hj y (F.piter_ancK j y h0 h)))
    exact fun j hj => ⟨key ω j hj, key _ j hj⟩
  exact (F.expo_stable hI o hn).symm

lemma card_path_le (ω : V → Option V) (z : V) (K : ℕ) :
    (univ.filter fun y => ∃ j ≤ K, F.piter ω z j = some y).card ≤ K + 1 := by
  classical
  have hsub : (univ.filter fun y => ∃ j ≤ K, F.piter ω z j = some y) ⊆
      (range (K + 1)).biUnion fun j => (F.piter ω z j).toFinset := by
    intro y hy
    obtain ⟨j, hj, hjy⟩ := (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), by simp [hjy]⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ j ∈ range (K + 1), ((F.piter ω z j).toFinset).card ≤ ∑ j ∈ range (K + 1), 1 :=
        sum_le_sum fun j _ => by cases F.piter ω z j <;> simp
    _ = K + 1 := by simp

open Classical in
/-- **Influence**: changing one seed changes at most `8L + 8` exposure flags. -/
theorem expo_influence (hI : F.Indep) (L : ℕ) (ω : V → Option V) (z : V) (o : Option V) :
    (univ.filter fun y => ¬ (F.expo L ω y ↔ F.expo L (Function.update ω z o) y)).card ≤ 2 * (4 * L + 4) := by
  classical
  have hsub : (univ.filter fun y => ¬ (F.expo L ω y ↔ F.expo L (Function.update ω z o) y)) ⊆
      (univ.filter fun y => ∃ j ≤ 4 * L + 3, F.piter ω z j = some y) ∪
      (univ.filter fun y => ∃ j ≤ 4 * L + 3, F.piter (Function.update ω z o) z j = some y) := by
    intro y hy
    have hy' := (mem_filter.mp hy).2
    by_contra hc
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_exists, not_and] at hc
    exact hy' (F.expo_stable hI o fun j hj => ⟨hc.1 j hj, hc.2 j hj⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := F.card_path_le ω z (4 * L + 3)
  have := F.card_path_le (Function.update ω z o) z (4 * L + 3)
  omega

end RForest

end X1362
