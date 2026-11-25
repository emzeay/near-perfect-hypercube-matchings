import X1362.HitBound

/-!
# Duplicate-free chains

Every `ReflTransGen` connection is witnessed by a duplicate-free chain. This
is used to decompose integral flows into simple unit paths, the "unit simple
paths" of Lemma 9 (`packet-transport.md` l. 70–80; `finite-tools.md`
l. 56–58).
-/

namespace X1362

open Finset

variable {α : Type*} [DecidableEq α]

/-- **A duplicate-free chain.** -/
theorem exists_nodup_chain {r : α → α → Prop} {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ l : List α, l.IsChain r ∧ l.head? = some a ∧ l.getLast? = some b ∧ l.Nodup := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[b], by simp, rfl, rfl, by simp⟩
  | @head a c hac hcb ih =>
    obtain ⟨l, hl, hhead, hlast, hnd⟩ := ih
    by_cases ha : a ∈ l
    · -- cut the chain at `a`
      refine ⟨l.drop (l.idxOf a), hl.drop _, ?_, ?_, hnd.sublist (List.drop_sublist _ _)⟩
      · have hlt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
        rw [List.head?_drop, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
      · have hlt : l.idxOf a < l.length := List.idxOf_lt_length_iff.mpr ha
        rw [List.getLast?_drop, if_neg (by omega), hlast]
    · cases l with
      | nil => simp at hhead
      | cons c' l' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        refine ⟨a :: c' :: l', List.IsChain.cons_cons hac hl, rfl, ?_, List.nodup_cons.mpr ⟨ha, hnd⟩⟩
        rw [List.getLast?_cons_cons]; exact hlast

/-! ## Arcs of a list -/

/-- Consecutive pairs of a list. -/
def pairsOf : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: pairsOf (b :: t)

/-- Arc multiplicity of a list. -/
def arcsOf (l : List α) (a b : α) : ℕ := (pairsOf l).count (a, b)

lemma mem_pairsOf_of_isChain {r : α → α → Prop} :
    ∀ {l : List α}, l.IsChain r → ∀ p ∈ pairsOf l, r p.1 p.2
  | [], _, _, h => by simp [pairsOf] at h
  | [_], _, _, h => by simp [pairsOf] at h
  | a :: b :: t, hl, p, hp => by
    simp only [pairsOf, List.mem_cons] at hp
    rw [List.isChain_cons_cons] at hl
    rcases hp with rfl | hp
    · exact hl.1
    · exact mem_pairsOf_of_isChain hl.2 p hp

lemma pairsOf_nodup : ∀ {l : List α}, l.Nodup → (pairsOf l).Nodup
  | [], _ => by simp [pairsOf]
  | [_], _ => by simp [pairsOf]
  | a :: b :: t, hl => by
    simp only [pairsOf, List.nodup_cons]
    have hl' := List.nodup_cons.mp hl
    refine ⟨fun hmem => ?_, pairsOf_nodup hl'.2⟩
    -- every pair of the tail starts inside the tail
    have : ∀ p ∈ pairsOf (b :: t), p.1 ∈ b :: t := by
      intro p hp
      clear hl hl' hmem
      induction t generalizing b with
      | nil => simp [pairsOf] at hp
      | cons c t ih =>
        simp only [pairsOf, List.mem_cons] at hp
        rcases hp with rfl | hp
        · simp
        · exact List.mem_cons_of_mem _ (ih c hp)
    exact hl'.1 (this _ hmem)

/-- The first coordinates of the pairs are the list without its last entry. -/
lemma map_fst_pairsOf : ∀ l : List α, (pairsOf l).map Prod.fst = l.dropLast
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [pairsOf, List.map_cons, map_fst_pairsOf (b :: t)]
    rfl

lemma map_snd_pairsOf : ∀ l : List α, (pairsOf l).map Prod.snd = l.tail
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by
    simp only [pairsOf, List.map_cons, map_snd_pairsOf (b :: t)]
    rfl

variable [Fintype α]

lemma sum_count_pair_right (L : List (α × α)) (a : α) :
    ∑ b, L.count (a, b) = (L.map Prod.fst).count a := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.count_cons, List.map_cons, sum_add_distrib, ih, beq_iff_eq, Prod.mk.injEq]
    congr 1
    by_cases hx : x = a
    · subst hx; simp
    · simp [hx, Ne.symm hx]

lemma sum_count_pair_left (L : List (α × α)) (b : α) :
    ∑ a, L.count (a, b) = (L.map Prod.snd).count b := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨x, y⟩ := p
    simp only [List.count_cons, List.map_cons, sum_add_distrib, ih, beq_iff_eq, Prod.mk.injEq]
    congr 1
    by_cases hy : y = b
    · subst hy; simp
    · simp [hy, Ne.symm hy]

lemma sum_arcsOf_right (l : List α) (a : α) : ∑ b, arcsOf l a b = l.dropLast.count a := by
  unfold arcsOf; rw [sum_count_pair_right, map_fst_pairsOf]

lemma sum_arcsOf_left (l : List α) (b : α) : ∑ a, arcsOf l a b = l.tail.count b := by
  unfold arcsOf; rw [sum_count_pair_left, map_snd_pairsOf]

lemma count_dropLast_add (l : List α) (hl : l ≠ []) (a : α) :
    l.dropLast.count a + (if l.getLast hl = a then 1 else 0) = l.count a := by
  conv_rhs => rw [← List.dropLast_append_getLast hl]
  rw [List.count_append]
  by_cases h : l.getLast hl = a
  · subst h; simp
  · simp [h]

lemma count_tail_add (l : List α) (hl : l ≠ []) (a : α) :
    l.tail.count a + (if l.head hl = a then 1 else 0) = l.count a := by
  cases l with
  | nil => exact absurd rfl hl
  | cons x t =>
    by_cases h : x = a
    · subst h; simp
    · simp [h]

/-! ## Flow decomposition -/

/-- Divergence of an arc function. -/
def fdiv (g : α → α → ℕ) (x : α) : ℤ := ∑ y, (g x y : ℤ) - ∑ y, (g y x : ℤ)

lemma sum_fdiv (g : α → α → ℕ) : ∑ x, fdiv g x = 0 := by
  unfold fdiv; rw [sum_sub_distrib, sum_comm]; ring

lemma arcsOf_le_one {l : List α} (hl : l.Nodup) (a b : α) : arcsOf l a b ≤ 1 :=
  List.nodup_iff_count_le_one.mp (pairsOf_nodup hl) _

lemma pos_of_arcsOf {r : α → α → Prop} {l : List α} (hl : l.IsChain r) {a b : α}
    (h : 0 < arcsOf l a b) : r a b :=
  mem_pairsOf_of_isChain hl (a, b) (List.count_pos_iff.mp h)

/-- Path divergence: a nonempty list has out minus in arcs equal to
`[head] - [last]`. -/
lemma path_div (l : List α) (hl : l ≠ []) (z : α) :
    (∑ b, (arcsOf l z b : ℤ)) - ∑ a, (arcsOf l a z : ℤ) =
      (if l.head hl = z then 1 else 0) - (if l.getLast hl = z then 1 else 0) := by
  have h1 := count_dropLast_add l hl z
  have h2 := count_tail_add l hl z
  have e1 : (∑ b, (arcsOf l z b : ℤ)) = (l.dropLast.count z : ℤ) := by
    rw [← sum_arcsOf_right]; push_cast; rfl
  have e2 : (∑ a, (arcsOf l a z : ℤ)) = (l.tail.count z : ℤ) := by
    rw [← sum_arcsOf_left]; push_cast; rfl
  rw [e1, e2]
  have h1' : (l.dropLast.count z : ℤ) + ((if l.getLast hl = z then 1 else 0 : ℕ) : ℤ) =
    (l.count z : ℤ) := by exact_mod_cast h1
  have h2' : (l.tail.count z : ℤ) + ((if l.head hl = z then 1 else 0 : ℕ) : ℤ) =
    (l.count z : ℤ) := by exact_mod_cast h2
  push_cast at h1' h2'
  linarith

/-- **A source reaches a sink.** If `x` has positive divergence, some vertex
reachable from `x` along arcs with positive value has negative divergence. -/
lemma reach_sink (g : α → α → ℕ) {x : α} (hx : 0 < fdiv g x) :
    ∃ y, Relation.ReflTransGen (fun a b => 0 < g a b) x y ∧ fdiv g y < 0 := by
  classical
  set R := univ.filter fun y => Relation.ReflTransGen (fun a b => 0 < g a b) x y
  have hxR : x ∈ R := mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩
  have hclosed : ∀ a ∈ R, ∀ b, b ∉ R → g a b = 0 := by
    intro a ha b hb
    by_contra h
    exact hb (mem_filter.mpr ⟨mem_univ _, ((mem_filter.mp ha).2).tail (Nat.pos_of_ne_zero h)⟩)
  have hout : ∑ a ∈ R, ∑ b, g a b = ∑ a ∈ R, ∑ b ∈ R, g a b := by
    apply sum_congr rfl; intro a ha
    exact (sum_subset (subset_univ R) fun b _ hb => hclosed a ha b hb).symm
  have hin : ∑ a ∈ R, ∑ b ∈ R, g b a ≤ ∑ a ∈ R, ∑ b, g b a :=
    sum_le_sum fun a _ => sum_le_sum_of_subset (subset_univ R)
  have hcomm : ∑ a ∈ R, ∑ b ∈ R, g b a = ∑ a ∈ R, ∑ b ∈ R, g a b := sum_comm
  have hle : ∑ a ∈ R, ∑ b, g a b ≤ ∑ a ∈ R, ∑ b, g b a := by omega
  have hsum : ∑ a ∈ R, fdiv g a ≤ 0 := by
    unfold fdiv
    rw [sum_sub_distrib]
    have : ((∑ a ∈ R, ∑ b, g a b : ℕ) : ℤ) ≤ ((∑ a ∈ R, ∑ b, g b a : ℕ) : ℤ) := by exact_mod_cast hle
    push_cast at this
    linarith
  by_contra hno
  push_neg at hno
  have hnn : ∀ a ∈ R, 0 ≤ fdiv g a := fun a ha => hno a (mem_filter.mp ha).2
  have := single_le_sum hnn hxR
  linarith

/-- **Decomposition of an integral flow into simple unit paths.** -/
theorem flow_paths (g : α → α → ℕ) :
    ∃ paths : List (List α),
      (∀ p ∈ paths, p.IsChain (fun a b => 0 < g a b) ∧ p.Nodup ∧ 2 ≤ p.length) ∧
      (∀ a b, (paths.map fun p => arcsOf p a b).sum ≤ g a b) ∧
      (∀ z, paths.countP (fun p => decide (p.head? = some z)) = (fdiv g z).toNat) ∧
      (∀ z, paths.countP (fun p => decide (p.getLast? = some z)) = (-fdiv g z).toNat) := by
  classical
  suffices H : ∀ N, ∀ g : α → α → ℕ, ∑ a, ∑ b, g a b = N → ∃ paths : List (List α),
      (∀ p ∈ paths, p.IsChain (fun a b => 0 < g a b) ∧ p.Nodup ∧ 2 ≤ p.length) ∧
      (∀ a b, (paths.map fun p => arcsOf p a b).sum ≤ g a b) ∧
      (∀ z, paths.countP (fun p => decide (p.head? = some z)) = (fdiv g z).toNat) ∧
      (∀ z, paths.countP (fun p => decide (p.getLast? = some z)) = (-fdiv g z).toNat) from
    H _ g rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN
  by_cases hpos : ∃ x, 0 < fdiv g x
  swap
  · push_neg at hpos
    have h0 : ∀ z, fdiv g z = 0 := by
      have := (sum_eq_zero_iff_of_nonpos (s := univ) fun z _ => hpos z).mp (sum_fdiv g)
      exact fun z => this z (mem_univ z)
    exact ⟨[], by simp, by simp, fun z => by simp [h0], fun z => by simp [h0]⟩
  obtain ⟨x, hx⟩ := hpos
  obtain ⟨y, hxy, hy⟩ := reach_sink g hx
  obtain ⟨p, hch, hhead, hlast, hnd⟩ := exists_nodup_chain hxy
  have hxney : x ≠ y := by rintro rfl; linarith
  have hpne : p ≠ [] := by rintro rfl; simp at hhead
  obtain ⟨c, t, rfl⟩ : ∃ c t, p = x :: c :: t := by
    match p, hhead, hlast with
    | [], h, _ => simp at h
    | [u], h, h' => simp at h h'; exact absurd (h.symm.trans h') hxney
    | u :: c :: t, h, _ => simp at h; exact ⟨c, t, by rw [h]⟩
  set p := x :: c :: t with hp
  have hle : ∀ a b, arcsOf p a b ≤ g a b := by
    intro a b
    rcases Nat.eq_zero_or_pos (arcsOf p a b) with h | h
    · rw [h]; exact Nat.zero_le _
    · exact (arcsOf_le_one hnd a b).trans (pos_of_arcsOf hch h)
  set g' : α → α → ℕ := fun a b => g a b - arcsOf p a b with hg'
  have hxc : 0 < arcsOf p x c := by
    unfold arcsOf; rw [hp]; simp [pairsOf]
  have hlt : ∑ a, ∑ b, g' a b < N := by
    rw [← hN]
    apply sum_lt_sum (fun a _ => sum_le_sum fun b _ => Nat.sub_le _ _)
    refine ⟨x, mem_univ _, sum_lt_sum (fun b _ => Nat.sub_le _ _) ⟨c, mem_univ _, ?_⟩⟩
    show g x c - arcsOf p x c < g x c
    have := hle x c
    omega
  obtain ⟨paths, hP1, hP2, hP3, hP4⟩ := ih _ hlt g' rfl
  have hhd : p.head hpne = x := rfl
  have hgl : p.getLast hpne = y := by
    have := List.getLast?_eq_some_getLast hpne
    rw [hlast] at this; exact (Option.some.inj this).symm
  have hdiv : ∀ z, fdiv g' z = fdiv g z - (if x = z then 1 else 0) + (if y = z then 1 else 0) := by
    intro z
    have hpd := path_div p hpne z
    rw [hhd, hgl] at hpd
    unfold fdiv
    have e1 : ∑ b, (g' z b : ℤ) = ∑ b, (g z b : ℤ) - ∑ b, (arcsOf p z b : ℤ) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
      simp only [hg']; rw [Nat.cast_sub (hle z b)]
    have e2 : ∑ a, (g' a z : ℤ) = ∑ a, (g a z : ℤ) - ∑ a, (arcsOf p a z : ℤ) := by
      rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
      simp only [hg']; rw [Nat.cast_sub (hle a z)]
    rw [e1, e2]; linarith
  refine ⟨p :: paths, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hch, hnd, by rw [hp]; simp⟩
    · obtain ⟨h1, h2, h3⟩ := hP1 q hq
      refine ⟨h1.imp fun a b h => ?_, h2, h3⟩
      have h' : 0 < g a b - arcsOf p a b := h
      omega
  · intro a b
    rw [List.map_cons, List.sum_cons]
    have := hP2 a b
    simp only [hg'] at this
    have := hle a b
    omega
  · intro z
    rw [List.countP_cons, hP3 z, hdiv z]
    have hp0 : (p.head? = some z) ↔ x = z := by rw [hp]; simp
    by_cases hz : x = z
    · subst hz
      have : y ≠ x := Ne.symm hxney
      simp only [if_neg this, if_pos rfl, hp0]
      simp; omega
    · simp only [if_neg hz, hp0, hz, decide_false]
      by_cases hyz : y = z
      · subst hyz; simp only [if_pos rfl]; simp; omega
      · simp [hyz]
  · intro z
    rw [List.countP_cons, hP4 z, hdiv z]
    have hp0 : (p.getLast? = some z) ↔ y = z := by rw [hlast]; simp
    by_cases hz : y = z
    · subst hz
      simp only [if_neg hxney, if_pos rfl, hp0]
      simp; omega
    · simp only [if_neg hz, hp0, hz, decide_false]
      by_cases hxz : x = z
      · subst hxz; simp only [if_pos rfl]; simp; omega
      · simp [hxz]

end X1362
