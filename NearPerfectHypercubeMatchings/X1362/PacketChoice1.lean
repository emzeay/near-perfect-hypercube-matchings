import X1362.PacketJoint

/-!
# Simultaneous physical choices, part 1: positions and endpoints

`packet-transport.md` l. 178–198. A packet request fixes two rows, a tag
`z`, and the sign case. Its labels sit at three positions (`a, b, a+b`) or
nine positions (`a+c, a+e, a+c+e, …`). An assignment of the four supports
places the packet.
-/

namespace X1362

open Finset

/-- The three positions `a, b, a+b` (symbols `1, 2`). -/
def pos3 : Finset (Finset (Fin 5)) := {{1}, {2}, {1, 2}}

/-- The nine positions `v + t`, `v ∈ {a, b, a+b}`, `t ∈ {c, e, c+e}`. -/
def pos9 : Finset (Finset (Fin 5)) :=
  {{1, 3}, {1, 4}, {1, 3, 4}, {2, 3}, {2, 4}, {2, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 2, 3, 4}}

/-- The positions of a packet in each sign case. -/
def positions (neg : Bool) : Finset (Finset (Fin 5)) := if neg then pos3 else pos9

lemma card_positions_le (neg : Bool) : (positions neg).card ≤ 9 := by
  cases neg <;> decide

lemma positions_ok (neg : Bool) : ∀ J ∈ positions neg, J.Nonempty ∧ 0 ∉ J ∧ 1 ≤ J.card ∧
    J.card ≤ 4 := by
  cases neg <;> decide

/-- Off-diagonal unordered pairs of positions: at most `36`. -/
lemma card_offDiag_sym2_le (neg : Bool) :
    ((positions neg).sym2.filter fun e => ¬ e.IsDiag).card ≤ 36 := by
  cases neg <;> decide

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- A packet request. -/
structure PacketReq (ι : Type*) (m : ℕ) where
  src : ι
  dst : ι
  z : Cube m
  neg : Bool
  forb : Finset (Cube m)

/-- The labels of a placed packet. -/
def PacketReq.labs (q : PacketReq ι m) (f : Fin m → Fin 5) : Finset (Cube m) :=
  (positions q.neg).image fun J => labelOf q.z J f

/-- The endpoints of a placed packet: each label in both rows. -/
def PacketReq.ends (q : PacketReq ι m) (f : Fin m → Fin 5) : Finset (ι × Cube m) :=
  (q.labs f).image (fun w => (q.src, w)) ∪ (q.labs f).image (fun w => (q.dst, w))

lemma PacketReq.card_ends_le (q : PacketReq ι m) (f : Fin m → Fin 5) : (q.ends f).card ≤ 18 := by
  unfold PacketReq.ends PacketReq.labs
  have h := card_positions_le q.neg
  have h1 := card_image_le (s := positions q.neg) (f := fun J => labelOf q.z J f)
  calc _ ≤ _ := card_union_le _ _
    _ ≤ (q.labs f).card + (q.labs f).card := add_le_add card_image_le card_image_le
    _ ≤ 18 := by unfold PacketReq.labs; omega

/-- An admissible placement: good supports, no forbidden label, and no pair
of `P` among the packet's own endpoints. The last condition includes the
rungs themselves, so none is prescribed. -/
def PacketReq.Adm (q : PacketReq ι m) (P : SimpleGraph (ι × Cube m)) (f : Fin m → Fin 5) :
    Prop :=
  (∀ s ∈ suppSyms, Odd (suppSize f s) ∧ 3 ≤ suppSize f s) ∧
    (∀ J ∈ positions q.neg, labelOf q.z J f ∉ q.forb) ∧
    ∀ p ∈ q.ends f, ∀ p' ∈ q.ends f, ¬ P.Adj p p'

end X1362
