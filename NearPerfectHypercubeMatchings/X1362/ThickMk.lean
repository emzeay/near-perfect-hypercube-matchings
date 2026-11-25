import X1362.RepairBase

/-!
# A standard choice of thickening pairs

Pairs `(2k, 2k+1)` of coordinates of `Q_N`, for `2h ≤ N` (**`thickStd`**).
-/

namespace X1362

/-- **Standard thickening pairs.** -/
def thickStd (N h : ℕ) (hh : 2 * h ≤ N) : ThickPairs N h where
  a := fun k => ⟨2 * k.1, by omega⟩
  b := fun k => ⟨2 * k.1 + 1, by omega⟩
  hab := fun k h => by simp [Fin.ext_iff] at h
  ha := fun k l h => by simp [Fin.ext_iff] at h; exact Fin.ext h
  hb := fun k l h => by simp [Fin.ext_iff] at h; exact Fin.ext h
  hdisj := fun k l h => by simp [Fin.ext_iff] at h; omega

end X1362
