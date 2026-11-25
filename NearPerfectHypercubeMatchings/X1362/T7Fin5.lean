import X1362.T7Fin4

/-!
# Theorem 7, stage F: numerical bounds

`sparse-signed-completion.md` l. 156–164 and 270–285. With `d ≤ B_* = 14r+12`
and `d + m = n ≥ 64r + 256`, the routing deficit
`D = (2m-1)((2^d-1)(m+1)+2) + 2^d` of Lemma 6 is at most `5·2^d n²`.
The buffer class size `W = 2^{m-1}` exceeds `64(5·2^d n² + 4·2^d + 16r + 2)`.
-/

namespace X1362

lemma routing_D_le {d m n : ℕ} (hm : 5 ≤ m) (hmn : m ≤ n) :
    (2 * m - 1) * ((2 ^ d - 1) * (m + 1) + 2) + 2 ^ d ≤ 5 * 2 ^ d * n ^ 2 := by
  obtain ⟨V, hV⟩ : ∃ V, 2 ^ d = V + 1 := ⟨2 ^ d - 1, by have := Nat.one_le_two_pow (n := d); omega⟩
  rw [hV, Nat.add_sub_cancel]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 5 := ⟨m - 5, by omega⟩
  have h2 : 2 * (m' + 5) - 1 = 2 * m' + 9 := by omega
  rw [h2]
  have hn : m' + 5 ≤ n := hmn
  have hn2 : (m' + 5) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
  have h3 := Nat.mul_le_mul_left (5 * (V + 1)) hn2
  have h4 : (2 * m' + 9) * (V * (m' + 5 + 1) + 2) + (V + 1) ≤ 5 * (V + 1) * (m' + 5) ^ 2 := by
    ring_nf; nlinarith [Nat.zero_le (V * m'), Nat.zero_le (V * m' ^ 2), Nat.zero_le (m' ^ 2)]
  linarith

lemma big_W {r d m n : ℕ} (hr : 1 ≤ r) (hn : 64 * r + 256 ≤ n) (hd : d ≤ 14 * r + 12)
    (hdm : d + m = n) :
    64 * (5 * 2 ^ d * n ^ 2 + 4 * 2 ^ d + 16 * r + 2) < 2 ^ (m - 1) := by
  set k := n / 2
  have hk : 9 ≤ k := by omega
  have hk4 := four_sq_lt_two_pow k hk
  have hnk : n ≤ 2 * k + 1 := by omega
  set t := m - 1 - d
  have ht : m - 1 = d + t := by omega
  have hkt : k + 10 ≤ t := by omega
  have h2t : 2 ^ (k + 10) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) hkt
  rw [pow_add] at h2t
  have hn2 : n ^ 2 ≤ 9 * k ^ 2 := by nlinarith
  have hr16 : 16 * r + 6 ≤ n ^ 2 := by nlinarith
  have hV : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [ht, pow_add]
  have h384 : 384 * n ^ 2 < 2 ^ t := by nlinarith
  have : 64 * (5 * 2 ^ d * n ^ 2 + 4 * 2 ^ d + 16 * r + 2) ≤ 2 ^ d * (384 * n ^ 2) := by
    nlinarith
  calc 64 * (5 * 2 ^ d * n ^ 2 + 4 * 2 ^ d + 16 * r + 2) ≤ 2 ^ d * (384 * n ^ 2) := this
    _ < 2 ^ d * 2 ^ t := Nat.mul_lt_mul_of_pos_left h384 (by positivity)

end X1362
