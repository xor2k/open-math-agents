import OMAReductions.R_oeis_a275168_R1
import Mathlib

namespace OMA.OeisA275168

/-- Take the union of the translates of a bitset by the given offsets. -/
private def shiftUnion (bits : ℕ) (offsets : List ℕ) : ℕ :=
  offsets.foldr (fun offset acc => (bits <<< offset) ||| acc) 0

private theorem testBit_shiftUnion (bits : ℕ) (offsets : List ℕ) (n : ℕ) :
    (shiftUnion bits offsets).testBit n = true ↔
      ∃ offset ∈ offsets, ∃ m, bits.testBit m = true ∧ n = offset + m := by
  induction offsets with
  | nil => simp [shiftUnion]
  | cons offset offsets ih =>
    change ((bits <<< offset) ||| shiftUnion bits offsets).testBit n = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, ih, List.mem_cons]
    constructor
    · rintro (⟨hle, hbit⟩ | ⟨k, hk, h⟩)
      · exact ⟨offset, Or.inl rfl, n - offset, hbit, by omega⟩
      · exact ⟨k, Or.inr hk, h⟩
    · rintro ⟨k, rfl | hk, m, hm, he⟩
      · exact Or.inl ⟨by omega, by simpa [show n - k = m by omega] using hm⟩
      · exact Or.inr ⟨k, hk, m, hm, he⟩

private theorem testBit_shiftUnion_range (bits limit n : ℕ) (f : ℕ → ℕ) :
    (shiftUnion bits ((List.range limit).map f)).testBit n = true ↔
      ∃ k < limit, ∃ m, bits.testBit m = true ∧ n = f k + m := by
  rw [testBit_shiftUnion]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, m, hm, hn⟩
    exact ⟨k, hk, m, hm, hn⟩
  · rintro ⟨k, hk, m, hm, hn⟩
    exact ⟨f k, ⟨k, hk, rfl⟩, m, hm, hn⟩

private theorem testBit_shiftUnion_one (offsets : List ℕ) (n : ℕ) :
    (shiftUnion 1 offsets).testBit n = true ↔ n ∈ offsets := by
  simp only [testBit_shiftUnion, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨offset, ho, m, rfl, hn⟩
    simpa [hn] using ho
  · intro hn
    exact ⟨n, hn, 0, rfl, (Nat.add_zero n).symm⟩

/-- The sumset obtained by adding the squares, three times the squares, and the cubes. -/
private def representationBits : ℕ :=
  let squares := shiftUnion 1 ((List.range 428).map fun z => z ^ 2)
  let pairs := shiftUnion squares ((List.range 247).map fun y => 3 * y ^ 2)
  shiftUnion pairs ((List.range 57).map fun x => x ^ 3)

private theorem testBit_representationBits (n : ℕ) (hn : n ≤ 182842) :
    representationBits.testBit n = true ↔
      ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2 := by
  simp only [representationBits, testBit_shiftUnion_range,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨x, _, a, ⟨y, _, b, ⟨z, _, c, rfl, rfl⟩, rfl⟩, rfl⟩
    exact ⟨x, y, z, by simp [Nat.add_assoc]⟩
  · rintro ⟨x, y, z, rfl⟩
    have hx : x < 57 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left h 3
      norm_num at hpow
      omega
    have hy : y < 247 := by
      by_contra! h
      have hpow := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left h 2)
      norm_num at hpow
      omega
    have hz : z < 428 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left h 2
      norm_num at hpow
      omega
    exact ⟨x, hx, 3 * y ^ 2 + z ^ 2,
      ⟨y, hy, z ^ 2, ⟨z, hz, 0, rfl, by simp⟩, rfl⟩, Nat.add_assoc ..⟩

/-- The mask with a set bit at each positive index through 182842. -/
private def rangeBits : ℕ := ((1 <<< 182843) - 1) ^^^ 1

private theorem testBit_rangeBits (n : ℕ) :
    rangeBits.testBit n = decide (0 < n ∧ n ≤ 182842) := by
  have lowBits (width : ℕ) :
      (((1 : ℕ) <<< width) - 1).testBit n = decide (n < width) := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  rw [rangeBits, Nat.testBit_xor, lowBits]
  by_cases hn : n = 0
  · subst n
    decide
  · have hbit : (1 : ℕ).testBit n = false :=
      Bool.eq_false_iff.mpr (mt Nat.testBit_one_eq_true_iff_self_eq_zero.mp hn)
    rw [hbit, Bool.xor_false]
    exact Bool.decide_congr (by omega)

private def exceptions : List ℕ :=
  [6, 18, 23, 41, 42, 59, 78, 86, 96, 114,
   115, 123, 142, 187, 195, 205, 213, 214, 240, 261,
   262, 266, 303, 322, 329, 330, 383, 423, 478, 501,
   510, 581, 610, 618, 642, 682, 690, 698, 761, 774,
   807, 865, 870, 906, 959, 963, 990, 1206, 1222, 1230,
   1234, 1302, 1312, 1314, 1320, 1346, 1411, 1697, 1706, 1781,
   1896, 2067, 2086, 2111, 2130, 2194, 2310, 2427, 2446, 2571,
   2607, 2656, 2688, 2706, 2762, 2886, 2903, 3066, 3274, 3390,
   3750, 3930, 3966, 4174, 4272, 4290, 4446, 4570, 4758, 4778,
   4866, 5155, 5315, 5478, 5713, 5920, 6270, 6334, 6602, 6622,
   6944, 7146, 7179, 7187, 7242, 7773, 7854, 7926, 8070, 8530,
   8658, 9041, 9635, 10278, 10710, 11022, 11115, 11418, 12633, 13410,
   13982, 14082, 14290, 15874, 16126, 16315, 16434, 18730, 19670, 19998,
   20606, 23562, 25730, 30094, 30282, 32118, 37886, 44510, 47842, 49029,
   51198, 51810, 55590, 60270, 61206, 70286, 78486, 100266, 137490, 182842]

private theorem exceptionBits_eq :
    rangeBits &&& (rangeBits ^^^ representationBits) = shiftUnion 1 exceptions := by
  decide +kernel

private theorem mem_exceptions (n : ℕ) :
    n ∈ exceptions ↔
      0 < n ∧ n ≤ 182842 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2 := by
  rw [← testBit_shiftUnion_one, ← exceptionBits_eq, Nat.testBit_and, Nat.testBit_xor,
    testBit_rangeBits]
  by_cases hn : 0 < n ∧ n ≤ 182842
  · rw [decide_eq_true hn, ← testBit_representationBits n hn.2]
    cases representationBits.testBit n <;> simp [hn.1, hn.2]
  · rw [Bool.decide_false hn, ← and_assoc]
    simp [hn]

private theorem card_exceptions : exceptions.toFinset.card = 150 := by
  have hsorted : List.IsChain (· < ·) exceptions := by decide +kernel
  rw [List.toFinset_card_of_nodup hsorted.pairwise.nodup]
  rfl

end OMA.OeisA275168

open OMA.OeisA275168 in
theorem OMA.solution : OMA.R_oeis_a275168_R1.H1 := by
  unfold OMA.R_oeis_a275168_R1.H1
  constructor
  · have hset :
        {n : ℕ | 0 < n ∧ n ≤ 182842 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 3 * y ^ 2 + z ^ 2} =
          (exceptions.toFinset : Set ℕ) := by
      ext n
      exact (List.mem_toFinset.trans (mem_exceptions n)).symm
    rw [hset, Set.ncard_coe_finset]
    exact card_exceptions
  · have hn : 182842 ∈ exceptions := by decide
    exact ((mem_exceptions 182842).mp hn).2.2
