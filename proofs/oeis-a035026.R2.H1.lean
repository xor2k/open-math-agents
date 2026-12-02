import OMAReductions.R_oeis_a035026_R2
import Mathlib

/-!
Trial division through 31 certifies primality below 992. Counting the ordered prime pairs
then gives the cardinality and greatest index of each tabulated fibre.
-/

namespace A035026

open OMA.S_oeis_a035026

/-- The bit at position `p` indicates primality for `p < 992`. -/
private def primeBits : ℕ :=
  0x808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

private def trialPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 30).all (fun d => decide (p < d * d) || p % d != 0)

private theorem trialPrime_correct {p : ℕ} (hp : p < 992) : trialPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range'_1, Bool.or_eq_true, bne_iff_ne, Nat.dvd_iff_mod_eq_zero]
  have hs : p.sqrt < 32 := Nat.sqrt_lt.mpr (by omega)
  constructor
  · rintro ⟨hp2, h⟩
    refine ⟨hp2, fun d hd hds => ?_⟩
    exact (h d ⟨hd, by omega⟩).resolve_left (Nat.not_lt.mpr (Nat.le_sqrt.mp hds))
  · rintro ⟨hp2, h⟩
    refine ⟨hp2, fun d hd => ?_⟩
    by_cases hlt : p < d * d
    · exact Or.inl hlt
    · exact Or.inr (h d hd.1 (Nat.le_sqrt.mpr (Nat.le_of_not_gt hlt)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem primeBits_check :
    (List.range 992).all (fun p => primeBits.testBit p == trialPrime p) = true := by
  decide +kernel

private theorem primeBits_correct {p : ℕ} (hp : p < 992) :
    primeBits.testBit p = true ↔ p.Prime := by
  have he := List.all_eq_true.mp primeBits_check p (List.mem_range.mpr hp)
  rw [beq_iff_eq.mp he, trialPrime_correct hp]

private def primePairCount (n : ℕ) : ℕ :=
  ((Finset.Ico 1 (2 * n)).filter fun j =>
    primeBits.testBit j && primeBits.testBit (2 * n - j)).card

private theorem primePairCount_eq (n : ℕ) (hn : n < 497) : primePairCount n = a n := by
  unfold primePairCount a
  congr 1
  apply Finset.filter_congr
  intro j hj
  obtain ⟨hj1, hjlt⟩ := Finset.mem_Ico.mp hj
  rw [Bool.and_eq_true, primeBits_correct (by omega : j < 992),
    primeBits_correct (by omega : 2 * n - j < 992)]

/-- Ordered prime-pair counts indexed by `n`, starting at zero. -/
private def values : List ℕ :=
  [0, 0, 1, 1, 2, 3, 2, 3, 4, 4, 4, 5, 6, 5, 4, 6, 4, 7, 8, 3,
   6, 8, 6, 7, 10, 8, 6, 10, 6, 7, 12, 5, 10, 12, 4, 10, 12, 9, 10, 14,
   8, 9, 16, 9, 8, 18, 8, 9, 14, 6, 12, 16, 10, 11, 16, 12, 14, 20, 12, 11,
   24, 7, 10, 20, 6, 14, 18, 11, 10, 16, 14, 15, 22, 11, 10, 24, 8, 16, 22, 9,
   16, 20, 10, 11, 26, 18, 12, 22, 14, 13, 28, 12, 16, 26, 10, 16, 22, 13, 18, 26,
   16, 17, 28, 13, 14, 38, 12, 15, 26, 13, 18, 22, 14, 13, 24, 18, 14, 30, 18, 18,
   36, 16, 18, 32, 12, 18, 32, 17, 16, 28, 20, 17, 32, 16, 18, 38, 14, 21, 32, 13,
   28, 32, 16, 24, 34, 20, 16, 38, 16, 21, 42, 17, 20, 30, 16, 24, 34, 17, 20, 30,
   22, 22, 40, 13, 20, 48, 12, 21, 38, 18, 26, 34, 20, 17, 32, 26, 20, 40, 18, 19,
   44, 15, 28, 36, 16, 28, 36, 20, 22, 44, 26, 19, 38, 23, 18, 54, 22, 21, 42, 13,
   28, 34, 22, 26, 40, 26, 22, 42, 20, 22, 60, 21, 24, 42, 18, 28, 38, 26, 22, 42,
   28, 26, 42, 23, 26, 54, 24, 23, 48, 17, 32, 56, 24, 25, 48, 30, 26, 46, 28, 21,
   58, 21, 28, 46, 18, 38, 44, 26, 26, 46, 26, 29, 54, 30, 28, 64, 22, 27, 46, 22,
   34, 48, 22, 29, 50, 28, 34, 44, 26, 27, 60, 19, 26, 60, 22, 38, 46, 21, 22, 46,
   36, 27, 48, 25, 26, 62, 22, 32, 52, 24, 38, 50, 24, 25, 58, 32, 30, 54, 24, 30,
   64, 24, 28, 54, 26, 40, 52, 29, 38, 52, 36, 33, 62, 23, 32, 82, 20, 27, 56, 30,
   36, 50, 34, 32, 54, 42, 30, 58, 26, 38, 82, 27, 32, 62, 22, 42, 66, 29, 34, 56,
   42, 32, 60, 32, 32, 78, 22, 37, 60, 27, 48, 62, 36, 37, 48, 32, 34, 74, 28, 29,
   78, 28, 30, 62, 30, 42, 62, 29, 38, 58, 36, 38, 62, 35, 38, 78, 28, 34, 70, 29,
   42, 60, 34, 33, 62, 52, 36, 64, 32, 29, 88, 28, 36, 60, 30, 44, 68, 33, 28, 76,
   42, 31, 64, 32, 28, 78, 36, 40, 68, 33, 40, 58, 32, 42, 68, 44, 44, 66, 36, 33,
   102, 35, 34, 64, 30, 50, 62, 40, 38, 78, 36, 33, 66, 33, 42, 92, 36, 38, 72, 27,
   50, 78, 42, 35, 74, 46, 38, 68, 40, 37, 96, 30, 34, 68, 30, 62, 62, 39, 36, 70,
   46, 39, 94, 35, 36, 86, 34, 39, 72, 36, 48, 68, 36, 40, 66, 50, 46, 74, 38, 43,
   90, 32, 36, 90, 34, 54, 64, 33, 38, 70, 52, 33, 78, 40, 46, 104, 26]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem values_check : (List.range 497).map primePairCount = values := by
  decide +kernel

private theorem values_correct {n : ℕ} (hn : n < 497) :
    values.getD n 0 = primePairCount n := by
  rw [← values_check, ← List.getElem_eq_getD (h := by simpa), List.getElem_map, List.getElem_range]

private def fiber (k : ℕ) : Finset ℕ :=
  (Finset.Ico 1 497).filter fun n => values.getD n 0 = k

private theorem fiber_eq (k : ℕ) : fiber k = (Finset.Ico 1 497).filter (fun n => a n = k) := by
  apply Finset.filter_congr
  intro n hn
  have hlt := (Finset.mem_Ico.mp hn).2
  rw [values_correct hlt, primePairCount_eq n hlt]

end A035026

open A035026 OMA.S_oeis_a035026 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a035026_R2.H1 := by
  have hlast : ∀ i : Fin lastIndices.length,
      lastIndices[i] ∈ fiber i.val ∧ (fiber i.val).sup id = lastIndices[i] := by
    decide +kernel
  have hcounts : ∀ i : Fin counts.length, (fiber i.val).card = counts[i] := by
    decide +kernel
  unfold OMA.R_oeis_a035026_R2.H1
  simp only [← fiber_eq]
  refine ⟨fun i => ⟨(hlast i).1, ?_⟩, hcounts⟩
  intro n hn
  calc
    n ≤ (fiber i.val).sup id := Finset.le_sup (f := id) hn
    _ = lastIndices[i] := (hlast i).2
