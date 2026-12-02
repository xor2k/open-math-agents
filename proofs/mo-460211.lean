import OMAStatements.S_mo_460211

open scoped BigOperators

private theorem selectSorted (r b : Fin 10 → ℕ) (hr : Monotone r) :
    ∃ S : Finset (Fin 10), S.card = 4 ∧
      ∑ i, r i ≤ 3 * ∑ i ∈ S, r i ∧ ∑ i, b i ≤ 3 * ∑ i ∈ S, b i := by
  let A : Finset (Fin 10) := {0, 3, 6, 9}
  let B : Finset (Fin 10) := {1, 4, 7, 9}
  let C : Finset (Fin 10) := {2, 5, 8, 9}
  have sumA (f : Fin 10 → ℕ) : ∑ i ∈ A, f i = f 0 + (f 3 + (f 6 + f 9)) := by
    simp (disch := decide) only [A, Finset.sum_insert, Finset.sum_singleton]
  have sumB (f : Fin 10 → ℕ) : ∑ i ∈ B, f i = f 1 + (f 4 + (f 7 + f 9)) := by
    simp (disch := decide) only [B, Finset.sum_insert, Finset.sum_singleton]
  have sumC (f : Fin 10 → ℕ) : ∑ i ∈ C, f i = f 2 + (f 5 + (f 8 + f 9)) := by
    simp (disch := decide) only [C, Finset.sum_insert, Finset.sum_singleton]
  have rle {i j : Fin 10} (h : i ≤ j) : r i ≤ r j := hr h
  -- In each consecutive triple after box 0, the last box bounds the other two.
  have redA : ∑ i, r i ≤ 3 * ∑ i ∈ A, r i := by
    rw [sumA]
    simp only [Fin.sum_univ_ofNat]
    have h13 := rle (show (1 : Fin 10) ≤ 3 by decide)
    have h23 := rle (show (2 : Fin 10) ≤ 3 by decide)
    have h46 := rle (show (4 : Fin 10) ≤ 6 by decide)
    have h56 := rle (show (5 : Fin 10) ≤ 6 by decide)
    have h79 := rle (show (7 : Fin 10) ≤ 9 by decide)
    have h89 := rle (show (8 : Fin 10) ≤ 9 by decide)
    omega
  have redAB : (∑ i ∈ A, r i) ≤ ∑ i ∈ B, r i := by
    rw [sumA, sumB]
    have h01 := rle (show (0 : Fin 10) ≤ 1 by decide)
    have h34 := rle (show (3 : Fin 10) ≤ 4 by decide)
    have h67 := rle (show (6 : Fin 10) ≤ 7 by decide)
    omega
  have redBC : (∑ i ∈ B, r i) ≤ ∑ i ∈ C, r i := by
    rw [sumB, sumC]
    have h12 := rle (show (1 : Fin 10) ≤ 2 by decide)
    have h45 := rle (show (4 : Fin 10) ≤ 5 by decide)
    have h78 := rle (show (7 : Fin 10) ≤ 8 by decide)
    omega
  -- The three choices cover every box, with the largest box in all three.
  have blueCover : (∑ i, b i) ≤ (∑ i ∈ A, b i) + (∑ i ∈ B, b i) + ∑ i ∈ C, b i := by
    rw [sumA, sumB, sumC]
    simp only [Fin.sum_univ_ofNat]
    omega
  by_cases blueA : ∑ i, b i ≤ 3 * ∑ i ∈ A, b i
  · exact ⟨A, by decide, redA, blueA⟩
  by_cases blueB : ∑ i, b i ≤ 3 * ∑ i ∈ B, b i
  · exact ⟨B, by decide, redA.trans (Nat.mul_le_mul_left 3 redAB), blueB⟩
  exact ⟨C, by decide, redA.trans (Nat.mul_le_mul_left 3 (redAB.trans redBC)), by omega⟩

theorem OMA.solution : type_of% @OMA.S_mo_460211.main := by
  intro red blue
  let e := Tuple.sort red
  obtain ⟨S, hcard, hred, hblue⟩ :=
    selectSorted (red ∘ e) (blue ∘ e) (Tuple.monotone_sort red)
  refine ⟨S.map e.toEmbedding, by simpa using hcard, ?_, ?_⟩
  · rw [Finset.sum_map, ← Equiv.sum_comp e red]
    exact hred
  · rw [Finset.sum_map, ← Equiv.sum_comp e blue]
    exact hblue
