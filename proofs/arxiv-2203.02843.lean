import OMAStatements.S_arxiv_2203_02843

open Finset
open OMA.S_arxiv_2203_02843

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_02843.main := by
  intro n r p hp j
  let w (i : ℕ) : ℤ := (r : ℤ) - p (j : ℕ) + p i
  let positive := (range (j : ℕ)).filter (fun i => (p (j : ℕ) : ℤ) - p i < r)
  have hpos (i : ℕ) : (p (j : ℕ) : ℤ) - p i < r ↔ 0 < w i := by
    dsimp [w]
    omega
  have hmem {i : ℕ} : i ∈ positive ↔ i < (j : ℕ) ∧ 0 < w i := by
    simp only [positive, mem_filter, mem_range, hpos]

  -- The first positive index, with j as the endpoint of the empty suffix.
  let starts := insert (j : ℕ) positive
  have hstarts : starts.Nonempty := ⟨j, mem_insert_self _ _⟩
  let k := starts.min' hstarts
  have hk_le (i : ℕ) (hi : i ∈ starts) : k ≤ i := starts.min'_le i hi
  have hkj : k ≤ (j : ℕ) := hk_le _ (mem_insert_self _ _)
  have hsuffix : positive = Ico k (j : ℕ) := by
    ext i
    rw [mem_Ico]
    constructor
    · intro hi
      exact ⟨hk_le _ (mem_insert_of_mem hi), (hmem.mp hi).1⟩
    · rintro ⟨hki, hij⟩
      have hkP : k ∈ positive := by
        rcases mem_insert.mp (starts.min'_mem hstarts) with heq | hmem
        · omega
        · exact hmem
      have hpki : p k ≤ p i := hp (lt_of_le_of_lt hki (hij.trans j.isLt))
        (hij.trans j.isLt) hki
      refine hmem.mpr ⟨hij, ?_⟩
      have hwk := (hmem.mp hkP).2
      dsimp [w] at hwk ⊢
      omega

  -- Replacing each term by its positive part bounds every suffix sum.
  have hsum : ∑ i ∈ positive, w i = ∑ i ∈ range (j : ℕ), max 0 (w i) := by
    simp only [positive, sum_filter, hpos]
    apply sum_congr rfl
    intro i _
    split_ifs with hi
    · exact (max_eq_right hi.le).symm
    · exact (max_eq_left (le_of_not_gt hi)).symm
  change (∑ i ∈ positive, w i) = (range ((j : ℕ) + 1)).sup' _ (suffixSum p r j)
  apply le_antisymm
  · rw [hsuffix]
    exact le_sup' (suffixSum p r j) (mem_range.mpr (Nat.lt_succ_of_le hkj))
  · apply sup'_le
    intro i _
    rw [hsum]
    change (∑ l ∈ Ico i (j : ℕ), w l) ≤ _
    calc
      _ ≤ ∑ l ∈ Ico i (j : ℕ), max 0 (w l) := sum_le_sum (fun l _ => le_max_right 0 (w l))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
        (fun l hl => mem_range.mpr (mem_Ico.mp hl).2) (fun l _ _ => le_max_left 0 (w l))
