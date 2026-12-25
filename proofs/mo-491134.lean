import OMAStatements.S_mo_491134
import Mathlib

open OMA.S_mo_491134

theorem OMA.solution : type_of% @OMA.S_mo_491134.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X B C
    refine ⟨?_, ?_, ?_⟩
    · unfold dimBase; simp [Set.iUnion_eq_empty]
    · unfold dimBase
      constructor
      · intro hne
        by_contra hall
        push Not at hall
        apply hne
        ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact hall x
      · rintro ⟨x, hx⟩ huniv
        have hmem : x ∈ ⋃ n : ℕ, B n := huniv ▸ Set.mem_univ x
        obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
        exact hx n hn
    · intro hsub x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨n, hsub n hn⟩
  · intro X S U B Bs E n0 hEB hU s hs x hx
    exact Set.mem_iUnion.mpr ⟨n0, hU s hs (hEB hx)⟩
  · intro x
    constructor
    · constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-x))
        have hn1 : 1 ≤ n := by
          have hpos : 0 < 1 / (-x) := div_pos one_pos (by linarith)
          have hcast : (0 : ℝ) < (n : ℝ) := lt_trans hpos hn
          exact Nat.succ_le_of_lt (by exact_mod_cast hcast)
        refine ⟨n, hn1, ?_⟩
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlt : 1 / (n : ℝ) < -x := by
          rw [div_lt_iff₀ hnpos]
          have h := (div_lt_iff₀ (show 0 < -x by linarith)).mp hn
          linarith
        linarith
      · rintro ⟨n, _, h⟩
        have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg n)
        linarith
    · constructor
      · intro hx n _
        have hnn : (0 : ℝ) ≤ 1 / (n : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg n)
        linarith
      · intro hall
        by_contra hlt
        push Not at hlt
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-x))
        have hpos : 0 < 1 / (-x) := div_pos one_pos (by linarith)
        have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans hpos hn
        have hn1 : 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hnpos)
        have hge := hall n hn1
        have h1 : 1 < (n : ℝ) * (-x) := (div_lt_iff₀ (show 0 < -x by linarith)).mp hn
        have h2 : 1 / (n : ℝ) < -x := by rw [div_lt_iff₀ hnpos]; linarith
        linarith
  · intro C S U dot dots ⟨c, hc⟩ heq s hs
    exact ⟨c, by rw [heq s hs c]; exact hc⟩
