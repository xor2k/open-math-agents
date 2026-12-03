import OMAReductions.R_mo_37529_R1
import Mathlib

private lemma gap_of_ediv_lt {x y w : ℤ} (hw : 0 < w) (h : x / w < y / w) :
    w - x % w + y % w ≤ y - x := by
  have hx := Int.mul_ediv_add_emod x w
  have hy := Int.mul_ediv_add_emod y w
  have hmul := mul_le_mul_of_nonneg_left (show x / w + 1 ≤ y / w by omega) hw.le
  rw [mul_add, mul_one] at hmul
  omega

theorem OMA.solution : OMA.R_mo_37529_R1.H2 := by
  intro lam N hlam hN
  let w : ℤ := 2 * (N : ℤ)
  have hw : 0 < w := by dsimp [w]; omega
  have hwidth : w = 2 * (N : ℤ) := rfl
  have rem_nonneg (x : ℤ) : 0 ≤ x % w := Int.emod_nonneg x hw.ne'
  have rem_lt (x : ℤ) : x % w < w := Int.emod_lt_of_pos x hw
  -- The distance to the nearest multiple of the strip width.
  let fold (x : ℤ) := min (x % w) (w - x % w)
  have fold_nonneg (x : ℤ) : 0 ≤ fold x :=
    le_min (rem_nonneg x) (sub_nonneg.mpr (rem_lt x).le)
  have fold_le_rem (x : ℤ) : fold x ≤ x % w := min_le_left _ _
  have fold_le_compl (x : ℤ) : fold x ≤ w - x % w := min_le_right _ _
  have fold_le (x : ℤ) : fold x ≤ (N : ℤ) := by
    have := fold_le_rem x
    have := fold_le_compl x
    omega
  let f (x : ℤ) : Fin (N + 1) := ⟨(fold x).toNat, by have := fold_le x; omega⟩
  have f_eq (x : ℤ) : ((f x).val : ℤ) = fold x :=
    Int.toNat_of_nonneg (fold_nonneg x)
  refine ⟨f, ?_, ?_⟩
  · have contract (x y : ℤ) (h : x / w ≤ y / w) :
        (fold x - fold y).natAbs ≤ (x - y).natAbs := by
      rcases lt_or_eq_of_le h with hlt | heq
      · have hgap := gap_of_ediv_lt hw hlt
        have hx := fold_nonneg x
        have hy := fold_nonneg y
        have h₁ := fold_le_compl x
        have h₂ := fold_le_rem y
        have := rem_lt x
        have := rem_nonneg y
        omega
      · have hx := Int.mul_ediv_add_emod x w
        have hy := Int.mul_ediv_add_emod y w
        rw [heq] at hx
        dsimp only [fold]
        simp only [min_def]
        split <;> split <;> omega
    intro x y
    rw [f_eq, f_eq]
    rcases le_total (x / w) (y / w) with h | h
    · exact contract x y h
    · simpa only [← neg_sub x y, ← neg_sub (fold x) (fold y), Int.natAbs_neg]
        using contract y x h
  · have same_strip {x y : ℤ} (h : (x - y).natAbs < lam)
        (hx : (lam : ℤ) ≤ fold x) (hy : (lam : ℤ) ≤ fold y) : x / w = y / w := by
      have h₁ := fold_le_rem x
      have h₂ := fold_le_rem y
      have h₃ := rem_lt x
      have h₄ := rem_lt y
      rcases lt_trichotomy (x / w) (y / w) with hlt | heq | hgt
      · have := gap_of_ediv_lt hw hlt
        omega
      · exact heq
      · have := gap_of_ediv_lt hw hgt
        omega
    -- Shifting by half a period swaps the two collars.
    have fold_add (x : ℤ) : fold x + fold (x + (N : ℤ)) = N := by
      have h₀ := rem_nonneg x
      have h₁ := rem_lt x
      dsimp only [fold]
      rw [← Int.emod_add_emod x w (N : ℤ)]
      by_cases hr : x % w < (N : ℤ)
      · rw [Int.emod_eq_of_lt (by omega : 0 ≤ x % w + (N : ℤ)) (by omega : _ < w)]
        simp only [min_def]
        split <;> split <;> omega
      · have hrem : (x % w + (N : ℤ)) % w = x % w + (N : ℤ) - w := by
          calc
            _ = (x % w + (N : ℤ) - w + w) % w := by rw [sub_add_cancel]
            _ = _ := by
              rw [Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hrem]
        simp only [min_def]
        split <;> split <;> omega
    have shifted_lower_bound (x : ℤ) (hx : (f x).val ≤ N - lam) :
        (lam : ℤ) ≤ fold (x + (N : ℤ)) := by
      have := fold_add x
      have := f_eq x
      omega
    intro x y hxy
    constructor
    · intro hx hy
      exact same_strip hxy (by rw [← f_eq]; exact_mod_cast hx)
        (by rw [← f_eq]; exact_mod_cast hy)
    · intro hx hy
      have hshift : ((x + (N : ℤ)) - (y + (N : ℤ))).natAbs < lam := by
        simpa only [add_sub_add_right_eq_sub] using hxy
      exact same_strip hshift (shifted_lower_bound x hx) (shifted_lower_bound y hy)
