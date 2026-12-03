import OMAStatements.S_mo_280031

open OMA.S_mo_280031

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    have hv : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hsum : 0 ≤ ∑ k : Fin n, |a k| :=
    Finset.sum_nonneg (fun k _ => abs_nonneg (a k))
  have hone : (1 : ℤ) ≤ 1 + 2 * ∑ k : Fin n, |a k| := by
    omega
  have hzero : (0 : ℤ) ≤ 1 + 2 * ∑ k : Fin n, |a k| := by
    omega
  have hbound (k : Fin n) : |a k| ≤ 1 + 2 * ∑ l : Fin n, |a l| := by
    have hk : |a k| ≤ ∑ l : Fin n, |a l| :=
      Finset.single_le_sum (fun l _ => abs_nonneg (a l)) (Finset.mem_univ k)
    omega
  have hsingle (k : Fin n) (c : ℤ) :
      (∑ l : Fin n, a l * (if l = k then c else 0)) = a k * c := by
    calc
      (∑ l : Fin n, a l * (if l = k then c else 0)) =
          a k * (if k = k then c else 0) := by
            apply Finset.sum_eq_single k
            · intro l _ hl
              simp [hl]
            · simp
      _ = a k * c := by simp
  by_cases ha : a i = 0
  · let x : Fin n → ℤ := fun k => if k = i then 1 else 0
    refine ⟨x, ⟨i, by simp [x]⟩, ?_, ?_⟩
    · change (∑ k : Fin n, a k * (if k = i then 1 else 0)) = 0
      rw [hsingle, ha, zero_mul]
    · intro k
      by_cases hk : k = i
      · subst k
        simpa [x] using hone
      · simpa [x, hk] using hzero
  · let x : Fin n → ℤ := fun k =>
      (if k = i then a j else 0) + (if k = j then -(a i) else 0)
    refine ⟨x, ⟨j, by simp [x, Ne.symm hij, ha]⟩, ?_, ?_⟩
    · change (∑ k : Fin n,
        a k * ((if k = i then a j else 0) + (if k = j then -(a i) else 0))) = 0
      simp only [mul_add, Finset.sum_add_distrib, hsingle]
      ring
    · intro k
      by_cases hki : k = i
      · subst k
        simpa [x, hij] using hbound j
      · by_cases hkj : k = j
        · subst k
          simpa [x, Ne.symm hij] using hbound i
        · simpa [x, hki, hkj] using hzero
