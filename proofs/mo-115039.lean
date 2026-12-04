import OMAStatements.S_mo_115039
open OMA.S_mo_115039
open PowerSeries

theorem OMA.solution : type_of% @OMA.S_mo_115039.main := by
  intro m hm
  rintro ⟨u, hu⟩
  have hmpos : 0 < m := by omega
  have hm0 : m ≠ 0 := Nat.ne_of_gt hmpos
  have hzero : coeff 0 (expand m hm0 u) = coeff 0 (X ^ m * (1 + u)) :=
    congrArg (fun v : PowerSeries ℝ => coeff 0 v) hu
  rw [coeff_expand, if_pos (dvd_zero m), Nat.zero_div, coeff_X_pow_mul',
    if_neg (by omega : ¬ m ≤ 0)] at hzero
  have hone : coeff m (expand m hm0 u) = coeff m (X ^ m * (1 + u)) :=
    congrArg (fun v : PowerSeries ℝ => coeff m v) hu
  rw [coeff_expand, if_pos (dvd_refl m), Nat.div_self hmpos, coeff_X_pow_mul',
    if_pos (le_refl m), Nat.sub_self, map_add, coeff_one, if_pos rfl,
    hzero, add_zero] at hone
  have hndvd : ¬ m ∣ 1 + m := by
    intro hd
    have hd' : m ∣ 1 := by
      simpa using Nat.dvd_sub hd (dvd_refl m)
    have hle := Nat.le_of_dvd (by decide : 0 < 1) hd'
    omega
  have hnext : coeff (1 + m) (expand m hm0 u) =
      coeff (1 + m) (X ^ m * (1 + u)) :=
    congrArg (fun v : PowerSeries ℝ => coeff (1 + m) v) hu
  rw [coeff_expand, if_neg hndvd, coeff_X_pow_mul, map_add, coeff_one,
    if_neg (by decide : (1 : ℕ) ≠ 0), zero_add, hone] at hnext
  exact zero_ne_one hnext
