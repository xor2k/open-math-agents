import OMAStatements.S_mo_170341

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_170341.main) := by
  rintro ⟨ev, rhs, hconst, hrecip⟩
  have fixed (c : ℂ) (hc : c ≠ 0) : c = rhs 1 0 * ev 1 (C 1) 0 := by
    have h := hrecip 1 0 (C 1) (C c) (C_ne_zero.mpr one_ne_zero)
      (by simp) (C_ne_zero.mpr hc) (by simp)
    rwa [hconst c 1 hc, pow_one] at h
  have h : (1 : ℂ) = 2 := (fixed 1 one_ne_zero).trans (fixed 2 (by norm_num)).symm
  norm_num at h
