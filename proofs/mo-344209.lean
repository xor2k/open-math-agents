import OMAStatements.S_mo_344209
import Mathlib

open OMA.S_mo_344209

theorem OMA.solution : type_of% @OMA.S_mo_344209.main := by
  have h1_ne : (1 : ℂ) ≠ 0 := by norm_num
  have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro u y
    constructor
    · intro h
      have hprod : (y - (u ^ 2 - 1) * u) * (y + (u ^ 2 - 1) * u) = 0 :=
        calc
          (y - (u ^ 2 - 1) * u) * (y + (u ^ 2 - 1) * u) =
              y ^ 2 - ((u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2) := by ring
          _ = ((u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2) - ((u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2) :=
              congrArg (fun z : ℂ => z - ((u ^ 2 - 1) ^ 3 + (u ^ 2 - 1) ^ 2)) h
          _ = 0 := by ring
      rcases mul_eq_zero.mp hprod with hy1 | hy2
      · left
        calc
          y = (y - (u ^ 2 - 1) * u) + (u ^ 2 - 1) * u := by ring
          _ = 0 + (u ^ 2 - 1) * u := congrArg (fun z : ℂ => z + (u ^ 2 - 1) * u) hy1
          _ = (u ^ 2 - 1) * u := by ring
      · right
        calc
          y = (y + (u ^ 2 - 1) * u) - (u ^ 2 - 1) * u := by ring
          _ = 0 - (u ^ 2 - 1) * u := congrArg (fun z : ℂ => z - (u ^ 2 - 1) * u) hy2
          _ = -((u ^ 2 - 1) * u) := by ring
    · rintro (rfl | rfl)
      · ring
      · ring
  · intro u
    constructor
    · intro h
      have hprod : (2 : ℂ) * (u * ((u - 1) * (u + 1))) = 0 :=
        calc
          (2 : ℂ) * (u * ((u - 1) * (u + 1))) =
              (u ^ 2 - 1) * u + (u ^ 2 - 1) * u := by ring
          _ = (u ^ 2 - 1) * u + -((u ^ 2 - 1) * u) :=
              congrArg (fun z : ℂ => (u ^ 2 - 1) * u + z) h
          _ = 0 := by ring
      rcases mul_eq_zero.mp hprod with h2 | hu_rest
      · exact False.elim (h2_ne h2)
      · rcases mul_eq_zero.mp hu_rest with hu0 | hu_pm
        · left
          exact hu0
        · rcases mul_eq_zero.mp hu_pm with hu1 | hum1
          · right
            left
            calc
              u = (u - 1) + 1 := by ring
              _ = 0 + 1 := congrArg (fun z : ℂ => z + 1) hu1
              _ = 1 := by ring
          · right
            right
            calc
              u = (u + 1) - 1 := by ring
              _ = 0 - 1 := congrArg (fun z : ℂ => z - 1) hum1
              _ = -1 := by ring
    · rintro (rfl | rfl | rfl)
      · ring
      · ring
      · ring
  · rintro u (rfl | rfl | rfl)
    · intro h
      apply h1_ne
      calc
        (1 : ℂ) = -(3 * (0 : ℂ) ^ 2 - 1) := by ring
        _ = -0 := congrArg (fun z : ℂ => -z) h
        _ = 0 := by ring
    · intro h
      apply h2_ne
      calc
        (2 : ℂ) = 3 * (1 : ℂ) ^ 2 - 1 := by ring
        _ = 0 := h
    · intro h
      apply h2_ne
      calc
        (2 : ℂ) = 3 * (-1 : ℂ) ^ 2 - 1 := by ring
        _ = 0 := h
