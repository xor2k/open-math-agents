import OMAStatements.S_mo_179894
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_179894.main := by
  intro d hd
  unfold OMA.S_mo_179894.cone
  constructor
  · rintro ⟨a, b, h⟩
    by_cases h1 : d = 1
    · subst h1
      exact one_dvd 2
    · obtain ⟨ha, hb, hab⟩ := (h a b).2 ⟨0, 0, by simp, rfl, rfl⟩
      obtain ⟨i, j, -, hi, -⟩ := (h 1 (d - 1)).1
        ⟨by omega, by omega, by rw [show 1 + (d - 1) = d by omega]⟩
      obtain ⟨k, l, -, -, hl⟩ := (h (d - 1) 1).1
        ⟨by omega, by omega, by rw [show d - 1 + 1 = d by omega]⟩
      rwa [show a + b = 2 by omega] at hab
  · intro h2
    refine ⟨1, 1, fun x y => ⟨?_, ?_⟩⟩
    · rintro ⟨hx, hy, hxy⟩
      refine ⟨x - 1, y - 1, ?_, by omega, by omega⟩
      rw [show x - 1 + (y - 1) = x + y - 2 by omega]
      exact Nat.dvd_sub hxy h2
    · rintro ⟨i, j, hij, rfl, rfl⟩
      refine ⟨by omega, by omega, ?_⟩
      rw [show 1 + i + (1 + j) = i + j + 2 by omega]
      exact dvd_add hij h2
