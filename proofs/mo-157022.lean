import OMAStatements.S_mo_157022
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_157022.main := by
  intro A B _ _ f p q g hg hp hq a b hab
  obtain ⟨n, rfl⟩ := hg a
  obtain ⟨m, rfl⟩ := hg b
  have h : p (n • g) = p (m • g) := by rw [hq, hq, hab]
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at h
  have h2 : (n : ℚ) = m := mul_right_cancel₀ hp h
  have h3 : n = m := by exact_mod_cast h2
  rw [h3]
