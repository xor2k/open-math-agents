import OMAStatements.S_mo_146080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146080.main := by
  intro G M _ p ρ inj fixed c n
  induction n with
  | zero =>
    rintro ⟨x, hx⟩
    exact ⟨x, fun g => by simpa using hx g⟩
  | succ n ih =>
    rintro ⟨x, hx⟩
    obtain ⟨z, rfl⟩ := fixed x (fun g => ⟨p ^ n • c g, by rw [hx g, pow_succ', mul_smul]⟩)
    refine ih ⟨z, fun g => inj ?_⟩
    have h := hx g
    rw [map_nsmul, ← nsmul_sub, pow_succ', mul_smul] at h
    exact h
