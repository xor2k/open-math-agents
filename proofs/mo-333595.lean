import OMAStatements.S_mo_333595
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_333595.main := by
  refine ⟨?_, fun d hd h0 h => h hd, by decide, ?_, ?_, ?_⟩
  · intro NS _ intP C H hC hH
    refine ⟨fun D hD h => by omega, ?_⟩
    intro m R hRC hHR hR h1 h2
    simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
      nsmul_eq_mul] at h1 h2
    have hm1 : (1 : ℤ) ≤ m := by
      by_contra hlt
      nlinarith
    have hm2 : (m : ℤ) ≤ 1 := by
      by_contra hlt
      nlinarith
    have hm : (m : ℤ) = 1 := le_antisymm hm2 hm1
    rw [hm] at h2
    exact ⟨by exact_mod_cast hm, hR (by linarith)⟩
  · intro x y
    simp only [OMA.S_mo_333595.blPair]
    ring
  · intro a
    simp only [OMA.S_mo_333595.blPair]
    ring
  · intro k hk
    simp only [OMA.S_mo_333595.blPair]
    constructor
    · ring
    · nlinarith
