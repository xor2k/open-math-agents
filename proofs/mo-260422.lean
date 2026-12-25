import OMAStatements.S_mo_260422
import Mathlib

open OMA.S_mo_260422

theorem OMA.solution : type_of% @OMA.S_mo_260422.main := by
  refine ⟨?_, fun _ _ _ _ _ _ h1 h0 => by linarith⟩
  intro k _ Em1 E0 _ _ _ _ _ _ d
  have hrn : Module.finrank k (LinearMap.range d) + Module.finrank k (LinearMap.ker d) =
      Module.finrank k Em1 := LinearMap.finrank_range_add_finrank_ker d
  have hq : Module.finrank k (E0 ⧸ LinearMap.range d) + Module.finrank k (LinearMap.range d) =
      Module.finrank k E0 := Submodule.finrank_quotient_add_finrank (LinearMap.range d)
  have hchi : (Module.finrank k (LinearMap.ker d) : ℤ) -
      (Module.finrank k (E0 ⧸ LinearMap.range d) : ℤ) =
      (Module.finrank k Em1 : ℤ) - (Module.finrank k E0 : ℤ) := by omega
  refine ⟨hchi, by omega, ?_⟩
  constructor
  · intro heq
    have h0 : Module.finrank k (E0 ⧸ LinearMap.range d) = 0 := by omega
    have hsub : Subsingleton (E0 ⧸ LinearMap.range d) :=
      Module.finrank_zero_iff.mp h0
    intro y
    have hq0 : Submodule.Quotient.mk (p := LinearMap.range d) y = 0 := hsub.elim _ _
    exact (Submodule.Quotient.mk_eq_zero _).mp hq0
  · intro hsurj
    have htop : LinearMap.range d = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [htop, finrank_top] at hrn
    omega
