import OMAStatements.S_mo_324762
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324762.main := by
  intro A _ B I
  have h : RingHom.ker ((Ideal.Quotient.mk I).comp B.subtype) = I.comap B.subtype := by
    ext x; simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨(Ideal.quotEquivOfEq h.symm).trans (RingHom.quotientKerEquivRange _)⟩
