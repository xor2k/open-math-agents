import OMAStatements.S_mo_418885
open OMA.S_mo_418885

theorem OMA.solution : type_of% @OMA.S_mo_418885.main := by
  intro r d hd hdr
  have hr : 0 < r := hd.trans hdr
  have h := ((hasDerivAt_id r).div_const d).log
    (div_ne_zero hr.ne' hd.ne')
  simp only [id_eq] at h
  convert h.div_const (2 * Real.pi) using 1 <;> try rfl
  field_simp [hr.ne', hd.ne', Real.pi_ne_zero]
