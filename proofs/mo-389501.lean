import OMAStatements.S_mo_389501
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_389501.main := by
  dsimp only
  intro h
  simp [OMA.S_mo_389501.om, OMA.S_mo_389501.qmul, OMA.S_mo_389501.qc,
    OMA.S_mo_389501.qa, OMA.S_mo_389501.qs] at h
  norm_num at h
