import OMAStatements.S_mo_423993
import Mathlib

open InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_423993.main := by
  intro r R a b hr hR
  have hlog : Real.log R - Real.log r ≠ 0 := by
    have := Real.log_lt_log hr hR
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro z hz _
    have hz0 : z ≠ 0 := by
      intro h; subst h; simp at hz; linarith
    have h1 : HarmonicAt (fun z : ℂ => Real.log ‖z‖) z :=
      (analyticAt_id).harmonicAt_log_norm (f := id) hz0
    have h2 := ((h1.sub (harmonicAt_const (Real.log r))).const_smul
      (c := (b-a)/(Real.log R-Real.log r))).add (harmonicAt_const (x := z) a)
    refine (harmonicAt_congr_nhds ?_).1 h2
    exact Filter.Eventually.of_forall (fun w => by
        simp [OMA.S_mo_423993.solution, smul_eq_mul]; ring)
  · intro z hz
    simp [OMA.S_mo_423993.solution, hz]
  · intro z hz
    simp [OMA.S_mo_423993.solution, hz]
    field_simp
    ring
