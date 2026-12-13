import OMAStatements.S_mo_511111
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_511111.main := by
  intro C _ A X m
  constructor
  · intro hm
    exact IsPullback.of_isLimit (PullbackCone.isLimitMkIdId m)
  · intro h
    exact PullbackCone.mono_of_isLimitMkIdId m h.isLimit
