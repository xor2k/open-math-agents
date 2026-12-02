import OMAStatements.S_mo_496151

-- The subset {a | a ∉ f a} differs from f a at a for every a.
-- adapted from `OMA.solution` in proofs/mo-287656.lean
theorem OMA.solution : type_of% @OMA.S_mo_496151.main :=
  fun _ f => Function.cantor_surjective f
