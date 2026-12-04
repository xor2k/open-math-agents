import OMAStatements.S_mo_334712

open OMA.S_mo_334712
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_334712.main := by
  intro C _ _ _
  let : HasFiniteLimits C := hasFiniteLimits_of_hasTerminal_and_pullbacks
  let m : CartesianMonoidalCategory C := CartesianMonoidalCategory.ofHasFiniteProducts
  have b : @BraidedCategory C _ m.toMonoidalCategory := by
    first
    | exact @CartesianMonoidalCategory.toBraidedCategory C _ m
    | exact @CartesianMonoidalCategory.braidedCategory C _ m
    | exact?
  exact ⟨m, ⟨@CartesianMonoidalCategory.toSymmetricCategory C _ m b⟩⟩
