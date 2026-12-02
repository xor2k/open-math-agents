import OMAStatements.S_mo_478996

namespace OMA.P_mo_478996

open OMA.S_mo_478996

/-- The computational basis words `0000` and `1111`. -/
private def weakCode : Code where
  entry i a := if a = (if i = 0 then 0 else 15) then 1 else 0
  squaredNorm := 1

/-- The sums of the complementary pairs `0000, 1111` and `0011, 1100`. -/
private def strongCode : Code where
  entry i a :=
    if (if i = 0 then a = 0 ∨ a = 15 else a = 3 ∨ a = 12) then 1 else 0
  squaredNorm := 2

private theorem weakDistance : HasDistance weakCode 1 := by
  refine ⟨?_, 0, 1, ?_⟩
  · decide +kernel
  · decide +kernel

private theorem strongDistance : HasDistance strongCode 2 := by
  refine ⟨?_, 0, 5, ?_⟩
  · decide +kernel
  · decide +kernel

end OMA.P_mo_478996

open OMA.P_mo_478996

theorem OMA.solution : type_of% @OMA.S_mo_478996.main := by
  refine ⟨weakCode, strongCode, ?_, ?_, weakDistance, strongDistance, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
