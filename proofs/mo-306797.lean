import OMAStatements.S_mo_306797

open OMA.S_mo_306797
open CongruenceSubgroup UpperHalfPlane

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306797.main) := by
  intro h
  apply h 1 0 (by decide)
  refine ⟨1, fun n => if n = 0 then 1 else 0, ?_, ?_, ?_⟩
  · intro he
    have hz := congrArg (fun f : ModularForm (Gamma1 1) 0 => f (⟨Complex.I, by simp⟩ : ℍ)) he
    change (1 : ℂ) = 0 at hz
    exact one_ne_zero hz
  · intro n
    rw [ModularForm.qExpansion_one]
    by_cases hn : n = 0 <;> simp [PowerSeries.coeff_one, hn]
  · refine ⟨1, ?_⟩
    intro p hp _
    have hp0 : p ≠ 0 := by omega
    simp [hp0]
