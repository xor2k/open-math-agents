import OMAStatements.S_mo_465848

open OMA.S_mo_465848

-- Sam Hopkins observed on MathOverflow that the negative last letter cancels the appended one.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_465848.main) := by
  intro h
  let i : Fin (2 - 1) := 0
  let exponentSum : Braid 2 →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by
      intro r hr
      rcases hr with ⟨j, k, hjk, _⟩ | ⟨j, k, hjk, _⟩
      · have hk := k.isLt
        omega
      · have hk := k.isLt
        omega)
  have hgen : exponentSum (gen 2 i) = Multiplicative.ofAdd (1 : ℤ) :=
    PresentedGroup.toGroup.of _
  have hinv : (gen 2 i)⁻¹ ≠ 1 := by
    intro heq
    have himage := congrArg exponentSum heq
    rw [map_inv, map_one, hgen] at himage
    exact (by decide : (Multiplicative.ofAdd (1 : ℤ))⁻¹ ≠ 1) himage
  have hminimal : Minimal (n := 2) [(i, false)] := by
    intro v hv
    cases v with
    | nil => exact (hinv (by simpa [value] using hv.symm)).elim
    | cons a v => simp
  have hext := h 2 (by decide) [] i false hminimal
  have hlength := hext [] (by simp [value])
  exact (by decide : ¬ 2 ≤ 0) hlength
