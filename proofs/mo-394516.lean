import OMAStatements.S_mo_394516

namespace OMA.S_mo_394516_Helper

open OMA.S_mo_394516

private def basisMat {R : Type} [CommRing R] (a b : Fin 4) : Mat4 R :=
  fun i j => if i = a ∧ j = 0 then 1 else if i = b ∧ j = 1 then 1 else 0

end OMA.S_mo_394516_Helper

open OMA.S_mo_394516 in
theorem OMA.solution : type_of% @OMA.S_mo_394516.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R _ A U ⟨hdiag, hlow⟩ i₁ i₂
    have h00 := hdiag 0
    have h11 := hdiag 1
    have h10 := hlow 1 0 (by decide)
    have h20 := hlow 2 0 (by decide)
    have h30 := hlow 3 0 (by decide)
    have h21 := hlow 2 1 (by decide)
    have h31 := hlow 3 1 (by decide)
    simp only [flagMinor2, minor2, matMul, h00, h11, h10, h20, h30, h21, h31]
    ring
  · intro R _ A t i₁ i₂
    simp [flagMinor2, minor2, matMul, diagMat]
    ring
  · intro R _ A B i₁ i₂
    simp only [flagMinor2, minor2, matMul]
    ring
  · intro R _ A
    simp only [flagMinor2, minor2]
    ring
  · intro R _ c01 c02 c03 c12 c13 c23 h
    have h01 := h (OMA.S_mo_394516_Helper.basisMat 0 1)
    have h02 := h (OMA.S_mo_394516_Helper.basisMat 0 2)
    have h03 := h (OMA.S_mo_394516_Helper.basisMat 0 3)
    have h12 := h (OMA.S_mo_394516_Helper.basisMat 1 2)
    have h13 := h (OMA.S_mo_394516_Helper.basisMat 1 3)
    have h23 := h (OMA.S_mo_394516_Helper.basisMat 2 3)
    simp [flagMinor2, minor2, OMA.S_mo_394516_Helper.basisMat] at h01 h02 h03 h12 h13 h23
    exact ⟨h01, h02, h03, h12, h13, h23⟩
