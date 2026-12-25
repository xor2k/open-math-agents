import OMAStatements.S_mo_374886
import Mathlib

namespace OMA.P_mo_374886

open OMA.S_mo_374886

end OMA.P_mo_374886

open OMA.P_mo_374886 OMA.S_mo_374886 in
theorem OMA.solution : type_of% @OMA.S_mo_374886.main := by
  intro w r d u g p q b
  have h1 : tbFront w (r + 1) = tbFront w r - 1 := by unfold tbFront; ring
  have h2 : rotFront (d + 2) u = rotFront d u + 1 := by unfold rotFront; omega
  have h3 : rotFront d (u + 2) = rotFront d u - 1 := by unfold rotFront; omega
  refine ⟨⟨h1, h2, h3⟩, ⟨by rw [h1, h2]; omega, by rw [h1, h3]; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hok
    unfold BennequinOK at hok ⊢
    rw [h1, h2, h3]
    constructor <;> (cases abs_cases (rotFront d u) <;> cases abs_cases (rotFront d u + 1) <;>
      cases abs_cases (rotFront d u - 1) <;> omega)
  · intro hok; unfold BennequinOK at hok; linarith [abs_nonneg (rotFront d u)]
  · unfold tbFront rotFront; norm_num
  · unfold tbFront rotFront; norm_num
  · unfold tbFront rotFront; norm_num
  · ring
  · exact ⟨by ring, fun hb => by subst hb; ring⟩
