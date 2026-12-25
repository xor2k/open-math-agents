import OMAStatements.S_mo_323600
import Mathlib

namespace OMA.P_mo_323600

open OMA.S_mo_323600

end OMA.P_mo_323600

open OMA.P_mo_323600 OMA.S_mo_323600 in
theorem OMA.solution : type_of% @OMA.S_mo_323600.main := by
  intro M N k ℓ n
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨by ring, by omega⟩,
    ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩⟩
  · unfold chi4 connSum4; push_cast; ring
  · unfold sig4 connSum4; push_cast; ring
  · unfold chi4 sig4; ring
  · unfold passesNoether chi4 sig4 connSum4; push_cast; omega
  · unfold chi4 CP2; norm_num
  · unfold sig4 CP2; norm_num
  · unfold passesNoether chi4 sig4 CP2; norm_num
  · unfold chi4 CP2bar; norm_num
  · unfold sig4 CP2bar; norm_num
  · unfold passesNoether chi4 sig4 CP2bar; norm_num
  · unfold chi4 connSum4 CP2; norm_num
  · unfold sig4 connSum4 CP2; norm_num
  · unfold passesNoether chi4 sig4 connSum4 CP2; norm_num
  · unfold chi4 connSum4 CP2 CP2bar; norm_num
  · unfold sig4 connSum4 CP2 CP2bar; norm_num
  · unfold passesNoether chi4 sig4 connSum4 CP2 CP2bar; norm_num
  · simp only [passesNoether, chi4, sig4, blowupSum, Nat.cast_zero, mul_zero, sub_zero]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨(m - 1).toNat, by omega⟩
    · rintro ⟨m, rfl⟩
      exact ⟨(m : ℤ) + 1, by push_cast; ring⟩
