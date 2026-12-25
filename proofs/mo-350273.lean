import OMAStatements.S_mo_350273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350273.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro B _ φ p
    refine ⟨map_one φ, fun a b ha hb ↦ ⟨?_, ?_, ?_⟩, fun j k b c hb hc ↦ ?_⟩
    · rw [map_add, ha, hb]
    · rw [map_neg, ha]
    · rw [map_mul, ha, hb]
    · rw [map_mul, hb, hc, pow_add]; ring
  · intro ι _ d hsum hnn x
    have hle := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun i _ ↦ hnn i)
    exact (hle.mp hsum) x (Finset.mem_univ x)
  · intro K A _ _ _ _ f hf
    exact Module.Finite.not_linearIndependent_of_infinite f hf
