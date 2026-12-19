import OMAStatements.S_mo_455962
import Mathlib

open OMA.S_mo_455962 in
theorem OMA.solution : type_of% @OMA.S_mo_455962.main := by
  intro K V _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X
    simp only [isotropicLift, pairing, symbol, LinearMap.comp_apply, LinearMap.snd_apply,
      LinearMap.zero_apply, sub_zero, zero_sub]
    constructor
    · intro h x y
      have := h x y
      linear_combination this
    · intro h x y
      rw [h x y]; ring
  · intro B hB
    refine ⟨LinearMap.inr K V (Module.Dual K V) ∘ₗ B, ?_, ?_⟩
    · intro x y
      simp [pairing, hB x y]
    · ext x y
      simp [symbol]
  · intro X Y
    constructor
    · intro h
      refine ⟨LinearMap.fst K V (Module.Dual K V) ∘ₗ (X - Y), fun x => ?_⟩
      have h2 : (X x).2 = (Y x).2 := by
        have := congrArg (fun f => f x) h
        simpa [symbol] using this
      ext
      · simp
      · simp [h2]
    · rintro ⟨A, hA⟩
      ext x y
      simp [symbol, hA x]
  · intro X Y a
    ext x y
    simp [symbol]
  · intro T e hT he X Y hXY x y
    have := hT (X x) (y, 0)
    rw [he y] at this
    simp only [symbol, LinearMap.comp_apply, LinearMap.snd_apply, hXY]
    simpa [pairing] using this
