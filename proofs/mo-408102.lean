import OMAStatements.S_mo_408102
import Mathlib.Tactic.Ring

open OMA.S_mo_408102

theorem OMA.solution : type_of% @OMA.S_mo_408102.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro r C
    simp only [pair, hyperplane, nefBoundary, secantRay, blowupRay,
      one_mul, mul_one, zero_mul, mul_zero, add_zero, neg_mul, mul_neg]
    constructor
    · rintro ⟨hd, hm⟩
      rw [mul_comm r C.d] at hm
      refine ⟨C.d, C.d * r - C.m, hd, ?_, rfl, ?_⟩ <;> omega
    · rintro ⟨p, q, hp, hq, hd, hm⟩
      rw [hd, hm, mul_comm r p]
      constructor <;> omega
  · intro n c hc
    simp only [pair, antiCan, blowupRay]
    omega
  · intro n c r
    simp only [pair, antiCan, secantRay, mul_one, neg_mul]
    omega
  · intro n c r h
    simp only [pair, antiCan, secantRay, mul_one, neg_mul]
    omega
  · intro r
    simp only [tripleInt, nefBoundary]
    ring
  · intro r D
    simp only [tripleInt, nefBoundary, planeTransform]
    ring
  · intro r
    simp only [tripleInt, planeTransform, hyperplane]
    ring
  · refine ⟨?_, ?_, ?_⟩
    · simp only [pair, antiCan, secantRay]
      omega
    · simp only [tripleInt, nefBoundary]
      ring
    · intro D
      simp only [tripleInt, nefBoundary]
      ring
  · rintro r (rfl | rfl)
    · simp only [pair, antiCan, secantRay, tripleInt, nefBoundary, planeTransform, hyperplane]
      decide
    · simp only [pair, antiCan, secantRay, tripleInt, nefBoundary, planeTransform, hyperplane]
      decide
  · intro r hr
    simp only [pair, antiCan, secantRay]
    omega
