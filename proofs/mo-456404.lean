import OMAStatements.S_mo_456404
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_456404.main := by
  intro k x y
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]
    ring
  · simp only [OMA.S_mo_456404.reflect, neg_neg, Prod.mk.eta]
  · simp [OMA.S_mo_456404.pairing]
  · simp [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]
  · simp [OMA.S_mo_456404.pairing, OMA.S_mo_456404.reflect]
