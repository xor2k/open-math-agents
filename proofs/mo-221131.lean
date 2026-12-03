import OMAStatements.S_mo_221131
import Mathlib

open OMA.S_mo_221131

theorem OMA.solution : type_of% @OMA.S_mo_221131.main := by
  intro S _ v w x y _ hxy
  constructor
  · intro h z hz
    simp at h hz ⊢
    exact ⟨le_trans h.1 hz.1, le_trans hz.2 h.2⟩
  · intro h
    have hx_mem : x ∈ Set.Icc x y := by simp [hxy]
    have hy_mem : y ∈ Set.Icc x y := by simp [hxy]
    have hx : x ∈ Set.Icc v w := h hx_mem
    have hy : y ∈ Set.Icc v w := h hy_mem
    simp at hx hy ⊢
    exact ⟨hx.1, hy.2⟩
