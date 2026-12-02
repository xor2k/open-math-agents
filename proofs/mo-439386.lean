import OMAStatements.S_mo_439386
import Mathlib

open Finset OMA.S_mo_439386

theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hx hx1 g hg
  have hc : g * x = x * g := by
    have := Subgroup.mem_centralizer_iff.1 hg x rfl
    exact this.symm
  have hmem : x ∈ conjSub g H := ⟨x, hx, by simp [MulAut.conj_apply, hc]⟩
  have hEq : conjSub g H = H := by
    rcases hTI g with h | h
    · exfalso; apply hx1
      have : x ∈ H ⊓ conjSub g H := ⟨hx, hmem⟩
      rw [h] at this; exact this
    · exact h
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [← hEq]; exact ⟨h, hh, by simp [MulAut.conj_apply]⟩
  · intro hh
    rw [← hEq] at hh
    obtain ⟨k, hk, hk2⟩ := hh
    simp [MulAut.conj_apply] at hk2
    rw [← hk2]; exact hk

