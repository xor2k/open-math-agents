import OMAStatements.S_mo_106922
import Mathlib

open OMA.S_mo_106922 in
theorem OMA.solution : type_of% @OMA.S_mo_106922.main := by
  refine ⟨fun _ => 1, contDiff_const, ?_, ?_⟩
  · intro U _ a b s _ _ _ x _
    simp only [OMA.S_mo_106922.connection]
    ring
  · intro p ⟨U, _, hp, s, _, hs, hpar⟩
    have h := hpar (fun _ => 1) contDiffOn_const p hp
    simp [OMA.S_mo_106922.connection] at h
    exact hs p hp h
