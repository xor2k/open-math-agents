import OMAStatements.S_mo_456216
import Mathlib

open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_456216.main := by
  intro X _ f g h
  unfold OMA.S_mo_456216.iterateDist
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp
  · simp only [edist_comm (f^[_] _)]
  · refine iSup_le fun x => iSup_le fun n => ?_
    calc edist (f^[n] x) (h^[n] x) ≤ edist (f^[n] x) (g^[n] x) + edist (g^[n] x) (h^[n] x) :=
          edist_triangle _ _ _
      _ ≤ _ := add_le_add
          (le_iSup_of_le x (le_iSup (fun n => edist (f^[n] x) (g^[n] x)) n))
          (le_iSup_of_le x (le_iSup (fun n => edist (g^[n] x) (h^[n] x)) n))
  · constructor
    · intro h0
      funext x
      have h1 : edist (f^[1] x) (g^[1] x) ≤ 0 :=
        h0 ▸ le_iSup_of_le x (le_iSup (fun n => edist (f^[n] x) (g^[n] x)) 1)
      simpa using h1
    · rintro rfl; simp
