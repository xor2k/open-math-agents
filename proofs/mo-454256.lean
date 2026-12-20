import OMAStatements.S_mo_454256
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_454256

theorem ss_eq (l : List Bool) :
    signedSum l = (l.map (fun b => if b then (1:Int) else -1)).sum := by
  induction l with
  | nil => rfl
  | cons b bs ih => simp [signedSum, ih]

theorem ends_zero (w : List Piece) : signedSum (ends w) = 0 := by
  induction w with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | circle => simpa [ends] using ih
    | interval b => cases b <;> simp [ends, signedSum, ih]

theorem ss_append (a b : List Bool) : signedSum (a ++ b) = signedSum a + signedSum b := by
  simp [ss_eq]

theorem ss_le (q : List Bool) : signedSum q ≤ q.length := by
  induction q with
  | nil => simp [signedSum]
  | cons b bs ih => cases b <;> simp [signedSum] <;> omega

theorem ss_rep (k : Nat) : signedSum ((List.replicate k true).map Bool.not) = -k := by
  induction k with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, signedSum] at ih ⊢; omega

theorem bound (k : Nat) (q : List Bool)
    (h : OrientedBordism (List.replicate k true) q) : k ≤ q.length := by
  obtain ⟨w, hw⟩ := h
  have h1 : signedSum ((List.replicate k true).map Bool.not ++ q) = signedSum (ends w) := by
    rw [ss_eq, ss_eq, (hw.map _).sum_eq]
  rw [ss_append, ss_rep, ends_zero] at h1
  have := ss_le q
  omega

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_454256.main := by
  intro k
  refine ⟨?_, fun q h => OMA_Helpers.bound k q h, ?_⟩
  · intro i j h
    exact Fin.ext (Prod.mk.inj h).1
  · intro hk q h ⟨f, hf⟩
    have hl := OMA_Helpers.bound k q h
    have := hf ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    simp [Fin.ext_iff] at this
