import OMAStatements.S_mo_423555
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_423555.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g df dg z hf _ hfz hgz
    refine ⟨by field_simp [hfz, hgz], fun n ↦ ⟨hf.pow n, ?_⟩⟩
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hfz]
  · intro a ha T
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + w) 1 T := (hasDerivAt_id T).const_add 1
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 + w) ^ a - 1) ((a : ℂ) * (1 + T) ^ (a - 1)) T := by
      simpa using (h1.pow a).sub_const 1
    have hid : (1 + T) * ((a : ℂ) * (1 + T) ^ (a - 1)) = (a : ℂ) * (((1 + T) ^ a - 1) + 1) := by
      cases a with
      | zero => omega
      | succ m => simp only [Nat.add_sub_cancel, pow_succ']; ring
    refine ⟨hpow, hid, fun ζ _ ↦ ?_⟩
    have h1z : 1 + (ζ - 1) = ζ := by ring
    rw [h1z]
    cases a with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel, pow_succ']; ring
  · intro R _ f g
    constructor
    · rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    · simp
