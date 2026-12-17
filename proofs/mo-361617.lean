import OMAStatements.S_mo_361617
import Mathlib

namespace OMA.S_mo_361617_Proof

open OMA.S_mo_361617

lemma inert_aux {F : Type} [Field F] (d : Nat) (α : Nat → F) (T : F) :
    prodFin d (fun i => 1 - (α i) ^ 2 * T ^ 2) =
      prodFin d (fun i => 1 - α i * T) * prodFin d (fun i => 1 - α i * ((-1 : F) * T)) := by
  induction d with
  | zero => simp [prodFin]
  | succ n ih =>
    simp only [prodFin]
    rw [ih]; ring

lemma ram_aux {F : Type} [Field F] (d : Nat) (α : Nat → F) (T : F) :
    prodFin d (fun i => 1 - α i * ((0 : F) * T)) = 1 := by
  induction d with
  | zero => simp [prodFin]
  | succ n ih =>
    simp only [prodFin] at *
    rw [ih]; ring

end OMA.S_mo_361617_Proof

open OMA.S_mo_361617 in
theorem OMA.solution : type_of% @OMA.S_mo_361617.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro F _ st d α T
    cases st with
    | split => simp [baseChangeEulerInv, twistedEulerInv, twistChar]
    | inert =>
      simp only [baseChangeEulerInv, twistedEulerInv, twistChar, eulerInv]
      exact OMA.S_mo_361617_Proof.inert_aux d α T
    | ramified =>
      simp only [baseChangeEulerInv, twistedEulerInv, twistChar, eulerInv]
      rw [OMA.S_mo_361617_Proof.ram_aux, mul_one]
  · intro F _ st d k α hk
    cases st with
    | split => simp [baseChangeTrace, twistChar]; ring
    | inert =>
      simp only [baseChangeTrace, twistChar]
      rcases Nat.even_or_odd k with h | h
      · rw [if_pos (Nat.even_iff.mp h), h.neg_one_pow]; ring
      · rw [if_neg (by rw [Nat.odd_iff] at h; omega), h.neg_one_pow]; ring
    | ramified =>
      simp only [baseChangeTrace, twistChar]
      rw [zero_pow (by omega)]; ring
  · intro F _ ΛM ΛMdual ΛMK ΛMKdual ΛMχ ΛMχdual εM εMK s h1 h2 h3 h4 h5
    rw [h1, h2, h3]
    constructor
    · intro h
      rw [h]; field_simp
    · intro h
      rw [div_mul_eq_mul_div, eq_div_iff h4]
      apply mul_left_cancel₀ h5
      linear_combination h
  · intro F _ εM εMdual εMK εMKdual s h1 h2
    rw [div_mul_div_comm, h2, h1]
    simp
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 0,
      fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro s; simp
    · intro s; simp
    · intro s; simp
    · intro s; simp
    · intro c; exact ⟨0, by simp⟩
