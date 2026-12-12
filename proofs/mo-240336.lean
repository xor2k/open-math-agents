import OMAStatements.S_mo_240336
import Mathlib

namespace PGLObstruction
open Matrix
abbrev G := Matrix.GeneralLinearGroup (Fin 2) ℂ

private lemma rigid (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : X.det = 1) (ht : (X^2).trace = X.trace) (hp : X^5 = 1) : X = 1 := by
  have ht' : (X.trace + 1) * (X.trace - 2) = 0 := by
    simp only [trace_fin_two, det_fin_two, sq, Matrix.mul_apply, Fin.sum_univ_two] at hd ht ⊢
    linear_combination ht + 2 * hd
  have ch : X^2 = X.trace • X - 1 := by
    rw [← one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ), ← hd]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring
  rcases mul_eq_zero.mp ht' with h | h
  · rw [show X.trace = -1 by linear_combination h, neg_one_smul] at ch
    have h3 : X^3 = 1 := by
      rw [pow_succ, ch, sub_mul, neg_mul, ← sq, ch]
      noncomm_ring
    rw [show 5 = 3 + 2 by rfl, pow_add, h3, one_mul] at hp
    simpa [pow_succ X 2, hp] using h3
  · rw [sub_eq_zero.mp h, two_smul ℂ X] at ch
    have h5 : X^5 = 5 • X - 4 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [pow_succ, pow_succ, pow_succ, ch]
      simp only [sub_mul, add_mul, one_mul, ← sq, ch]
      noncomm_ring
    rw [hp] at h5
    ext i j
    have he := congrFun (congrFun h5 i) j
    simp only [Matrix.sub_apply, Matrix.smul_apply] at he
    simp only [nsmul_eq_mul, Nat.cast_ofNat] at he
    linear_combination -he / 5

private lemma obstruction (A B : G)
    (hc : MulAut.conj B A = A^2) (hf : A^5 ∈ Subgroup.center G) : A = 1 := by
  have hp : A^5 = 1 := by
    have e : MulAut.conj B (A^5) = A^5 := by
      rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp hf B, mul_inv_cancel_right]
    rw [map_pow, hc, ← pow_mul, Nat.mul_comm, pow_mul, sq] at e
    exact mul_left_cancel (e.trans (mul_one _).symm)
  have hd : A.val.det = 1 := by
    have e := congrArg GeneralLinearGroup.det hc
    rw [MulAut.conj_apply, map_mul, map_mul, map_inv, map_pow,
      mul_comm (GeneralLinearGroup.det B), mul_inv_cancel_right, sq] at e
    have d : GeneralLinearGroup.det A = 1 := mul_left_cancel (e.symm.trans (mul_one _).symm)
    exact congrArg Units.val d
  have ht : (A.val^2).trace = A.val.trace := by
    change ((A^2 : G).val).trace = _
    rw [← hc, MulAut.conj_apply, Units.val_mul, Units.val_mul, trace_mul_comm,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  exact Units.ext (rigid A.val hd ht (congrArg Units.val hp))

private lemma quotient_obstruction (a b : G ⧸ Subgroup.center G)
    (hc : b * a * b⁻¹ = a^2) (hf : a^5 = 1) : a = 1 := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  obtain ⟨A, ha⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) a
  obtain ⟨B, hb⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) b
  change q A = a at ha
  change q B = b at hb
  let z := (A^2)⁻¹ * MulAut.conj B A
  have hz : q z = 1 := by
    simp only [z, MulAut.conj_apply, map_mul, map_inv, map_pow, ha, hb, hc, inv_mul_cancel]
  have cz := Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff z).mp hz)
  have he : MulAut.conj B (A * z) = (A * z)^2 := by
    have e : MulAut.conj B A = A^2 * z := (mul_inv_cancel_left _ _).symm
    rw [map_mul, e, show MulAut.conj B z = z by
      rw [MulAut.conj_apply, cz B, mul_inv_cancel_right]]
    have comm : Commute A z := cz A
    rw [comm.mul_pow, sq z, mul_assoc (A^2) z z]
  have hq : q (A * z) = a := by rw [map_mul, hz, mul_one, ha]
  have hm : (A * z)^5 ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q ((A * z)^5) = 1
    rw [map_pow, hq, hf]
  rw [← hq, obstruction _ _ he hm, map_one]

open Equiv in
private def a : Perm (Fin 5) := swap 0 1 * swap 1 2 * swap 2 3 * swap 3 4
open Equiv in
private def b : Perm (Fin 5) := swap 1 2 * swap 2 4 * swap 4 3

end PGLObstruction

open PGLObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240336.main) := by
  rintro ⟨φ, hinj⟩
  have hc : b * a * b⁻¹ = a^2 := by decide
  have hf : a^5 = 1 := by decide
  have hn : a ≠ 1 := by decide
  apply hn
  apply hinj
  rw [map_one]
  apply quotient_obstruction (φ a) (φ b)
  · rw [← map_inv, ← map_mul, ← map_mul, hc, map_pow]
  · rw [← map_pow, hf, map_one]
