import OMAStatements.S_mo_124897
import Mathlib

open Polynomial OMA.S_mo_124897

private noncomputable abbrev polyDeriv : Derivation ℂ ℂ[X] ℂ[X] := Polynomial.derivative'

private lemma mem_filt_iff_iterate (i : ℕ) (p : ℂ[X]) :
    p ∈ filt polyDeriv i ↔ Polynomial.derivative^[i + 1] p = 0 := by
  change ((Polynomial.derivative : Module.End ℂ ℂ[X]) ^ (i + 1)) p = 0 ↔ _
  rw [Module.End.pow_apply]

private lemma mem_filt_iff_natDegree (i : ℕ) (p : ℂ[X]) :
    p ∈ filt polyDeriv i ↔ p.natDegree ≤ i := by
  rw [mem_filt_iff_iterate]
  refine ⟨?_, fun h => iterate_derivative_eq_zero (Nat.lt_succ_of_le h)⟩
  intro h
  by_contra! hdegree
  have hle : i + 1 ≤ p.natDegree := hdegree
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hdegree
  have hcoeff := congrArg (fun q : ℂ[X] => q.coeff (p.natDegree - (i + 1))) h
  rw [coeff_iterate_derivative, Nat.sub_add_cancel hle, coeff_natDegree, coeff_zero,
    nsmul_eq_mul] at hcoeff
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hle).ne')
    (leadingCoeff_ne_zero.mpr hp)) hcoeff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := by
  intro h
  have hnil : IsLocallyNilpotentDer polyDeriv := fun p =>
    ⟨p.natDegree + 1, iterate_derivative_eq_zero (Nat.lt_succ_self _)⟩
  -- Keep the even homogeneous pieces in the associated graded algebra.
  let S (i : ℕ) : Submodule ℂ ℂ[X] := filt polyDeriv (i / 2 * 2)
  have memS (i : ℕ) (p : ℂ[X]) : p ∈ S i ↔ p.natDegree ≤ i / 2 * 2 :=
    mem_filt_iff_natDegree _ _
  have hS : IsGradedSubalgebra polyDeriv S := by
    refine ⟨fun i => ⟨?_, ?_⟩, (memS 0 1).2 (by simp), ?_⟩
    · cases i with
      | zero => exact bot_le
      | succ i =>
        intro p hp
        have hdegree := (mem_filt_iff_natDegree i p).1 hp
        exact (memS _ _).2 (by omega)
    · intro p hp
      have hdegree := (memS i p).1 hp
      exact (mem_filt_iff_natDegree _ _).2 (by omega)
    · intro i j p q hp hq
      have hp' := (memS i p).1 hp
      have hq' := (memS j q).1 hq
      have hmul := natDegree_mul_le (p := p) (q := q)
      exact (memS _ _).2 (by omega)
  obtain ⟨B, hstable, hgr⟩ := h ℂ[X] polyDeriv hnil S hS
  have hx : (X : ℂ[X]) ^ 2 ∈ S 2 := (memS 2 _).2 (by simp)
  rw [← hgr 2, grOf] at hx
  obtain ⟨b, ⟨hbB, hb₂⟩, c, hc, hbc⟩ := Submodule.mem_sup.mp hx
  have hDb : polyDeriv b ∈ filt polyDeriv 1 := by
    have hzero := (mem_filt_iff_iterate 2 b).1 hb₂
    rw [Function.iterate_succ_apply] at hzero
    exact (mem_filt_iff_iterate 1 _).2 hzero
  have hDbS : polyDeriv b ∈ S 1 := by
    rw [← hgr 1, grOf]
    exact Submodule.mem_sup_left ⟨hstable b hbB, hDb⟩
  have hb₁ : b ∈ filt polyDeriv 1 := by
    change polyDeriv b ∈ filt polyDeriv 0 at hDbS
    rw [mem_filt_iff_iterate, Function.iterate_succ_apply]
    exact (mem_filt_iff_iterate 0 _).1 hDbS
  have hx₁ := (filt polyDeriv 1).add_mem hb₁ hc
  rw [hbc] at hx₁
  simpa using (mem_filt_iff_natDegree 1 _).1 hx₁
