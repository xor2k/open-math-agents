import OMAStatements.S_mo_219557

open Matrix OMA.S_mo_219557
open scoped ComplexOrder

private noncomputable def secondMoment {n : ℕ} (A : Square n) : ℝ :=
  (trace (Aᴴ * A)).re

private theorem trace_re_nonneg {n : ℕ} {A : Square n} (hA : A.PosSemidef) :
    0 ≤ (trace A).re :=
  (Complex.nonneg_iff.mp hA.trace_nonneg).1

private theorem secondMoment_nonneg {n : ℕ} (A : Square n) : 0 ≤ secondMoment A :=
  trace_re_nonneg (posSemidef_conjTranspose_mul_self A)

private theorem eq_zero_of_secondMoment_eq_zero {n : ℕ} {A : Square n}
    (h : secondMoment A = 0) : A = 0 := by
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  have him := (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).2
  exact Complex.ext h him.symm

private theorem secondMoment_contract {n : ℕ} (T : Square n →ₗ[ℂ] Square n)
    (hT : IsTraceSchwarz T) (A : Square n) : secondMoment (T A) ≤ secondMoment A := by
  have h := trace_re_nonneg (hT.2.2 A)
  rw [trace_sub, hT.1, Complex.sub_re] at h
  exact sub_nonneg.mp h

/-- The fourth-moment loss bounds the squared Hilbert–Schmidt norm of the Schwarz gap. -/
private theorem fourthMoment_gap {n : ℕ} (T : Square n →ₗ[ℂ] Square n)
    (hT : IsTraceSchwarz T) (A : Square n) :
    fourthMoment (T A) + secondMoment (T (Aᴴ * A) - (T A)ᴴ * T A) ≤ fourthMoment A := by
  let B := (T A)ᴴ * T A
  let D := T (Aᴴ * A) - B
  have hD : D.PosSemidef := hT.2.2 A
  have hP := isHermitian_conjTranspose_mul_self A
  have hTP : (T (Aᴴ * A))ᴴ = T (Aᴴ * A) := by
    rw [← hT.2.1, hP.eq]
  have hsum : B + D = T (Aᴴ * A) := by
    rw [add_comm]
    exact sub_add_cancel _ _
  have hBD : 0 ≤ (trace (B * D)).re := by
    dsimp [B]
    rw [← trace_mul_cycle (T A) D (T A)ᴴ]
    exact trace_re_nonneg (hD.mul_mul_conjTranspose_same (T A))
  calc
    fourthMoment (T A) + secondMoment (T (Aᴴ * A) - (T A)ᴴ * T A)
      = (trace (B * B)).re + (trace (D * D)).re := by
        change (trace (B * B)).re + (trace (Dᴴ * D)).re = _
        rw [hD.isHermitian.eq]
    _ ≤ (trace ((B + D) * (B + D))).re := by
      simp only [add_mul, mul_add, trace_add, Complex.add_re, trace_mul_comm D B]
      linarith only [hBD]
    _ = secondMoment (T (Aᴴ * A)) := by rw [hsum, secondMoment, hTP]
    _ ≤ fourthMoment A := by
      simpa only [secondMoment, fourthMoment, hP.eq] using secondMoment_contract T hT (Aᴴ * A)

private theorem fourthMoment_contract {n : ℕ} (T : Square n →ₗ[ℂ] Square n)
    (hT : IsTraceSchwarz T) (A : Square n) : fourthMoment (T A) ≤ fourthMoment A :=
  (le_add_of_nonneg_right (secondMoment_nonneg _)).trans (fourthMoment_gap T hT A)

private theorem secondMoment_sub {n : ℕ} (A B : Square n) :
    secondMoment (A - B) = secondMoment A + secondMoment B - 2 * (trace (Aᴴ * B)).re := by
  have hSwap : (trace (Bᴴ * A)).re = (trace (Aᴴ * B)).re := by
    calc
      _ = (trace ((Aᴴ * B)ᴴ)).re := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
      _ = _ := by rw [trace_conjTranspose]; rfl
  simp only [secondMoment, conjTranspose_sub, sub_mul, mul_sub, trace_sub, Complex.sub_re, hSwap]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_219557.main := by
  intro n T S hT hS hAdj A
  constructor
  · intro hEq
    let D := T (Aᴴ * A) - (T A)ᴴ * T A
    have hgap : fourthMoment (T A) + secondMoment D ≤ fourthMoment A := fourthMoment_gap T hT A
    have hzero : secondMoment D = 0 := by
      rw [hEq] at hgap
      exact le_antisymm (by linarith only [hgap]) (secondMoment_nonneg D)
    have hgram : T (Aᴴ * A) = (T A)ᴴ * T A :=
      sub_eq_zero.mp (eq_zero_of_secondMoment_eq_zero hzero)
    have hsecond : secondMoment (T A) = secondMoment A := by
      unfold secondMoment
      rw [← hgram, hT.1]
    have hcross : (trace (Aᴴ * S (T A))).re = secondMoment A := by
      rw [← hAdj A (T A)]
      exact hsecond
    have hbound : secondMoment (S (T A)) ≤ secondMoment A :=
      (secondMoment_contract S hS (T A)).trans hsecond.le
    have hdist : secondMoment (A - S (T A)) = 0 := by
      apply le_antisymm _ (secondMoment_nonneg _)
      rw [secondMoment_sub, hcross]
      linarith only [hbound]
    exact (sub_eq_zero.mp (eq_zero_of_secondMoment_eq_zero hdist)).symm
  · -- At a fixed point of the composition, both contractions are equalities
    -- (Jenčová, MathOverflow 219557).
    intro hfixed
    apply le_antisymm (fourthMoment_contract T hT A)
    simpa only [hfixed] using fourthMoment_contract S hS (T A)
