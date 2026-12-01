import OMAStatements.S_mo_342569
import Mathlib

namespace OMA.S_mo_342569.Aux

open OMA.S_mo_342569
open scoped Matrix

lemma mulVec_nonneg' {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} (hM : Nonnegative M)
    {v : Fin n → ℝ} (hv : 0 ≤ v) : 0 ≤ M *ᵥ v := by
  intro i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hv j)

lemma single_nonneg {m : ℕ} (j : Fin m) : (0 : Fin m → ℝ) ≤ Pi.single j 1 := by
  intro i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

lemma nonneg_of_mulVec_single {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (h : ∀ j, (0 : Fin m → ℝ) ≤ M *ᵥ Pi.single j 1) : Nonnegative M := by
  intro i j
  have := h j i
  simpa [Matrix.mulVec_single_one] using this

lemma compares_of_nonneg {m b : ℕ} (A W B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin b) ℝ) (hWA : W * A = 1)
    (h1 : Nonnegative W) (h2 : Nonnegative (W * B)) (h3 : Nonnegative (W * C)) :
    StepCompares A B C := by
  intro p p' q q' g g' hp hg hres
  have hd : 0 ≤ A *ᵥ (q' - q) - B *ᵥ (p' - p) - C *ᵥ (g' - g) := by
    have : 0 ≤ stepResidual A B C p' q' g' - stepResidual A B C p q g := sub_nonneg.mpr hres
    convert this using 1
    simp only [stepResidual, Matrix.mulVec_sub]
    abel
  have key : q' - q = W *ᵥ (A *ᵥ (q' - q) - B *ᵥ (p' - p) - C *ᵥ (g' - g)) +
      (W * B) *ᵥ (p' - p) + (W * C) *ᵥ (g' - g) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hWA, Matrix.one_mulVec]
    abel
  have : 0 ≤ q' - q := by
    rw [key]
    have a1 := mulVec_nonneg' h1 hd
    have a2 := mulVec_nonneg' h2 (sub_nonneg.mpr hp)
    have a3 := mulVec_nonneg' h3 (sub_nonneg.mpr hg)
    exact add_nonneg (add_nonneg a1 a2) a3
  exact sub_nonneg.mp this

end OMA.S_mo_342569.Aux

open scoped Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_342569.main := by
  open OMA.S_mo_342569 OMA.S_mo_342569.Aux in
  refine ⟨?_, ?_, ?_⟩
  · intro m b A W B C hWA hAW
    constructor
    · intro hS
      refine ⟨?_, ?_, ?_⟩
      · refine nonneg_of_mulVec_single _ fun j => ?_
        have hy := single_nonneg (m := m) j
        generalize (Pi.single j 1 : Fin m → ℝ) = y at hy
        refine hS 0 0 0 (W *ᵥ y) 0 0 le_rfl le_rfl ?_
        simp only [stepResidual, Matrix.mulVec_zero, Matrix.mulVec_mulVec, hAW, Matrix.one_mulVec,
          sub_zero]
        exact hy
      · refine nonneg_of_mulVec_single _ fun j => ?_
        have hy := single_nonneg (m := m) j
        generalize (Pi.single j 1 : Fin m → ℝ) = y at hy
        refine hS 0 y 0 ((W * B) *ᵥ y) 0 0 hy le_rfl ?_
        have e : A *ᵥ ((W * B) *ᵥ y) = B *ᵥ y := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAW, Matrix.one_mul]
        simp only [stepResidual, Matrix.mulVec_zero, e, sub_self, sub_zero]
        exact le_rfl
      · refine nonneg_of_mulVec_single _ fun j => ?_
        have hy := single_nonneg (m := b) j
        generalize (Pi.single j 1 : Fin b → ℝ) = y at hy
        refine hS 0 0 0 ((W * C) *ᵥ y) 0 y le_rfl hy ?_
        have e : A *ᵥ ((W * C) *ᵥ y) = C *ᵥ y := by
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hAW, Matrix.one_mul]
        simp only [stepResidual, Matrix.mulVec_zero, e, sub_self, sub_zero]
        exact le_rfl
    · rintro ⟨h1, h2, h3⟩
      exact compares_of_nonneg A W B C hWA h1 h2 h3
  · intro m b A W B C u v g h hWA hAW hnn hu hg hres t
    induction t with
    | zero => exact hu
    | succ t ih =>
      obtain ⟨h1, h2, h3⟩ := hnn t
      exact compares_of_nonneg (A t) (W t) (B t) (C t) (hWA t) h1 h2 h3 _ _ _ _ _ _ ih (hg t)
        (hres t)
  · refine ⟨!![1], !![1], !![-1], !![0], ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp
    · ext i j; fin_cases i; fin_cases j; simp
    · intro h
      have := h ![0] ![1] ![1] ![0] ![0] ![0] (by simp [Pi.le_def]) le_rfl (by
        simp [stepResidual, Pi.le_def])
      have := this 0
      norm_num at this
