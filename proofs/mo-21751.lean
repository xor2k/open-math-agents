import OMAStatements.S_mo_21751
import Mathlib

open TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_21751.main := by
  intro hinj
  let f1 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) (AlgHom.id ℝ ℂ)
  let f2 : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
  let p1 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f1.toRingHom, RingHom.ker_isPrime _⟩
  let p2 : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f2.toRingHom, RingHom.ker_isPrime _⟩
  have hne : p1 ≠ p2 := by
    intro h
    have hx : (Complex.I ⊗ₜ[ℝ] (1:ℂ) - (1:ℂ) ⊗ₜ[ℝ] Complex.I) ∈ p1.asIdeal := by
      simp [p1, f1, RingHom.mem_ker]
    rw [h] at hx
    simp [p2, f2, RingHom.mem_ker] at hx
  apply hne
  apply hinj
  have hu : ∀ a b : PrimeSpectrum ℂ, a = b := by
    intro a b; ext1
    rw [Ideal.eq_bot_of_prime a.asIdeal, Ideal.eq_bot_of_prime b.asIdeal]
  exact Prod.ext (hu _ _) (hu _ _)
