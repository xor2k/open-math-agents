import OMAStatements.S_mo_381183
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_381183

lemma s_add (a b : ℤ) : signInt (a + b) = signInt a * signInt b := by
  unfold signInt
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [Int.even_add, ha, hb]

lemma s_cases (a : ℤ) : signInt a = 1 ∨ signInt a = -1 := by
  unfold signInt
  by_cases ha : Even a <;> simp [ha]

lemma s_one : signInt 1 = -1 := by simp [signInt]
lemma s_zero : signInt 0 = 1 := by simp [signInt]

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

lemma skew (p₁ p₂ : ℤ) (D₁ D₂ : A →ₗ[k] A) :
    gComm p₂ p₁ D₂ D₁ = -(signInt (p₁ * p₂) • gComm p₁ p₂ D₁ D₂) := by
  ext a
  unfold gComm
  rw [mul_comm p₂ p₁]
  rcases s_cases (p₁ * p₂) with h | h <;> simp [h] <;> abel

lemma jacobi (p₁ p₂ p₃ : ℤ) (D₁ D₂ D₃ : A →ₗ[k] A) :
    gComm p₁ (p₂ + p₃) D₁ (gComm p₂ p₃ D₂ D₃) =
      gComm (p₁ + p₂) p₃ (gComm p₁ p₂ D₁ D₂) D₃ +
      signInt (p₁ * p₂) • gComm p₂ (p₁ + p₃) D₂ (gComm p₁ p₃ D₁ D₃) := by
  ext a
  unfold gComm
  rw [mul_add, add_mul, mul_add, mul_comm p₂ p₁, s_add, s_add, s_add]
  rcases s_cases (p₁ * p₂) with h | h <;> rcases s_cases (p₁ * p₃) with h' | h' <;>
    rcases s_cases (p₂ * p₃) with h'' | h'' <;> simp [h, h', h''] <;> abel

lemma der (G : ℤ → A → Prop) (d : A →ₗ[k] A) (hG : IsDGAlg G d) (p₁ p₂ : ℤ)
    (D₁ D₂ : A →ₗ[k] A) (h₁ : IsGradedDer G p₁ D₁) (h₂ : IsGradedDer G p₂ D₂) :
    IsGradedDer G (p₁ + p₂) (gComm p₁ p₂ D₁ D₂) := by
  obtain ⟨hadd, hsm, -, -, -⟩ := hG
  refine ⟨fun r a ha => ?_, fun r a b ha => ?_⟩
  · have e1 := h₁.1 _ _ (h₂.1 _ _ ha)
    have e2 := h₂.1 _ _ (h₁.1 _ _ ha)
    rw [← add_assoc] at e1 e2
    rw [add_comm p₂ p₁] at e2
    have e3 := hadd _ _ _ e1 (hsm _ (-signInt (p₁ * p₂)) _ e2)
    simpa [gComm, sub_eq_add_neg] using e3
  · have e1 := h₁.2 _ _ (D₂ b) ha
    have e2 := h₂.2 _ _ (D₁ b) ha
    have e3 := h₁.2 _ _ b (h₂.1 _ _ ha)
    have e4 := h₂.2 _ _ b (h₁.1 _ _ ha)
    rw [mul_add, s_add] at e3 e4
    rw [mul_comm p₂ p₁] at e4
    simp only [gComm, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      h₁.2 _ _ b ha, h₂.2 _ _ b ha, map_add, map_zsmul, e1, e2, e3, e4, add_mul, s_add]
    rcases s_cases (p₁ * p₂) with h | h <;> rcases s_cases (p₁ * r) with h' | h' <;>
      rcases s_cases (p₂ * r) with h'' | h'' <;>
      simp [h, h', h'', sub_mul, mul_sub, add_mul, mul_add] <;> abel

lemma der0 {B : Type*} [CommRing B] [Algebra k B] (D : Derivation k B B) :
    IsGradedDer (fun r _ => r = 0) 0 D.toLinearMap := by
  refine ⟨fun d a h => by simpa using h, fun d a b _ => ?_⟩
  simp [s_zero, mul_comm, add_comm]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_381183 in
theorem OMA.solution : type_of% @OMA.S_mo_381183.main := by
  intro k _ _
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ G d hG
    refine ⟨der G d hG, skew, jacobi, fun p D hD => der G d hG 1 p d D hG.2.2.2.1 hD, ?_, ?_⟩
    · intro p D
      have hd := hG.2.2.2.2
      ext a
      unfold gComm
      rw [one_mul, one_mul, s_add, s_one]
      rcases s_cases p with h | h <;> simp [h, hd]
    · intro p₁ p₂ D₁ D₂
      have h := jacobi 1 p₁ p₂ d D₁ D₂
      rwa [one_mul] at h
  · refine ⟨(Polynomial.derivative' (R := k)).toLinearMap, der0 _, ?_, ?_⟩
    · intro h
      have := h Polynomial.X dvd_rfl
      simp [Polynomial.X_dvd_iff] at this
    · rintro ⟨Db, h⟩
      have := h Polynomial.X
      simp at this
  · refine ⟨(MvPolynomial.pderiv (R := k) (0 : Fin 2)).toLinearMap,
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) •
        MvPolynomial.pderiv (R := k) (1 : Fin 2)).toLinearMap,
      der0 _, der0 _, ?_, ?_⟩
    · intro f
      exact ⟨MvPolynomial.pderiv 1 f, by simp⟩
    · intro h
      obtain ⟨g, hg⟩ := h (MvPolynomial.X 1)
      have := congrArg (MvPolynomial.eval (fun _ => (0 : k))) hg
      simp [gComm, s_zero, MvPolynomial.pderiv_X] at this
