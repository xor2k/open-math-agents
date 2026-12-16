import OMAStatements.S_mo_229315

open Polynomial

namespace OMA.S_mo_229315_proof

lemma not_flat_quotient (k : Type) [Field k] (p : Option k) :
    ¬ Module.Flat k[X] (k[X] ⧸ OMA.S_mo_229315.chartIdeal k p) := by
  intro hflat
  have htf : Module.IsTorsionFree k[X] (k[X] ⧸ OMA.S_mo_229315.chartIdeal k p) :=
    Module.Flat.isTorsionFree
  have hf0 : (X - C (p.getD 0) : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hreg := htf.isSMulRegular (isRegular_of_ne_zero hf0)
  have h1 : (X - C (p.getD 0) : k[X]) • (Ideal.Quotient.mk _ 1 : k[X] ⧸ OMA.S_mo_229315.chartIdeal k p)
      = (X - C (p.getD 0) : k[X]) • 0 := by
    rw [smul_zero]
    change Ideal.Quotient.mk _ ((X - C (p.getD 0) : k[X]) • (1 : k[X])) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simp [OMA.S_mo_229315.chartIdeal, RingHom.mem_ker]
  have h2 := hreg h1
  rw [Ideal.Quotient.eq_zero_iff_mem] at h2
  simp [OMA.S_mo_229315.chartIdeal, RingHom.mem_ker] at h2

end OMA.S_mo_229315_proof

open OMA.S_mo_229315_proof in
theorem OMA.solution : type_of% @OMA.S_mo_229315.main := by
  intro k _ _
  refine ⟨inferInstance, not_flat_quotient k, ?_⟩
  rintro ⟨D, hD, hflat⟩
  have hD0 : D = 0 := by
    ext p
    by_contra h
    exact not_flat_quotient k p (hflat p h)
  subst hD0
  let φ : (Option k →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => (1 : ℤ))
  have hle : OMA.S_mo_229315.principalDivisors k ≤ LinearMap.ker φ := by
    rw [OMA.S_mo_229315.principalDivisors, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    simp [φ]
  have := hle hD
  simp [φ] at this
