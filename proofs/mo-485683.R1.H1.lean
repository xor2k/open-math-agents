import OMAReductions.R_mo_485683_R1
import Mathlib

-- Credit: @longvvy

namespace OMA.P_mo_485683_R1_H1

open OMA.S_mo_485683

private lemma inv_mem_vonNeumann {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (N : VonNeumannAlgebra E)
    (x : N.toStarSubalgebra) (u : (E →L[ℂ] E)ˣ) (hu : (u : E →L[ℂ] E) = (x : E →L[ℂ] E)) :
    ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) ∈ N := by
  change ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) ∈ N.carrier
  rw [← N.centralizer_centralizer']
  intro z hz
  have hcomm : z * (u : E →L[ℂ] E) = (u : E →L[ℂ] E) * z := by
    rw [hu]
    exact (hz (x : E →L[ℂ] E) x.2).symm
  calc
    z * (u⁻¹ : (E →L[ℂ] E)ˣ) = ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * ((u : E →L[ℂ] E) * z) * (u⁻¹ : (E →L[ℂ] E)ˣ) := by
      simp
    _ = ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (z * (u : E →L[ℂ] E)) * (u⁻¹ : (E →L[ℂ] E)ˣ) := by
      rw [hcomm]
    _ = ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * z := by
      simp [mul_assoc]

private lemma isUnit_coe_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (N : VonNeumannAlgebra E) (x : N.toStarSubalgebra) :
    IsUnit (x : E →L[ℂ] E) ↔ IsUnit x := by
  constructor
  · rintro ⟨u, hu⟩
    have hinv : ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) ∈ N.toStarSubalgebra :=
      inv_mem_vonNeumann N x u hu
    refine ⟨⟨x, ⟨((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E), hinv⟩, ?_, ?_⟩, rfl⟩
    · apply Subtype.ext
      change (x : E →L[ℂ] E) * ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) = 1
      rw [← hu]
      exact u.mul_inv
    · apply Subtype.ext
      change ((u⁻¹ : (E →L[ℂ] E)ˣ) : E →L[ℂ] E) * (x : E →L[ℂ] E) = 1
      rw [← hu]
      exact u.inv_mul
  · rintro ⟨u, rfl⟩
    exact (u.map N.toStarSubalgebra.subtype.toMonoidHom).isUnit

private lemma spectrum_coe_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (N : VonNeumannAlgebra E) (x : N.toStarSubalgebra) :
    spectrum ℂ (x : E →L[ℂ] E) = spectrum ℂ x := by
  ext c
  simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hcoe : (c • (1 : E →L[ℂ] E) - (x : E →L[ℂ] E)) =
      ((c • (1 : N.toStarSubalgebra) - x : N.toStarSubalgebra) : E →L[ℂ] E) := by
    simp
  rw [hcoe, isUnit_coe_iff]

private lemma spectrum_aut_coe_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (N : VonNeumannAlgebra E)
    (a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (x : N.toStarSubalgebra) :
    spectrum ℂ (a x : E →L[ℂ] E) = spectrum ℂ (x : E →L[ℂ] E) := by
  rw [spectrum_coe_eq, spectrum_coe_eq]
  exact AlgEquiv.spectrum_eq a.toAlgEquiv x

private lemma isSelfAdjoint_aut_coe {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (N : VonNeumannAlgebra E)
    (a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) {x : N.toStarSubalgebra}
    (hx : IsSelfAdjoint (x : E →L[ℂ] E)) :
    IsSelfAdjoint (a x : E →L[ℂ] E) := by
  have hx' : IsSelfAdjoint x := by
    apply Subtype.ext
    exact hx
  have ha' : IsSelfAdjoint (a x) := hx'.map a
  exact congrArg Subtype.val ha'

private lemma aut_pos_and_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (N : VonNeumannAlgebra E)
    (a : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra) (T : N.toStarSubalgebra) :
    ((T : E →L[ℂ] E).IsPositive → (a T : E →L[ℂ] E).IsPositive) ∧
    ‖(a T : E →L[ℂ] E)‖ ≤ ‖(T : E →L[ℂ] E)‖ := by
  constructor
  · intro hT
    have hnonneg : (0 : E →L[ℂ] E) ≤ (T : E →L[ℂ] E) :=
      (ContinuousLinearMap.nonneg_iff_isPositive (T : E →L[ℂ] E)).mpr hT
    have hsa_T : IsSelfAdjoint (T : E →L[ℂ] E) := hT.isSelfAdjoint
    have hsa_aT : IsSelfAdjoint (a T : E →L[ℂ] E) := isSelfAdjoint_aut_coe N a hsa_T
    have hspec_eq : spectrum ℂ (a T : E →L[ℂ] E) = spectrum ℂ (T : E →L[ℂ] E) :=
      spectrum_aut_coe_eq N a T
    have hspec_aT : ∀ z ∈ spectrum ℝ (a T : E →L[ℂ] E), 0 ≤ z := by
      intro z hz
      have hzC : (z : ℂ) ∈ spectrum ℂ (a T : E →L[ℂ] E) := by
        simpa using spectrum.algebraMap_mem ℂ hz
      rw [hspec_eq] at hzC
      have hzR : z ∈ spectrum ℝ (T : E →L[ℂ] E) :=
        (spectrum.algebraMap_mem_iff (R := ℝ) (S := ℂ) (a := (T : E →L[ℂ] E))).mp hzC
      exact spectrum_nonneg_of_nonneg hnonneg hzR
    have ha_nonneg : (0 : E →L[ℂ] E) ≤ (a T : E →L[ℂ] E) :=
      (StarOrderedRing.nonneg_iff_spectrum_nonneg (R := ℝ) (a := (a T : E →L[ℂ] E)) hsa_aT).mpr
        hspec_aT
    exact (ContinuousLinearMap.nonneg_iff_isPositive (a T : E →L[ℂ] E)).mp ha_nonneg
  · have hstar_eq : (a (star T * T) : E →L[ℂ] E) = star (a T : E →L[ℂ] E) * (a T : E →L[ℂ] E) := by
      have h1 : a (star T * T) = a (star T) * a T := map_mul a (star T) T
      have h2 : a (star T) = star (a T) := map_star a T
      rw [h1, h2]
      rfl
    have hsa1 : IsSelfAdjoint (star (a T : E →L[ℂ] E) * (a T : E →L[ℂ] E)) := .star_mul_self _
    have hsa2 : IsSelfAdjoint (star (T : E →L[ℂ] E) * (T : E →L[ℂ] E)) := .star_mul_self _
    have hsr : spectralRadius ℂ (star (a T : E →L[ℂ] E) * (a T : E →L[ℂ] E)) =
        spectralRadius ℂ (star (T : E →L[ℂ] E) * (T : E →L[ℂ] E)) := by
      simp only [spectralRadius, ← hstar_eq]
      rw [spectrum_aut_coe_eq]
      rfl
    rw [hsa1.spectralRadius_eq_nnnorm, hsa2.spectralRadius_eq_nnnorm] at hsr
    have hnn : ‖star (a T : E →L[ℂ] E) * (a T : E →L[ℂ] E)‖₊ =
        ‖star (T : E →L[ℂ] E) * (T : E →L[ℂ] E)‖₊ :=
      ENNReal.coe_inj.mp hsr
    have hn : ‖star (a T : E →L[ℂ] E) * (a T : E →L[ℂ] E)‖ =
        ‖star (T : E →L[ℂ] E) * (T : E →L[ℂ] E)‖ :=
      congrArg NNReal.toReal hnn
    rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self] at hn
    nlinarith [norm_nonneg (a T : E →L[ℂ] E), norm_nonneg (T : E →L[ℂ] E)]

end OMA.P_mo_485683_R1_H1

theorem OMA.solution : OMA.R_mo_485683_R1.H1 :=
  fun _ N a T => OMA.P_mo_485683_R1_H1.aut_pos_and_norm N a T
