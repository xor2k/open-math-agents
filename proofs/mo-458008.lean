import OMAStatements.S_mo_458008

open OMA.S_mo_458008 MvPolynomial

namespace OMA_Helpers

lemma unit_ab : IsUnit (1 + a * b) := by
  have h : IsUnit (algebraMap B A z) := IsLocalization.Away.algebraMap_isUnit z
  simpa only [z, map_add, map_one, map_mul, a, b] using h

lemma point {T : Type} [CommRing T] [Algebra ℂ T] (x y : T)
    (h : IsUnit (1 + x * y)) : ∃! p : A →ₐ[ℂ] T, p a = x ∧ p b = y := by
  let e : B →ₐ[ℂ] T := aeval (fun i : Bool => if i then y else x)
  have he : IsUnit (e z) := by simpa [e, z] using h
  have hu : ∀ s : Submonoid.powers z, IsUnit (e s) := by
    rintro ⟨s, n, rfl⟩
    simp only [map_pow]
    exact he.pow n
  let p : A →ₐ[ℂ] T := IsLocalization.liftAlgHom hu
  have hp : p a = x ∧ p b = y := by
    simp [p, a, b, IsLocalization.lift_eq, e]
  refine ⟨p, hp, ?_⟩
  intro q hq
  apply IsLocalization.algHom_ext (W := Submonoid.powers z)
  apply MvPolynomial.algHom_ext
  intro i
  cases i
  · exact hq.1.trans hp.1.symm
  · exact hq.2.trans hp.2.symm

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_458008.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro T _ _ x y
    constructor
    · constructor
      · exact fun h => point x y h.1
      · rintro ⟨p, ⟨rfl, rfl⟩, _⟩
        have h := unit_ab.map p
        simp only [map_add, map_one, map_mul] at h
        unfold fibre
        rw [mul_comm (p b) (p a)]
        exact ⟨h, h, rfl⟩
    · intro g
      simp [mul_comm (↑g : T), mul_assoc]
  · have : Algebra.Smooth ℂ B := {}
    have : Algebra.Smooth B A := Algebra.Smooth.of_isLocalization_Away z
    exact Algebra.Smooth.comp ℂ B A
  · rintro ⟨c, hc⟩
    have same (p : A →ₐ[ℂ] ℂ) : c (1 + a * b) = 1 + p a * p b := by
      obtain ⟨f, hf⟩ := hc p
      obtain ⟨r, _, hr⟩ := Polynomial.isUnit_iff.mp (unit_ab.map f)
      obtain ⟨h₀, h₁⟩ := hf (1 + a * b)
      rw [← h₀, ← hr, Polynomial.eval_C]
      rw [← hr, Polynomial.eval_C, map_add, map_one, map_mul] at h₁
      exact h₁
    obtain ⟨p, hp, _⟩ := point (0 : ℂ) 0 (by simp)
    obtain ⟨q, hq, _⟩ := point (1 : ℂ) 1 (by norm_num [isUnit_iff_ne_zero])
    have h := (same p).symm.trans (same q)
    norm_num [hp.1, hp.2, hq.1, hq.2] at h
