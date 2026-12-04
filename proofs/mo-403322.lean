import OMAStatements.S_mo_403322
open OMA.S_mo_403322
open Polynomial

lemma quadratic_orbit_bound {E : Type*} [Field E] [Algebra ℚ E]
    (r q : ℚ) (z : E)
    (hz : aeval z (X^2 - C r * X + C q) = 0) :
    ∃ w : E, ∀ σ : E ≃ₐ[ℚ] E, σ z = z ∨ σ z = w := by
  have h : z^2 - algebraMap ℚ E r * z + algebraMap ℚ E q = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C] using hz
  refine ⟨algebraMap ℚ E r - z, ?_⟩
  intro σ
  have hσ := congrArg (fun x : E => σ x) h
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, AlgEquiv.commutes] at hσ
  have hfactor : (σ z - z) * (σ z - (algebraMap ℚ E r - z)) = 0 := by
    linear_combination hσ - h
  exact (mul_eq_zero.mp hfactor).imp sub_eq_zero.mp sub_eq_zero.mp

theorem OMA.solution : type_of% @OMA.S_mo_403322.main := by
  intro K L _ _ _ _ _ _ _ _ _ f _ _ _ q a b P hdisc z hz
  obtain ⟨d, hd⟩ := hdisc
  let r : ℚ := (a + d) / 2
  let t : ℚ := (a - d) / 2
  have hsum : r + t = a := by
    dsimp only [r, t]
    ring
  have hprod : r * t = b - 2*q := by
    dsimp only [r, t]
    nlinarith [hd]
  have hsumC : C r + C t = C a := by rw [← map_add, hsum]
  have hprodC : C r * C t + C q + C q = C b := by
    rw [← map_mul, hprod, ← map_add, ← map_add]
    congr 1
    ring
  have hP : (X^2 - C r * X + C q) * (X^2 - C t * X + C q) = P := by
    calc
      _ = X^4 - (C r + C t) * X^3 + (C r * C t + C q + C q) * X^2 -
          (C q * (C r + C t)) * X + C q ^ 2 := by ring
      _ = P := by
        rw [hsumC, hprodC, ← map_mul, ← map_pow]
  have h := (congrArg (aeval z) hP).trans hz
  rw [map_mul] at h
  rcases mul_eq_zero.mp h with hr | ht
  · exact quadratic_orbit_bound r q z hr
  · exact quadratic_orbit_bound t q z ht
