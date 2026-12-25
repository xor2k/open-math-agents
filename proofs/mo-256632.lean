import OMAStatements.S_mo_256632
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_256632.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ ι σ f j x
    have hcomm : ∀ (i : ι) (g : MvPolynomial ι R),
        MvPolynomial.pderiv i (MvPolynomial.map σ.toRingHom g) =
          MvPolynomial.map σ.toRingHom (MvPolynomial.pderiv i g) := by
      intro i g
      induction g using MvPolynomial.induction_on with
      | C r => simp
      | add p q ihp ihq =>
        simp only [map_add, ihp, ihq]
      | mul_X p k ihp =>
        rw [map_mul, MvPolynomial.map_X, Derivation.leibniz, Derivation.leibniz,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          map_add, map_mul, map_mul, ihp, MvPolynomial.map_X]
        by_cases hki : k = i
        · subst hki; simp
        · simp [MvPolynomial.pderiv_X_of_ne hki]
    have hev : ∀ g : MvPolynomial ι R,
        MvPolynomial.eval (fun i ↦ σ (x i)) (MvPolynomial.map σ.toRingHom g) =
          σ (MvPolynomial.eval x g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r => simp
      | add p q ihp ihq => simp only [map_add, ihp, ihq]
      | mul_X p k ihp =>
        rw [map_mul, MvPolynomial.map_X, map_mul, MvPolynomial.eval_X, map_mul, MvPolynomial.eval_X, map_mul, ihp]
    refine ⟨hcomm j f, ?_, ?_⟩
    · rw [hev f]
      exact ⟨fun h ↦ σ.injective (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
    · constructor
      · intro h i
        have hi := h i
        rw [hcomm i f, hev] at hi
        exact σ.injective (by rw [hi, map_zero])
      · intro h i
        rw [hcomm i f, hev, h i, map_zero]
  · intro K _ _ ι σ f
    rw [MvPolynomial.map_map]
    have hrat : σ.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ K := by
      ext q
      exact map_ratCast σ.toRingHom q
    rw [hrat]
  · intro s hs2 hsp
    have hs1 : 1 < s := by nlinarith
    refine ⟨?_, ⟨Real.sqrt (1 + s), 0, by rw [Real.sq_sqrt (by linarith)]; ring⟩⟩
    rintro ⟨x, y, hxy⟩
    nlinarith [sq_nonneg x, sq_nonneg y]
