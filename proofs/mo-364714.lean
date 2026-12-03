import OMAStatements.S_mo_364714

open OMA.S_mo_364714
open scoped Matrix

lemma mo364714_smul_right (a b : Vec) (r : ℝ) :
    dotProduct a (r • b) = r * dotProduct a b := by
  simp [dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

lemma mo364714_smul_left (a b : Vec) (r : ℝ) :
    dotProduct (r • a) b = r * dotProduct a b := by
  simp [dotProduct, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  let p (i : Fin 3) : Polynomial ℝ :=
    Polynomial.C (e i 0) + Polynomial.C (e i 1) * Polynomial.X +
      Polynomial.C (e i 2) * Polynomial.X ^ 2
  have hp (i : Fin 3) : p i ≠ 0 := by
    intro hz
    have h0 := congrArg (fun f : Polynomial ℝ => f.coeff 0) hz
    have h1 := congrArg (fun f : Polynomial ℝ => f.coeff 1) hz
    have h2 := congrArg (fun f : Polynomial ℝ => f.coeff 2) hz
    simp [p, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X] at h0 h1 h2
    simpa [dotProduct, Fin.sum_univ_three, h0, h1, h2] using he i
  have ht : ∃ t : ℝ, Polynomial.eval t (p 0 * p 1 * p 2) ≠ 0 := by
    by_contra! hz
    apply (mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2))
    apply Polynomial.funext
    simpa using hz
  obtain ⟨t, ht⟩ := ht
  let w : Vec := ![1, t, t ^ 2]
  have hw (i : Fin 3) : dotProduct (e i) w ≠ 0 := by
    have hval : dotProduct (e i) w = Polynomial.eval t (p i) := by
      simp [p, w, dotProduct, Fin.sum_univ_three]
    rw [hval]
    intro hz
    apply ht
    fin_cases i <;> simp_all
  let s := Real.sqrt (dotProduct w w)
  have hwpos : 0 < dotProduct w w := by
    simp [w, dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hspos : 0 < s := Real.sqrt_pos.2 hwpos
  have hs : s ^ 2 = dotProduct w w := Real.sq_sqrt hwpos.le
  let u : Vec := s⁻¹ • w
  have hu : dotProduct u u = 1 := by
    dsimp [u]
    rw [mo364714_smul_left, mo364714_smul_right, ← hs]
    field_simp [hspos.ne']
  have hsol (a : Vec) (ha : dotProduct a a = 1)
      (hae : ∀ i, dotProduct (e i) a ≠ 0) : IsSolution e 0 (0, a, 0) := by
    simpa [IsSolution, dotProduct] using And.intro ha hae
  refine ⟨0, (0, u, 0), (0, (-1 : ℝ) • u, 0), ?_, ?_, ?_⟩
  · intro h
    have hvec : u = (-1 : ℝ) • u := congrArg (fun x : ℝ × Vec × Vec => x.2.1) h
    have hdot : dotProduct u u = dotProduct u ((-1 : ℝ) • u) :=
      congrArg (fun a : Vec => dotProduct u a) hvec
    have hneg : dotProduct u ((-1 : ℝ) • u) = -1 := by
      rw [mo364714_smul_right, hu]
      norm_num
    rw [hu, hneg] at hdot
    norm_num at hdot
  · apply hsol u hu
    intro i
    exact (mo364714_smul_right _ _ _).trans_ne (mul_ne_zero (inv_ne_zero hspos.ne') (hw i))
  · apply hsol
    · rw [mo364714_smul_left, mo364714_smul_right, hu]
      norm_num
    · intro i
      rw [mo364714_smul_right]
      exact mul_ne_zero (by norm_num) (by
        dsimp [u]
        rw [mo364714_smul_right]
        exact mul_ne_zero (inv_ne_zero hspos.ne') (hw i))
