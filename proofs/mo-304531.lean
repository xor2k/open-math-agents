import OMAStatements.S_mo_304531

/-!
# Failure of the Jordan decomposition over F_2(t): proofs

Source: https://mathoverflow.net/questions/304531
Credit: @Kay0k1
-/

open OMA.S_mo_304531 Polynomial

namespace OMA.Proof_mo_304531

instance charTwo : CharP F2t 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) F2t).injective 2

lemma two_eq : (2 : F2t) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (algebraMap (ZMod 2) F2t) 2, h, map_zero]

lemma not_sq (b : F2t) : b ^ 2 ≠ RatFunc.X := by
  intro h
  have hX : (RatFunc.X : F2t) ≠ 0 := RatFunc.X_ne_zero
  have hb : b ≠ 0 := by
    rintro rfl
    apply hX
    rw [← h]
    ring
  have h' : b * b = RatFunc.X := by rw [← h]; ring
  have := congrArg RatFunc.intDegree h'
  rw [RatFunc.intDegree_mul hb hb, RatFunc.intDegree_X] at this
  omega

/-- The polynomial X² - t. -/
noncomputable def q : F2t[X] := X ^ 2 - C RatFunc.X

lemma q_irred : Irreducible q := X_pow_sub_C_irreducible_of_prime Nat.prime_two not_sq

lemma q_not_sep : ¬ q.Separable := by
  intro h
  have hd : derivative q = 0 := by
    have h22 : ((2 : ℕ) : F2t) = 0 := by rw [Nat.cast_ofNat, two_eq]
    rw [q, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
    rw [h22, map_zero, zero_mul]
  have hu : IsUnit q := by
    have hc : IsCoprime q (derivative q) := h
    rw [hd] at hc
    exact isCoprime_zero_right.1 hc
  have := Polynomial.natDegree_eq_zero_of_isUnit hu
  rw [q, Polynomial.natDegree_X_pow_sub_C] at this
  omega

lemma gmat_sq : gmat * gmat = (RatFunc.X : F2t) • (1 : Matrix (Fin 2) (Fin 2) F2t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gmat, Matrix.mul_apply, Fin.sum_univ_two]

abbrev V2 : Type := Fin 2 → F2t

lemma f_sq : Matrix.toLin' gmat * Matrix.toLin' gmat = algebraMap F2t (Module.End F2t V2) RatFunc.X := by
  rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, gmat_sq, map_smul, Matrix.toLin'_one, Algebra.algebraMap_eq_smul_one]
  rfl

lemma two_end : (2 : Module.End F2t V2) = 0 := by
  rw [← map_ofNat (algebraMap F2t (Module.End F2t V2)) 2, two_eq, map_zero]

lemma aeval_q (s : Module.End F2t V2) :
    aeval s q = s * s - algebraMap F2t (Module.End F2t V2) RatFunc.X := by
  rw [q, map_sub, aeval_X_pow, aeval_C, sq]

lemma no_decomp : ¬ HasJordanDecomp (Matrix.toLin' gmat) := by
  rintro ⟨s, n, ⟨k, hk⟩, hsep, hc, hf⟩
  have e : Matrix.toLin' gmat * Matrix.toLin' gmat = s * s + n * n := by
    rw [hf, add_mul, mul_add, mul_add, hc.eq]
    have h0 : n * s + n * s = 0 := by rw [← two_mul, two_end, zero_mul]
    calc s * s + n * s + (n * s + n * n) = s * s + n * n + (n * s + n * s) := by abel
      _ = s * s + n * n := by rw [h0, add_zero]
  have hq : aeval s q = -(n * n) := by
    rw [aeval_q, ← f_sq, e]
    abel
  have hnn : (n * n) ^ k = 0 := by rw [(Commute.refl n).mul_pow, hk, zero_mul]
  obtain ⟨m, hm⟩ := (show IsNilpotent (n * n) from ⟨k, hnn⟩).neg
  have hqk : aeval s (q ^ m) = 0 := by
    rw [map_pow, hq, hm]
  have hdvd : minpoly F2t s ∣ q ^ m := minpoly.dvd F2t s hqk
  obtain ⟨i, -, hi⟩ := (dvd_prime_pow q_irred.prime m).1 hdvd
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · rw [h0, pow_zero] at hi
    exact minpoly.not_isUnit F2t s (associated_one_iff_isUnit.1 hi)
  · have hqp : q ∣ minpoly F2t s := (dvd_pow_self q hpos.ne').trans hi.symm.dvd
    exact q_not_sep (hsep.of_dvd hqp)

end OMA.Proof_mo_304531

open OMA.Proof_mo_304531 in
theorem OMA.solution : type_of% @OMA.S_mo_304531.main := by
  refine ⟨?_, gmat_sq, no_decomp, ?_, ?_⟩
  · intro K V _ _ _ _ _ f
    obtain ⟨n, hn, s, hs, hnil, hss, hfe⟩ := Module.End.exists_isNilpotent_isSemisimple (f := f)
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hn hs
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hn
    obtain ⟨r, rfl⟩ := (AlgHom.mem_range _).1 hs
    refine ⟨aeval f r, aeval f p, hnil, ?_, ?_, hfe.trans (add_comm _ _)⟩
    · exact PerfectField.separable_iff_squarefree.2 hss.minpoly_squarefree
    · rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
  · apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero q_irred.squarefree
    rw [aeval_q, f_sq, sub_self]
  · intro h
    exact no_decomp ⟨_, 0, IsNilpotent.zero, h, Commute.zero_right _, (add_zero _).symm⟩
