import OMAStatements.S_mo_514072

namespace OMA.S_mo_514072_Proof

lemma differentIdeal_padicInt_self (p : ℕ) [Fact p.Prime] :
    differentIdeal ℤ_[p] ℤ_[p] = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have h := aeval_derivative_mem_differentIdeal
    (A := ℤ_[p]) (B := ℤ_[p]) (K := ℚ_[p]) (L := ℚ_[p]) (x := (0 : ℤ_[p]))
  have hzero : minpoly ℤ_[p] (0 : ℤ_[p]) = Polynomial.X := by
    simpa using minpoly.eq_X_sub_C_of_algebraMap_inj (B := ℤ_[p]) (0 : ℤ_[p])
      (show Function.Injective (algebraMap ℤ_[p] ℤ_[p]) from fun _ _ e => e)
  simpa [hzero] using h

lemma finiteFactor_eq_one (s : ℂ) (p : Nat.Primes) :
    OMA.S_mo_514072.finiteFactor s p = 1 := by
  unfold OMA.S_mo_514072.finiteFactor
  have : Fact (Nat.Prime p.val) := ⟨p.property⟩
  rw [differentIdeal_padicInt_self p.val]
  simp [Submodule.cardQuot_top]

lemma hasProd_finiteFactor (s : ℂ) :
    HasProd (OMA.S_mo_514072.finiteFactor s) 1 := by
  rw [show OMA.S_mo_514072.finiteFactor s = fun _ => 1 from funext (finiteFactor_eq_one s)]
  exact hasProd_one

end OMA.S_mo_514072_Proof

theorem OMA.solution : type_of% @OMA.S_mo_514072.main := by
  refine ⟨OMA.S_mo_514072_Proof.differentIdeal_padicInt_self,
    OMA.S_mo_514072_Proof.hasProd_finiteFactor, ?_⟩
  intro s hs hs1
  have hprod : (∏' p, OMA.S_mo_514072.finiteFactor s p) = 1 :=
    (OMA.S_mo_514072_Proof.hasProd_finiteFactor s).tprod_eq
  have hzeta := riemannZeta_one_sub hs hs1
  have h2 : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have hmul : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
    have h2' : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2', Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  have hmain : riemannZeta (1 - s) =
      ((2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
        Complex.cos (Real.pi * s / 2) * Complex.Gamma s) * riemannZeta s := by
    rw [hzeta, h2, hmul]
    ring
  refine ⟨?_, hmain⟩
  rw [hprod, mul_one]
  exact hmain
