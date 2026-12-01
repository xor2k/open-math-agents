import OMAStatements.S_mo_50940

namespace OMA.P_mo_50940

open OMA.S_mo_50940

private theorem branchModel_discriminant (t : ℚˣ) :
    (branchModel 0 1 (-1) t).Δ = 64 * (t : ℚ) ^ 6 := by
  simp only [branchModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

private def primeUnit (p : Nat.Primes) : ℚˣ :=
  Units.mk0 (p.val : ℚ) (by exact_mod_cast p.property.ne_zero)

private def primeClass (p : Nat.Primes) : CurveClass :=
  curveClass (branchModel 0 1 (-1) (primeUnit p))

private theorem primeClass_mem (p : Nat.Primes) :
    primeClass p ∈ fixedBranchClasses 0 1 (-1) := by
  refine ⟨primeUnit p, ⟨?_⟩, rfl⟩
  rw [branchModel_discriminant]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ (primeUnit p).ne_zero))

/-- The valuation of the discriminant at any prime is invariant modulo twelve under
an admissible Weierstrass change of variables. -/
private theorem primeClass_injective : Function.Injective primeClass := by
  intro p q heq
  by_contra hpq
  have horbit : MulAction.orbitRel (WeierstrassCurve.VariableChange ℚ) (WeierstrassCurve ℚ)
      (branchModel 0 1 (-1) (primeUnit p)) (branchModel 0 1 (-1) (primeUnit q)) :=
    Quotient.exact heq
  obtain ⟨C, hC⟩ := MulAction.orbitRel_apply.mp horbit
  dsimp only at hC
  have hdisc := WeierstrassCurve.variableChange_Δ (branchModel 0 1 (-1) (primeUnit q)) C
  rw [hC, branchModel_discriminant, branchModel_discriminant,
    mul_left_comm ((↑(C.u⁻¹) : ℚ) ^ 12)] at hdisc
  have hpowers := mul_left_cancel₀ (by norm_num : (64 : ℚ) ≠ 0) hdisc
  have : Fact p.val.Prime := ⟨p.property⟩
  have hdvd : ¬ p.val ∣ q.val := by
    intro hdvd
    exact hpq (Subtype.ext ((q.property.dvd_iff_eq p.property.ne_one).mp hdvd).symm)
  have hself : padicValRat p.val (primeUnit p : ℚ) = 1 :=
    padicValRat.self p.property.one_lt
  have hother : padicValRat p.val (primeUnit q : ℚ) = 0 := by
    change padicValRat p.val (q.val : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hdvd, Nat.cast_zero]
  have hval := congrArg (padicValRat p.val) hpowers
  rw [padicValRat.mul (pow_ne_zero _ (Units.ne_zero C.u⁻¹))
    (pow_ne_zero _ (primeUnit q).ne_zero)] at hval
  simp only [padicValRat.pow, hself, hother, mul_one, mul_zero, add_zero] at hval
  omega

end OMA.P_mo_50940

/-- For the branch locus consisting of zero, one, minus one and infinity, the prime
parameters give infinitely many rational isomorphism classes. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_50940.main) := by
  intro h
  exact Set.infinite_of_injective_forall_mem OMA.P_mo_50940.primeClass_injective
    OMA.P_mo_50940.primeClass_mem (h 0 1 (-1) (by norm_num) (by norm_num) (by norm_num))
