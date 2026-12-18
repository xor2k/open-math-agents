import OMAStatements.S_mo_366918

namespace OMA.S_mo_366918.Proof

open scoped BigOperators
open OMA.S_mo_366918

lemma pairExponent_inj {d : ℕ} (e : Fin d → ℕ) (he : Function.Injective e)
    (σ τ : Equiv.Perm (Fin d)) (h : pairExponent e σ τ = pairExponent e 1 1) : σ = 1 ∧ τ = 1 := by
  constructor
  · ext j
    have := congrArg (fun f => f (Sum.inl j)) h
    simp [pairExponent] at this
    simpa using congrArg Fin.val (he this)
  · ext j
    have := congrArg (fun f => f (Sum.inr j)) h
    simp [pairExponent] at this
    simpa using congrArg Fin.val (he this)

lemma staircase_ne_zero (d : ℕ) : staircaseDenominator d ≠ 0 := by
  intro h
  have he : Function.Injective (fun j : Fin d => (Fin.rev j).val) := by
    intro a b hab
    exact Fin.rev_injective (Fin.ext hab)
  have hcoeff : MvPolynomial.coeff (pairExponent (fun j : Fin d => (Fin.rev j).val) 1 1)
      (staircaseDenominator d) = 1 := by
    unfold staircaseDenominator pairAlternant
    rw [MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single 1]
    · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single 1]
      · simp
      · intro τ _ hτ
        rw [MvPolynomial.coeff_monomial, if_neg]
        intro h'
        exact hτ (pairExponent_inj _ he 1 τ h').2
      · simp
    · intro σ _ hσ
      rw [MvPolynomial.coeff_sum]
      apply Finset.sum_eq_zero
      intro τ _
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h'
      exact hσ (pairExponent_inj _ he σ τ h').1
    · simp
  rw [h, MvPolynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

lemma cutAndJoin_monomial {d : ℕ} (k : ℕ) (e : Exponents d) (c : ℚ) :
    cutAndJoin k (MvPolynomial.monomial e c : Poly d) =
      shiftedWeight k (fun j => e (Sum.inl j)) • MvPolynomial.monomial e c := by
  simp [cutAndJoin, MvPolynomial.monomial, AddMonoidAlgebra.coeffLinearEquiv]

lemma shiftedWeight_perm {d : ℕ} (k : ℕ) (e : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    shiftedWeight k (e ∘ σ) = shiftedWeight k e := by
  unfold shiftedWeight
  congr 2
  exact Equiv.sum_comp σ (fun j => ((e j : ℚ) - d + 1 / 2) ^ k)

lemma cutAndJoin_pair {d : ℕ} (k : ℕ) (e : Fin d → ℕ) :
    cutAndJoin k (pairAlternant e) = shiftedWeight k e • pairAlternant e := by
  unfold pairAlternant
  simp only [map_sum, cutAndJoin_monomial, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  congr 1
  have : (fun j => pairExponent e σ τ (Sum.inl j)) = e ∘ σ := by
    funext j; simp [pairExponent]
  rw [this, shiftedWeight_perm]

lemma smul_div_alg {d : ℕ} (c : ℚ) (P Q : Poly d) :
    c • (algebraMap (Poly d) (FractionRing (Poly d)) P /
      algebraMap (Poly d) (FractionRing (Poly d)) Q) =
    algebraMap (Poly d) (FractionRing (Poly d)) (c • P) /
      algebraMap (Poly d) (FractionRing (Poly d)) Q := by
  rw [← smul_div_assoc]
  congr 1
  exact ((Algebra.linearMap (Poly d) (FractionRing (Poly d))).restrictScalars ℚ).map_smul c P |>.symm

end OMA.S_mo_366918.Proof

open OMA.S_mo_366918 OMA.S_mo_366918.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_366918.main := by
  intro d
  refine ⟨staircase_ne_zero d, ?_⟩
  intro m r a i
  have key : ((a i : ℚ) + 1) • seriesNumerator d r (Function.update a i (a i + 1)) =
      cutAndJoin (r i + 1) (seriesNumerator d r a) := by
    unfold seriesNumerator
    simp only [map_sum, map_smul, cutAndJoin_pair, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl
    intro lam _
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hp : ∀ j ∈ Finset.univ.erase i,
        completedCycleValue (r j + 1) lam ^ Function.update a i (a i + 1) j /
          ((Function.update a i (a i + 1) j).factorial : ℚ) =
        completedCycleValue (r j + 1) lam ^ a j / ((a j).factorial : ℚ) := by
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.prod_congr rfl hp]
    simp only [Function.update_self, Nat.factorial_succ]
    unfold completedCycleValue
    push_cast
    field_simp
    ring
  unfold divideStaircases
  rw [← key, smul_div_alg]
