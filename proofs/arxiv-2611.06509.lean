import OMAStatements.S_arxiv_2611_06509

open scoped Polynomial
open Finset OMA.S_arxiv_2611_06509

private theorem regularPair_eval_zero {K : Type*} [Field K] (r : K) :
    (regularPair r).eval 0 = 1 := by
  simp [regularPair]

private theorem cancel_pair {K : Type*} [Field K] {r : K} (hr : r ≠ 0) :
    (pairFactor RatFunc.X (RatFunc.C r))⁻¹ *
        algebraMap K[X] (RatFunc K) (regularPair r) =
      RatFunc.C r⁻¹ * RatFunc.X := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hC : RatFunc.C r ≠ 0 := (map_ne_zero RatFunc.C).2 hr
  have hpair : pairFactor RatFunc.X (RatFunc.C r) * (RatFunc.C r⁻¹ * RatFunc.X) =
      algebraMap K[X] (RatFunc K) (regularPair r) := by
    simp only [pairFactor, regularPair, map_mul, map_add, map_one,
      RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_inv₀]
    field_simp [hX, hC]
    ring
  have hreg : regularPair r ≠ 0 := by
    intro h
    simpa [h] using regularPair_eval_zero r
  have hne : pairFactor RatFunc.X (RatFunc.C r) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hpair
    exact RatFunc.algebraMap_ne_zero hreg hpair.symm
  rw [← hpair, inv_mul_cancel_left₀ hne]

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_06509.main := by
  intro K _ a b x ha hb hx
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hinv (r : K) :
        pairFactor (RatFunc.X : RatFunc K)⁻¹ (RatFunc.C r) =
          pairFactor RatFunc.X (RatFunc.C r) := by
      simp only [pairFactor, inv_inv]
      exact mul_comm _ _
    simp only [coefficient, hinv]
  · simp [regularDenominator, Polynomial.eval_prod, Polynomial.eval_mul, regularPair_eval_zero]
  · exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => hx i))
      (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  · have hconstant :
        (∏ i, (x i / a) * (x i / b)) = (∏ i, x i) ^ 2 / (a ^ 4 * b ^ 4) := by
      simp only [div_mul_div_comm, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Fin.prod_const, pow_two]
    calc
      coefficient a b x RatFunc.X * algebraMap K[X] (RatFunc K) (regularDenominator a b x) =
          ∏ i, RatFunc.C ((x i / a) * (x i / b)) * (RatFunc.X : RatFunc K) ^ 2 := by
        rw [coefficient, regularDenominator, map_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_inv, map_mul, mul_mul_mul_comm,
          cancel_pair (div_ne_zero ha (hx i)), cancel_pair (div_ne_zero hb (hx i))]
        simp only [inv_div, map_mul, pow_two]
        ac_rfl
      _ = _ := by
        rw [Finset.prod_mul_distrib, ← map_prod RatFunc.C, hconstant, Fin.prod_const, ← pow_mul]
