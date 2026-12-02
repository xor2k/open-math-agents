import OMAStatements.S_mo_365235

open Finset
open MvPowerSeries (coeff)

theorem OMA.solution : type_of% @OMA.S_mo_365235.main := by
  intro k _ ι c E
  classical
  let w (a : ι →₀ ℕ) := c (Multiplicative.ofAdd a)
  have convolution (f g : MvPowerSeries ι k) (a : ι →₀ ℕ) :
      w a * coeff a (f * g) =
        ∑ p ∈ antidiagonal a, (w p.1 * coeff p.1 f) * (w p.2 * coeff p.2 g) := by
    rw [MvPowerSeries.coeff_mul, mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hw : w a = w p.1 * w p.2 := by
      rw [← HasAntidiagonal.mem_antidiagonal.mp hp]
      exact c.map_mul (Multiplicative.ofAdd p.1) (Multiplicative.ofAdd p.2)
    rw [hw]
    ac_rfl
  let A : Subalgebra k (MvPowerSeries ι k) :=
    { carrier := {f | ∀ e ∈ E, ∀ a, w a * coeff a f = w (e a) * coeff (e a) f}
      add_mem' := by
        intro f g hf hg e he a
        simp only [map_add, mul_add, hf e he a, hg e he a]
      mul_mem' := by
        intro f g hf hg e he a
        change w a * coeff a (f * g) = w (e a) * coeff (e a) (f * g)
        rw [convolution, convolution]
        refine sum_equiv (e.toEquiv.prodCongr e.toEquiv) (fun p => ?_) (fun p _ => ?_)
        · change p ∈ antidiagonal a ↔ (e p.1, e p.2) ∈ antidiagonal (e a)
          simp only [HasAntidiagonal.mem_antidiagonal, ← e.map_add, e.injective.eq_iff]
        · exact congrArg₂ (· * ·) (hf e he p.1) (hg e he p.2)
      algebraMap_mem' := by
        intro r e _ a
        by_cases ha : a = 0
        · simp [ha]
        · simp [← MvPowerSeries.c_eq_algebraMap, MvPowerSeries.coeff_C,
            ha, e.map_eq_zero_iff]
      zero_mem' := by simp
      one_mem' := by
        intro e _ a
        by_cases ha : a = 0
        · simp [ha]
        · simp [MvPowerSeries.coeff_one, ha, e.map_eq_zero_iff] }
  refine ⟨⟨A.comap (MvPolynomial.coeToMvPowerSeries.algHom k), fun f => ?_⟩,
    ⟨A, fun _ => Iff.rfl⟩⟩
  change (∀ e ∈ E, ∀ a,
    w a * coeff a (MvPolynomial.coeToMvPowerSeries.algHom k f) =
      w (e a) * coeff (e a) (MvPolynomial.coeToMvPowerSeries.algHom k f)) ↔ _
  simp [w]
