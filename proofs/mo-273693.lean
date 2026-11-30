import OMAStatements.S_mo_273693
import Mathlib

namespace OMA.P_mo_273693

/-- The target domain: power series in two variables over the rationals. -/
abbrev A := MvPowerSeries (Fin 2) ℚ

instance : IsDomain A := NoZeroDivisors.to_isDomain _

/-- The ring of the statement for n = 2. -/
abbrev R := MvPolynomial (Fin 2) (PowerSeries ℚ)

lemma hasSubst_xy : PowerSeries.HasSubst (MvPowerSeries.X 0 * MvPowerSeries.X 1 : A) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (by simp)

/-- substitution t to X0 * X1 -/
noncomputable def sT : PowerSeries ℚ →+* A := (PowerSeries.substAlgHom hasSubst_xy).toRingHom

/-- phi : t to X0 X1, y_i to X_i -/
noncomputable def phi : R →+* A := MvPolynomial.eval₂Hom sT (fun i => MvPowerSeries.X i)

lemma sT_X : sT PowerSeries.X = MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  exact PowerSeries.substAlgHom_X hasSubst_xy

lemma hasSubst_kill (j : Fin 2) : MvPowerSeries.HasSubst (fun i : Fin 2 => if i = j then (0 : A)
    else MvPowerSeries.X i) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro s
  split_ifs <;> simp

/-- kill the variable with index j -/
noncomputable def kill (j : Fin 2) : A →+* A :=
  (MvPowerSeries.substAlgHom (R := ℚ) (hasSubst_kill j)).toRingHom

lemma kill_X (j i : Fin 2) :
    kill j (MvPowerSeries.X i) = if i = j then (0 : A) else MvPowerSeries.X i := by
  simp only [kill, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom]
  rw [MvPowerSeries.subst_X (hasSubst_kill j)]

lemma X_ne_zero (i : Fin 2) : (MvPowerSeries.X i : A) ≠ 0 := by
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  rw [MvPowerSeries.coeff_X, if_pos rfl] at this
  simp at this

noncomputable def I : Ideal R := RingHom.ker phi

noncomputable def P (j : Fin 2) : Ideal R := RingHom.ker ((kill j).comp phi)

lemma I_prime : I.IsPrime := RingHom.ker_isPrime phi

lemma P_prime (j : Fin 2) : (P j).IsPrime := RingHom.ker_isPrime _

lemma I_le_P (j : Fin 2) : I ≤ P j := by
  intro x hx
  simp only [I, RingHom.mem_ker] at hx
  simp [P, RingHom.mem_ker, hx]

lemma phi_Ct : phi (MvPolynomial.C PowerSeries.X) = MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  simp [phi, sT_X]

lemma phi_y (i : Fin 2) : phi (MvPolynomial.X i) = MvPowerSeries.X i := by
  simp [phi]

lemma Ct_mem_P (j : Fin 2) : MvPolynomial.C (PowerSeries.X : PowerSeries ℚ) ∈ P j := by
  simp only [P, RingHom.mem_ker, RingHom.comp_apply, phi_Ct, map_mul, kill_X]
  fin_cases j <;> simp

lemma y_not_mem_P (i : Fin 2) : (MvPolynomial.X i : R) ∉ P (1 - i) := by
  simp only [P, RingHom.mem_ker, RingHom.comp_apply, phi_y, kill_X]
  fin_cases i <;> simp [X_ne_zero]

lemma rel_mem_I : (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C PowerSeries.X : R) ∈ I := by
  simp [I, RingHom.mem_ker, phi_Ct, phi_y]

end OMA.P_mo_273693

open OMA.P_mo_273693 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273693.main) := by
  intro h
  obtain ⟨N, hN, hirr⟩ := h ℚ 2 I I_prime
  set Z := {p : PrimeSpectrum R |
          I ≤ p.asIdeal ∧ (MvPolynomial.C (PowerSeries.X : PowerSeries ℚ)) ^ N ∈ p.asIdeal} with hZ
  have hcov : Z ⊆ PrimeSpectrum.zeroLocus {(MvPolynomial.X 0 : R)} ∪
      PrimeSpectrum.zeroLocus {(MvPolynomial.X 1 : R)} := by
    intro p hp
    obtain ⟨hI, hN'⟩ := hp
    have hrel := hI rel_mem_I
    have ht : MvPolynomial.C (PowerSeries.X : PowerSeries ℚ) ∈ p.asIdeal :=
      p.isPrime.mem_of_pow_mem N hN'
    have hxy : (MvPolynomial.X 0 * MvPolynomial.X 1 : R) ∈ p.asIdeal := by
      have := p.asIdeal.add_mem hrel ht
      simpa using this
    rcases p.isPrime.mem_or_mem hxy with h0 | h1
    · left; simpa [PrimeSpectrum.mem_zeroLocus] using h0
    · right; simpa [PrimeSpectrum.mem_zeroLocus] using h1
  have hmem : ∀ j : Fin 2, (⟨P j, P_prime j⟩ : PrimeSpectrum R) ∈ Z := by
    intro j
    refine ⟨I_le_P j, ?_⟩
    exact Ideal.pow_mem_of_mem _ (Ct_mem_P j) N hN
  rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hirr.isPreirreducible) _ _
    (PrimeSpectrum.isClosed_zeroLocus _) (PrimeSpectrum.isClosed_zeroLocus _) hcov with h0 | h1
  · have := h0 (hmem 1)
    simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe] at this
    exact y_not_mem_P 0 this
  · have := h1 (hmem 0)
    simp only [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe] at this
    exact y_not_mem_P 1 this
