import OMAStatements.S_mo_437155
import Mathlib

namespace OMA.P_mo_437155

open Polynomial

/-- the denominator power of a rational power is an integer power -/
lemma rpow_den (b : ℝ) (hb : 0 < b) (x : ℚ) (hx : 0 ≤ x) :
    (b ^ (x : ℝ)) ^ x.den = b ^ x.num.natAbs := by
  have hnum : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have e : x * (x.den : ℚ) = ((x.num.natAbs : ℕ) : ℚ) := by
    rw [Rat.mul_den_eq_num]
    have := Int.natAbs_of_nonneg hnum
    rw [← Int.cast_natCast, this]
  have e' : (x : ℝ) * (x.den : ℝ) = ((x.num.natAbs : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) e
  rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le, e', Real.rpow_natCast]

/-- a rational value of a rational power bounds the denominator of the exponent -/
lemma den_bd (M : ℕ) (hM : 1 < M) (x : ℚ) (hx : 0 ≤ x) (ρ : ℚ)
    (h : (M : ℝ) ^ (x : ℝ) = (ρ : ℝ)) : x.den ≤ M := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hpow : ρ ^ x.den = (M : ℚ) ^ x.num.natAbs := by
    have := rpow_den (M : ℝ) hMpos x hx
    rw [h] at this
    exact_mod_cast this
  have hρ : ρ ≠ 0 := by
    intro h0
    rw [h0] at h
    have := Real.rpow_pos_of_pos hMpos (x : ℝ)
    rw [h] at this
    simp at this
  have hp : Nat.Prime M.minFac := Nat.minFac_prime (by omega)
  haveI : Fact (Nat.Prime M.minFac) := ⟨hp⟩
  have hv := congrArg (padicValRat M.minFac) hpow
  rw [padicValRat.pow, padicValRat.pow, padicValRat.of_nat] at hv
  have hv1 : 1 ≤ padicValNat M.minFac M :=
    one_le_padicValNat_of_dvd (by omega) (Nat.minFac_dvd M)
  have hdvd : (x.den : ℤ) ∣ ((x.num.natAbs * padicValNat M.minFac M : ℕ) : ℤ) :=
    ⟨padicValRat M.minFac ρ, by rw [Nat.cast_mul]; exact hv.symm⟩
  have hdvd' : x.den ∣ x.num.natAbs * padicValNat M.minFac M := Int.natCast_dvd_natCast.mp hdvd
  have hco : Nat.Coprime x.den x.num.natAbs := x.reduced.symm
  have hd2 : x.den ∣ padicValNat M.minFac M := hco.dvd_of_dvd_mul_left hdvd'
  have hle : x.den ≤ padicValNat M.minFac M := Nat.le_of_dvd (by omega) hd2
  have h1 : M.minFac ^ padicValNat M.minFac M ∣ M := pow_padicValNat_dvd
  have h2 : M.minFac ^ padicValNat M.minFac M ≤ M := Nat.le_of_dvd (by omega) h1
  have h3 : 2 ^ padicValNat M.minFac M ≤ M.minFac ^ padicValNat M.minFac M :=
    Nat.pow_le_pow_left hp.two_le _
  have h4 : padicValNat M.minFac M < 2 ^ padicValNat M.minFac M := Nat.lt_two_pow_self
  omega

/-- two positive real radicals with rational sum are rational -/
lemma rat_of_sum (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (q r : ℕ) (hq : q ≠ 0) (hr : r ≠ 0)
    (A K N : ℚ) (h1 : α ^ q = (A : ℝ)) (h2 : β ^ r = (K : ℝ)) (h3 : α + β = (N : ℝ)) :
    ∃ ρ : ℚ, α = (ρ : ℝ) := by
  by_contra hno
  have hint : IsIntegral ℚ α := ⟨X ^ q - C A, monic_X_pow_sub_C A hq, by simp [h1]⟩
  have hnr : α ∉ (algebraMap ℚ ℝ).range := by
    rintro ⟨ρ, hρ⟩
    exact hno ⟨ρ, by rw [← hρ]; simp⟩
  have h2le := (minpoly.two_le_natDegree_iff hint).mpr hnr
  have hirr : Irreducible (minpoly ℚ α) := minpoly.irreducible hint
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hirr.separable
    (IsAlgClosed.splits _)
  have hαroot : (α : ℂ) ∈ (minpoly ℚ α).rootSet ℂ := by
    rw [mem_rootSet]
    refine ⟨hirr.ne_zero, ?_⟩
    have := aeval_algebraMap_apply ℂ α (minpoly ℚ α)
    rw [minpoly.aeval, map_zero] at this
    exact this
  obtain ⟨⟨z, hz⟩, hne⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcard]; omega)
    (⟨(α : ℂ), hαroot⟩ : (minpoly ℚ α).rootSet ℂ)
  have hzne : z ≠ (α : ℂ) := fun h => hne (Subtype.ext h)
  have hz0 : aeval z (minpoly ℚ α) = 0 := (mem_rootSet.mp hz).2
  have tr : ∀ f : ℚ[X], aeval α f = 0 → aeval z f = 0 := by
    intro f hf
    obtain ⟨g, hg⟩ := minpoly.dvd ℚ α hf
    rw [hg, map_mul, hz0, zero_mul]
  have e1 : z ^ q = (A : ℂ) := by
    have := tr (X ^ q - C A) (by simp [h1])
    simpa [sub_eq_zero] using this
  have hβ' : (N : ℝ) - α = β := by linarith
  have e2 : ((N : ℂ) - z) ^ r = (K : ℂ) := by
    have := tr ((C N - X) ^ r - C K) (by simp [hβ', h2])
    simpa [sub_eq_zero] using this
  have n1 : ‖z‖ = α := by
    have : ‖z‖ ^ q = α ^ q := by
      rw [← norm_pow, e1, h1, ← Complex.ofReal_ratCast, Complex.norm_of_nonneg]
      rw [← h1]
      positivity
    exact (pow_left_inj₀ (norm_nonneg z) hα.le hq).mp this
  have n2 : ‖(N : ℂ) - z‖ = β := by
    have : ‖(N : ℂ) - z‖ ^ r = β ^ r := by
      rw [← norm_pow, e2, h2, ← Complex.ofReal_ratCast, Complex.norm_of_nonneg]
      rw [← h2]
      positivity
    exact (pow_left_inj₀ (norm_nonneg _) hβ.le hr).mp this
  have hre := Complex.re_le_norm ((N : ℂ) - z)
  rw [n2, Complex.sub_re, Complex.ratCast_re] at hre
  have hre2 := Complex.re_le_norm z
  rw [n1] at hre2
  have hre3 : z.re = α := by linarith
  have hsq : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [n1, hre3] at hsq
  have him : z.im = 0 := by nlinarith
  exact hzne (Complex.ext (by simp [hre3]) (by simp [him]))

lemma int_mul (x : ℚ) (E : ℕ) (h : x.den ∣ E) : ∃ i : ℤ, (i : ℚ) = x * E := by
  obtain ⟨c, hc⟩ := h
  refine ⟨x.num * c, ?_⟩
  rw [hc]
  push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

lemma fact_ne (M : ℕ) : (1 / (M.factorial : ℚ)) ≠ 0 := by
  have : (M.factorial : ℚ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  positivity

end OMA.P_mo_437155

open OMA.P_mo_437155 in
theorem OMA.solution : type_of% @OMA.S_mo_437155.main := by
  intro m n hm hn
  have hM : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
  have hN : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
  have hM1 : 1 < m.toNat := by omega
  have hN1 : 1 < n.toNat := by omega
  have hmR : (m : ℝ) = ((m.toNat : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hM.symm
  have hnR : (n : ℝ) = ((n.toNat : ℕ) : ℝ) := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) hN.symm
  refine ⟨0, (Module.Basis.finTwoProd ℚ).unitsSMul
    ![Units.mk0 (1 / (m.toNat.factorial : ℚ)) (fact_ne _),
      Units.mk0 (1 / (n.toNat.factorial : ℚ)) (fact_ne _)], ?_⟩
  intro x y hx hy hk
  obtain ⟨k, hk⟩ := hk
  rw [hmR, hnR] at hk
  have hMpos : (0 : ℝ) < ((m.toNat : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m.toNat)
  have hNpos : (0 : ℝ) < ((n.toNat : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n.toNat)
  have hk' : ((m.toNat : ℕ) : ℝ) ^ (x : ℝ) + ((n.toNat : ℕ) : ℝ) ^ (y : ℝ) =
      (((((m * n + 1) * k : ℤ)) : ℚ) : ℝ) := by
    rw [hk]
    simp
  have hA : (((m.toNat : ℕ) : ℝ) ^ (x : ℝ)) ^ x.den =
      ((((m.toNat : ℚ) ^ x.num.natAbs : ℚ)) : ℝ) := by
    rw [rpow_den _ hMpos x hx]
    push_cast
    rfl
  have hB : (((n.toNat : ℕ) : ℝ) ^ (y : ℝ)) ^ y.den =
      ((((n.toNat : ℚ) ^ y.num.natAbs : ℚ)) : ℝ) := by
    rw [rpow_den _ hNpos y hy]
    push_cast
    rfl
  obtain ⟨ρ, hρ⟩ := rat_of_sum _ _ (Real.rpow_pos_of_pos hMpos _) (Real.rpow_pos_of_pos hNpos _)
    x.den y.den x.den_nz y.den_nz _ _ _ hA hB hk'
  obtain ⟨σ, hσ⟩ := rat_of_sum _ _ (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hMpos _)
    y.den x.den y.den_nz x.den_nz _ _ _ hB hA ((add_comm _ _).trans hk')
  have dx := den_bd _ hM1 x hx ρ hρ
  have dy := den_bd _ hN1 y hy σ hσ
  obtain ⟨i, hi⟩ := int_mul x m.toNat.factorial (Nat.dvd_factorial x.den_pos dx)
  obtain ⟨j, hj⟩ := int_mul y n.toNat.factorial (Nat.dvd_factorial y.den_pos dy)
  refine ⟨i, j, ?_⟩
  have f1 : (m.toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast m.toNat.factorial_ne_zero
  have f2 : (n.toNat.factorial : ℚ) ≠ 0 := by exact_mod_cast n.toNat.factorial_ne_zero
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply,
    Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  ext
  · simp [Units.smul_def, hi]
    field_simp
  · simp [Units.smul_def, hj]
    field_simp
