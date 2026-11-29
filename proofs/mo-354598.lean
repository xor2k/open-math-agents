import OMAStatements.S_mo_354598
import Mathlib

namespace OMA.P354598

open Polynomial IsDedekindDomain NumberField

/-- The cubic `X^3 - 2` over the rationals. -/
noncomputable def f : ℚ[X] := X ^ 3 - C 2

theorem f_natDegree : f.natDegree = 3 := natDegree_X_pow_sub_C

theorem f_ne_zero : f ≠ 0 := (monic_X_pow_sub_C (2 : ℚ) (by norm_num)).ne_zero

theorem no_cube_root (b : ℚ) : b ^ 3 ≠ 2 := by
  intro h
  have h2 : ((b.num : ℚ) / b.den) ^ 3 = 2 := by rw [Rat.num_div_den]; exact h
  have hd : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_nz
  have h3 : (b.num : ℚ) ^ 3 = 2 * (b.den : ℚ) ^ 3 := by
    field_simp at h2
    linarith
  have h4 : b.num ^ 3 = 2 * (b.den : ℤ) ^ 3 := by exact_mod_cast h3
  have hcop : IsCoprime b.num (b.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact b.reduced
  have e1 : (2 : ℤ) ∣ b.num := by
    have : (2 : ℤ) ∣ b.num ^ 3 := ⟨_, h4⟩
    exact Int.prime_two.dvd_of_dvd_pow this
  obtain ⟨m, hm⟩ := e1
  have e2 : (2 : ℤ) ∣ (b.den : ℤ) := by
    have : (2 : ℤ) ∣ (b.den : ℤ) ^ 3 := ⟨2 * m ^ 3, by rw [hm] at h4; linarith⟩
    exact Int.prime_two.dvd_of_dvd_pow this
  have := hcop.isUnit_of_dvd' ⟨m, hm⟩ e2
  exact absurd (Int.isUnit_iff.mp this) (by decide)

theorem f_irreducible : Irreducible f :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_three no_cube_root

instance : Fact (Irreducible f) := ⟨f_irreducible⟩

/-- The field `Q(2^(1/3))`. -/
abbrev L : Type := AdjoinRoot f

instance : NumberField L where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  to_finiteDimensional := (AdjoinRoot.powerBasis f_ne_zero).finite

/-- The cube root of two. -/
noncomputable def t : L := AdjoinRoot.root f

theorem t_cube : t ^ 3 = 2 := by
  have h : aeval t f = 0 := by
    rw [aeval_def]
    have h := AdjoinRoot.eval₂_root f
    rw [← AdjoinRoot.algebraMap_eq] at h
    exact h
  have e : aeval t f = t ^ 3 - 2 := by simp [f]
  rw [e] at h
  linear_combination h

/-- The basis `1, t, t^2`. -/
noncomputable def b3 : Module.Basis (Fin 3) ℚ L :=
  (AdjoinRoot.powerBasis f_ne_zero).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, f_natDegree]))

theorem b3_apply (i : Fin 3) : b3 i = t ^ (i : ℕ) := by
  simp [b3, t, PowerBasis.coe_basis]

/-- The element `1 + 2 t - t^2`. -/
noncomputable def α : L := 1 + 2 * t - t ^ 2

/-- The matrix of multiplication by `α` in the basis `1, t, t^2`. -/
def M : Matrix (Fin 3) (Fin 3) ℚ := !![1, -2, 4; 2, 1, -2; -1, 2, 1]

theorem mul_basis (j : Fin 3) : α * b3 j = ∑ i, M i j • b3 i := by
  have ht := t_cube
  fin_cases j
  · simp [Fin.sum_univ_three, b3_apply, M, α, Algebra.smul_def]
    ring
  · simp [Fin.sum_univ_three, b3_apply, M, α, Algebra.smul_def]
    linear_combination (-1 : L) * ht
  · simp [Fin.sum_univ_three, b3_apply, M, α, Algebra.smul_def]
    linear_combination (2 - t) * ht

theorem norm_α : Algebra.norm ℚ α = 25 := by
  rw [Algebra.norm_eq_matrix_det b3]
  have hM : Algebra.leftMulMatrix b3 α = M := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, mul_basis j, Module.Basis.repr_sum_self]
  rw [hM, M, Matrix.det_fin_three]
  simp
  norm_num

theorem finrank_L : Module.finrank ℚ L = 3 := by
  rw [Module.finrank_eq_card_basis b3]
  simp

theorem t_integral : IsIntegral ℤ t := by
  refine ⟨X ^ 3 - C 2, monic_X_pow_sub_C (2 : ℤ) (by norm_num), ?_⟩
  simp [t_cube]

/-- The cube root of two as an algebraic integer. -/
noncomputable def θ : 𝓞 L := ⟨t, t_integral⟩

/-- The element `1 + 2 t - t^2` as an algebraic integer. -/
noncomputable def a : 𝓞 L := 1 + 2 * θ - θ ^ 2

theorem coe_θ : algebraMap (𝓞 L) L θ = t := rfl

theorem coe_a : ((a : 𝓞 L) : L) = α := by
  have h2 : algebraMap (𝓞 L) L 2 = 2 := map_ofNat _ 2
  simp [a, α, coe_θ, h2]

theorem θ_cube : θ ^ 3 = 2 := by
  apply RingOfIntegers.ext
  have h2 : algebraMap (𝓞 L) L 2 = 2 := map_ofNat _ 2
  show algebraMap (𝓞 L) L (θ ^ 3) = algebraMap (𝓞 L) L 2
  rw [map_pow, coe_θ, t_cube, h2]

theorem absNorm_a : Ideal.absNorm (Ideal.span {a}) = 25 := by
  rw [Ideal.absNorm_span_singleton]
  have h : ((Algebra.norm ℤ a : ℤ) : ℚ) = 25 := by
    rw [Algebra.coe_norm_int, coe_a, norm_α]
  have h2 : Algebra.norm ℤ a = 25 := by exact_mod_cast h
  rw [h2]
  rfl

/-- A prime of norm 5 cannot contain `a`. -/
theorem not_mem (P : Ideal (𝓞 L)) [hP : P.IsMaximal] (h5 : Ideal.absNorm P = 5) : a ∉ P := by
  intro ha
  have m5 : (5 : 𝓞 L) ∈ P := by
    have := Ideal.absNorm_mem P
    rw [h5] at this
    exact_mod_cast this
  have hone : (1 : 𝓞 L) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  have hcard : Nat.card (𝓞 L ⧸ P) = 5 := by
    rw [← h5, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 L ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)
  letI : Fintype (𝓞 L ⧸ P) := Fintype.ofFinite _
  letI : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have hF : (Ideal.Quotient.mk P θ) ^ 5 = Ideal.Quotient.mk P θ := by
    have := FiniteField.pow_card (Ideal.Quotient.mk P θ)
    rwa [← Nat.card_eq_fintype_card, hcard] at this
  have hmem : θ ^ 5 - θ ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hF, sub_self]
  have hθ := θ_cube
  have hprod : θ * (2 * θ - 1) ∈ P := by
    have e : θ * (2 * θ - 1) = θ ^ 5 - θ := by linear_combination (-(θ ^ 2)) * hθ
    rw [e]; exact hmem
  rcases hP.isPrime.mem_or_mem hprod with h | h
  · -- θ ∈ P, so 2 = θ^3 ∈ P and 1 = 5 - 2 * 2 ∈ P
    have h2 : (2 : 𝓞 L) ∈ P := by
      rw [← hθ]; exact Ideal.pow_mem_of_mem P h 3 (by norm_num)
    have : (1 : 𝓞 L) = 5 - 2 * 2 := by ring
    exact hone (this ▸ P.sub_mem m5 (P.mul_mem_left 2 h2))
  · -- 2θ - 1 ∈ P, so θ - 3 ∈ P, so 2 ∈ P
    have h3 : θ - 3 ∈ P := by
      have e : θ - 3 = 3 * (2 * θ - 1) - θ * 5 := by ring
      rw [e]; exact P.sub_mem (P.mul_mem_left 3 h) (P.mul_mem_left θ m5)
    have h2 : (2 : 𝓞 L) ∈ P := by
      have e : (2 : 𝓞 L) = -(θ + 1) * (θ - 3) - a := by simp only [a]; ring
      rw [e]; exact P.sub_mem (P.mul_mem_left _ h3) ha
    have : (1 : 𝓞 L) = 5 - 2 * 2 := by ring
    exact hone (this ▸ P.sub_mem m5 (P.mul_mem_left 2 h2))

theorem a_ne_zero : a ≠ 0 := by
  intro h
  have := absNorm_a
  rw [h] at this
  simp at this

end OMA.P354598

open OMA.P354598 IsDedekindDomain NumberField in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354598.main) := by
  intro hmain
  have hα : α ≠ 0 := by
    intro h
    have := norm_α
    rw [h] at this
    simp at this
  have key := hmain ℚ L finrank_L α 5 hα (by norm_num) (by rw [norm_α]; norm_num)
  -- a prime containing a
  have hne : Ideal.span {a} ≠ ⊤ := by
    intro h
    have := absNorm_a
    rw [h] at this
    simp at this
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
  have haP : a ∈ P := hle (Ideal.mem_span_singleton_self a)
  have hPbot : P ≠ ⊥ := by
    intro h
    rw [h] at haP
    exact a_ne_zero (by simpa using haP)
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP.isPrime, hPbot⟩
  obtain ⟨k, hk⟩ := key w
  rw [← coe_a, HeightOneSpectrum.valuation_of_algebraMap] at hk
  have hlt : w.intValuation a < 1 := (w.intValuation_lt_one_iff_mem a).mpr haP
  rw [hk, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  have hle2 : w.intValuation a ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    rw [hk, WithZero.exp_le_exp]
    push_cast
    omega
  have hdvd : P ^ 2 ∣ Ideal.span {a} := (w.intValuation_le_pow_iff_dvd a 2).mp hle2
  have hn : Ideal.absNorm P ^ 2 ∣ 25 := by
    have := map_dvd Ideal.absNorm hdvd
    rwa [map_pow, absNorm_a] at this
  have h1 : Ideal.absNorm P ≠ 1 := fun h => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h5 : Ideal.absNorm P = 5 := by
    have hd : Ideal.absNorm P ∣ 5 := by
      have : Ideal.absNorm P ^ 2 ∣ 5 ^ 2 := by simpa using hn
      exact (Nat.pow_dvd_pow_iff (by norm_num)).mp this
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with h | h
    · exact absurd h h1
    · exact h
  exact not_mem P h5 haP
