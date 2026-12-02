import OMAStatements.S_mo_127212
import Mathlib

open OMA.S_mo_127212 MvPolynomial
open scoped nonZeroDivisors

private theorem toFiber_surjective (p : ℕ) : Function.Surjective (toFiber p) :=
  MvPolynomial.map_surjective _ ZMod.intCast_surjective

private theorem toFiber_ker_le {p : ℕ} {P : Ideal ZXY} (hp : C (p : ℤ) ∈ P) :
    RingHom.ker (toFiber p) ≤ P := by
  intro f hf
  have hdvd : C (p : ℤ) ∣ f :=
    (MvPolynomial.C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
      (fun z => ZMod.intCast_zmod_eq_zero_iff_dvd z p) f).2 (RingHom.mem_ker.mp hf)
  exact P.mem_of_dvd hdvd hp

private theorem prime_constant {P : Ideal ZXY} [P.IsPrime]
    (h : P.comap C ≠ ⊥) : ∃ p : ℕ, p.Prime ∧ C (p : ℤ) ∈ P := by
  let D := P.comap C
  have hD : D.IsPrime := Ideal.comap_isPrime C P
  have hspan : Ideal.span {(Ideal.absNorm D : ℤ)} = D :=
    Int.ideal_span_absNorm_eq_self D
  have hn : (Ideal.absNorm D : ℤ) ≠ 0 := by
    intro hz
    apply h
    change D = ⊥
    rw [← hspan, hz, Ideal.span_singleton_zero]
  have hp : (Ideal.absNorm D).Prime := by
    rw [Nat.prime_iff_prime_int, ← Ideal.span_singleton_prime hn, hspan]
    exact hD
  exact ⟨Ideal.absNorm D, hp, Ideal.absNorm_mem D⟩

private theorem prime_generic (P : Ideal ZXY) (hP : P.IsPrime) (h : P.comap C = ⊥) :
    (P.map toGeneric).IsPrime ∧ (P.map toGeneric).comap toGeneric = P := by
  let M := (ℤ⁰).map (C (σ := Fin 2))
  let : Algebra ZXY (MvPolynomial (Fin 2) ℚ) := MvPolynomial.algebraMvPolynomial
  have : IsLocalization M (MvPolynomial (Fin 2) ℚ) := MvPolynomial.isLocalization _ _
  have hd : Disjoint (M : Set ZXY) (P : Set ZXY) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨a, ha, rfl⟩ haP
    have haD : a ∈ P.comap C := haP
    rw [h, Ideal.mem_bot] at haD
    exact (mem_nonZeroDivisors_iff_ne_zero.mp ha) haD
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint M _ P hP hd,
    IsLocalization.under_map_of_isPrime_disjoint M _ hP hd⟩

private theorem maximal_comap_ne_bot {I P : Ideal ZXY} [Module.Finite ℤ (ZXY ⧸ I)]
    (hIP : I ≤ P) [P.IsMaximal] : P.comap C ≠ ⊥ := by
  have : Module.Finite ℤ (ZXY ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ ℤ hIP).toLinearMap
      (Ideal.Quotient.factor_surjective hIP)
  let : Field (ZXY ⧸ P) := Ideal.Quotient.field P
  have hm := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ (ZXY ⧸ P)
  have heq : RingHom.ker (algebraMap ℤ (ZXY ⧸ P)) = P.comap C := by
    ext z
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply ℤ ZXY (ZXY ⧸ P),
      MvPolynomial.algebraMap_eq]
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [heq] at hm
  exact Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField

theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  constructor
  · intro P
    constructor
    · intro hP
      by_cases h : P.comap C = ⊥
      · exact Or.inl ⟨P.map toGeneric, prime_generic P hP h⟩
      · obtain ⟨p, hp, hpP⟩ := prime_constant h
        have hk := toFiber_ker_le hpP
        refine Or.inr ⟨p, hp, P.map (toFiber p), ?_, ?_⟩
        · exact Ideal.map_isPrime_of_surjective (toFiber_surjective p) hk
        · rw [Ideal.comap_map_of_surjective _ (toFiber_surjective p),
            ← RingHom.ker_eq_comap_bot, sup_of_le_left hk]
    · rintro (⟨J, hJ, rfl⟩ | ⟨p, hp, J, hJ, rfl⟩)
      · exact Ideal.comap_isPrime toGeneric J
      · exact Ideal.comap_isPrime (toFiber p) J
  · intro I _ P
    constructor
    · rintro ⟨hIP, hP⟩
      obtain ⟨p, hp, hpP⟩ := prime_constant (maximal_comap_ne_bot hIP)
      have hk := toFiber_ker_le hpP
      refine ⟨p, hp, P.map (toFiber p),
        Ideal.IsMaximal.map_of_surjective_of_ker_le (toFiber_surjective p) hk,
        Ideal.map_mono hIP, ?_⟩
      rw [Ideal.comap_map_of_surjective _ (toFiber_surjective p),
        ← RingHom.ker_eq_comap_bot, sup_of_le_left hk]
    · rintro ⟨p, hp, J, hJ, hIJ, rfl⟩
      exact ⟨Ideal.map_le_iff_le_comap.mp hIJ,
        Ideal.comap_isMaximal_of_surjective (toFiber p) (toFiber_surjective p)⟩
