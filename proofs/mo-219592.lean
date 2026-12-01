import OMAStatements.S_mo_219592
import Mathlib

open scoped NumberField
open NumberField Ideal Polynomial

private theorem ramificationIdx_le_finrank {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (P : Ideal (𝓞 K)) [P.IsPrime]
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver P] :
    Q.ramificationIdx (𝓞 K) ≤ Module.finrank K L := by
  classical
  let q : P.primesOver (𝓞 L) := ⟨Q, inferInstance, inferInstance⟩
  let : Fintype (P.primesOver (𝓞 L)) := (Algebra.QuasiFinite.finite_primesOver P).fintype
  have hterm : Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) ≤
      ∑ r : P.primesOver (𝓞 L), r.1.ramificationIdx (𝓞 K) * r.1.inertiaDeg (𝓞 K) :=
    Finset.single_le_sum
      (f := fun r : P.primesOver (𝓞 L) => r.1.ramificationIdx (𝓞 K) * r.1.inertiaDeg (𝓞 K))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
  rw [sum_ramification_inertia_eq_finrank, ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L] at hterm
  exact (Nat.le_mul_of_pos_right _ (Q.inertiaDeg_pos (𝓞 K))).trans hterm

theorem OMA.solution : type_of% @OMA.S_mo_219592.main := by
  intro p hp K _ _ P hP hPover he
  let L := CyclotomicField (p ^ 2) K
  change IsGalois K L ∧ (∀ a b : L ≃ₐ[K] L, a * b = b * a) ∧
    ∀ Q : Ideal (𝓞 L), Q.IsPrime → Q.comap (algebraMap (𝓞 K) (𝓞 L)) = P →
      Q.ramificationIdx (𝓞 K) = p * (p - 1)
  refine ⟨IsCyclotomicExtension.isGalois {p ^ 2} K L,
    isMulCommutative_iff.mp (IsCyclotomicExtension.isMulCommutative {p ^ 2} K L), ?_⟩
  intro Q hQ hQover
  let : Q.LiesOver P := (liesOver_iff Q P).2 hQover.symm
  let : P.LiesOver (span ({(p : ℤ)} : Set ℤ)) := (liesOver_iff P _).2 hPover.symm
  let : Fact p.Prime := ⟨hp⟩
  have hn : 0 < p ^ 2 := pow_pos hp.pos _
  let : NeZero (p ^ 2) := ⟨hn.ne'⟩
  let ζ := IsCyclotomicExtension.zeta (p ^ 2) K L
  have hζ : IsPrimitiveRoot ζ (p ^ 2) := IsCyclotomicExtension.zeta_spec _ _ _
  apply le_antisymm
  · -- The minimal polynomial of the primitive root divides the cyclotomic polynomial.
    have hroot : aeval ζ (cyclotomic (p ^ 2) K) = 0 := by
      rw [aeval_def, ← eval_map, map_cyclotomic]
      exact hζ.isRoot_cyclotomic hn
    have hdeg := natDegree_le_of_dvd (minpoly.dvd K ζ hroot) (cyclotomic_ne_zero _ _)
    rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp 1, pow_one] at hdeg
    rw [← hζ.powerBasis_dim K, ← (hζ.powerBasis K).finrank] at hdeg
    exact (ramificationIdx_le_finrank P Q).trans hdeg
  · -- The rational cyclotomic subfield is totally ramified at p.
    let E := IntermediateField.adjoin ℚ ({ζ} : Set L)
    let : IsCyclotomicExtension {p ^ (1 + 1)} ℚ E :=
      hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    let R := Q.under (𝓞 E)
    let : R.IsPrime := Ideal.IsPrime.under _ Q
    let : Q.LiesOver R := ⟨rfl⟩
    let : Q.LiesOver (span ({(p : ℤ)} : Set ℤ)) := LiesOver.trans Q P _
    let : R.LiesOver (span ({(p : ℤ)} : Set ℤ)) := LiesOver.tower_bot Q R _
    have hR := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime_pow p 1 E R
    have hle := Ideal.ramificationIdx_below_le (R := ℤ) R Q
    rw [Ideal.ramificationIdx_tower (R := ℤ) P Q, he, one_mul] at hle
    simpa only [hR, pow_one] using hle
