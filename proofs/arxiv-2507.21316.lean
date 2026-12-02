import OMAStatements.S_arxiv_2507_21316

open OMA.S_arxiv_2507_21316
open scoped Quaternion

namespace OMA.Proof_arxiv_2507_21316

noncomputable section

private abbrev g (i : Fin 3) (j : Fin 4) : G := ⟨i, j⟩

private abbrev QZ := ℍ[ℤ, -1, -1, -1]
private abbrev QF := ℍ[F, -1, -1, -1]

private instance : DecidableEq QZ := fun x y =>
  decidable_of_iff (QuaternionAlgebra.equivProd (-1 : ℤ) (-1) (-1) x =
    QuaternionAlgebra.equivProd (-1 : ℤ) (-1) (-1) y)
    (QuaternionAlgebra.equivProd (-1 : ℤ) (-1) (-1)).injective.eq_iff

/-- The generators map to the quaternion units satisfying
`i * i = -1 - i`, `j * j = -1`, and `j * i = (-1 - i) * j`. -/
private def quaternionRep : G →* QZ where
  toFun x := (⟨0, 1, 0, 0⟩ : QZ) ^ x.fst.val * (⟨0, 0, 1, 0⟩ : QZ) ^ x.snd.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private def quaternionRed : QZ →+* QF where
  toFun q := ⟨q.re, q.imI, q.imJ, q.imK⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by rintro ⟨a, b, c, d⟩ ⟨e, f, h, i⟩; ext <;> simp
  map_mul' := by
    rintro ⟨a, b, c, d⟩ ⟨e, f, h, i⟩
    ext <;> simp [sub_eq_add_neg, CharTwo.neg_eq]

private def evalZ : MonoidAlgebra ℤ G →ₐ[ℤ] QZ :=
  MonoidAlgebra.lift ℤ QZ G quaternionRep

private def evalF : A →ₐ[F] QF :=
  MonoidAlgebra.lift F QF G (quaternionRed.toMonoidHom.comp quaternionRep)

private theorem eval_red (a : MonoidAlgebra ℤ G) :
    evalF (red a) = quaternionRed (evalZ a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x z =>
    simp [red, evalZ, evalF, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.lift_single,
      Int.cast_smul_eq_zsmul]

/-- A scalar multiple of an idempotent has zero first imaginary coordinate
in this definite quaternion algebra. -/
private theorem imI_eq_zero {q : QZ} {k : ℤ} (h : q * q = k • q) : q.imI = 0 := by
  obtain ⟨a, b, c, d⟩ := q
  have hi := congrArg QuaternionAlgebra.imI h
  have hr := congrArg QuaternionAlgebra.re h
  change a * b + b * a + (-1) * b * b - (-1) * c * d + (-1) * d * c = k * b at hi
  change a * a + (-1) * b * b + (-1) * c * c + (-1) * (-1) * c * d -
    (-1) * (-1) * d * d = k * a at hr
  change b = 0
  have hp : (2 * a - b - k) * b = 0 := by linear_combination hi
  by_contra hb
  have ht := (mul_eq_zero.mp hp).resolve_right hb
  have htrace : k = 2 * a - b := by omega
  rw [htrace] at hr
  have hpos : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg (2 * c - d), sq_nonneg d]

private abbrev delta (i : Fin 3) (j : Fin 4) : A := MonoidAlgebra.single (g i j) 1

/-- The idempotent `1 + r + s + r²s + rs² + r²s²` in characteristic two. -/
private def y : A :=
  delta 0 0 + delta 1 0 + delta 0 1 + delta 2 1 + delta 1 2 + delta 2 2

private theorem y_idempotent : y * y = y := by
  apply MonoidAlgebra.ext
  ext ⟨i, j⟩
  simp only [y, add_mul, mul_add, MonoidAlgebra.single_mul_single, mul_one,
    MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem y_imI : (evalF y).imI = 1 := by
  simp only [y, map_add, evalF, MonoidAlgebra.lift_single, one_smul,
    MonoidHom.comp_apply]
  decide +kernel

private theorem idempotents_do_not_all_lift : ¬ allIdempotentsLift := by
  intro hlift
  obtain ⟨a, k, _, ha, hred⟩ := hlift y y_idempotent
  have he : evalZ a * evalZ a = k • evalZ a := by
    simpa only [map_mul, map_zsmul] using congrArg evalZ ha
  have hz := congrArg QuaternionAlgebra.imI (eval_red a)
  change (evalF (red a)).imI = ((evalZ a).imI : F) at hz
  rw [hred, y_imI, imI_eq_zero he, Int.cast_zero] at hz
  exact one_ne_zero hz

open Polynomial in
private def cyclotomic : F[X] := X ^ 2 + (X + C 1)

open Polynomial in
private theorem cyclotomic_degree : cyclotomic.natDegree = 2 := by
  rw [cyclotomic, natDegree_add_eq_left_of_natDegree_lt, natDegree_pow, natDegree_X, mul_one]
  rw [natDegree_X_add_C, natDegree_pow, natDegree_X, mul_one]
  decide

open Polynomial in
private theorem cyclotomic_irreducible : Irreducible cyclotomic := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cyclotomic_degree]
    decide
  · intro x
    simp only [IsRoot, cyclotomic, eval_add, eval_pow, eval_X, eval_C]
    fin_cases x <;> decide

/-- On the range of `T - 1`, the equation `T ^ 3 = 1` makes `T`
act as the generator of the quadratic extension of `F`. -/
private theorem two_dvd_finrank_range {V : Type} [AddCommGroup V] [Module F V]
    (T : Module.End F V) (hT : T ^ 3 = 1) :
    2 ∣ Module.finrank F ↥(T - 1).range := by
  let W : Submodule F V := (T - 1).range
  let U : Module.End F W := T.restrict (by
    rintro _ ⟨v, rfl⟩
    exact ⟨T v, by simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]⟩)
  have hU : Polynomial.aeval U cyclotomic = 0 := by
    simp only [cyclotomic, map_add, map_pow, Polynomial.aeval_X,
      map_one]
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    change (↑(T ^ 2 + (T + 1) : Module.End F V) : V → V) (w : V) = 0
    obtain ⟨v, hv⟩ := w.property
    rw [← hv, ← Module.End.mul_apply]
    have hprod : (T ^ 2 + (T + 1)) * (T - 1) = 0 := calc
      _ = T ^ 3 - 1 := by noncomm_ring
      _ = 0 := by rw [hT, sub_self]
    rw [hprod]
    rfl
  let K := AdjoinRoot cyclotomic
  let : Fact (Irreducible cyclotomic) := ⟨cyclotomic_irreducible⟩
  let φ : K →ₐ[F] Module.End F W :=
    Ideal.Quotient.liftₐ (Ideal.span {cyclotomic}) (Polynomial.aeval U) (by
      intro p hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul, hU, zero_mul])
  let : Module K W := Module.compHom W φ.toRingHom
  let : IsScalarTower F K W := IsScalarTower.of_algebraMap_smul fun x w => by
    change φ (algebraMap F K x) w = x • w
    rw [AlgHom.commutes]
    rfl
  have hd : Module.finrank F K = 2 :=
    finrank_quotient_span_eq_natDegree.trans cyclotomic_degree
  refine ⟨Module.finrank K W, ?_⟩
  calc
    Module.finrank F W = Module.finrank F K * Module.finrank K W :=
      (Module.finrank_mul_finrank F K W).symm
    _ = 2 * Module.finrank K W := congrArg (· * Module.finrank K W) hd

private def integralRep : G →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun x := (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℤ) ^ x.fst.val *
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) ^ x.snd.val
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

private theorem fixed_generator_mem : ((1, 0) : ℕ × ℕ) ∈ positiveImage := by
  apply AddSubmonoid.subset_closure
  refine ⟨1, 1, ?_⟩
  change species (Matrix.toLin' ((1 : Matrix (Fin 1) (Fin 1) ℤ).map
    (Int.castRingHom F))) = (1, 0)
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.toLin'_one]
  change species (1 : Module.End F (Fin 1 → F)) = (1, 0)
  have hzero : (1 - 1 : Module.End F (Fin 1 → F)) = 0 := sub_self _
  unfold species
  rw [hzero, LinearMap.ker_zero, LinearMap.range_zero, finrank_top, finrank_bot,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem nontrivial_generator_mem : ((0, 2) : ℕ × ℕ) ∈ positiveImage := by
  apply AddSubmonoid.subset_closure
  refine ⟨2, integralRep, ?_⟩
  let D := Matrix.toLin' ((integralRep r).map (Int.castRingHom F)) - 1
  have hD : D.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    change ∀ v : Fin 2 → F, D v = 0 → v = 0
    decide +kernel
  have hdim := D.finrank_range_add_finrank_ker
  change (Module.finrank F ↥D.ker, Module.finrank F ↥D.range) = (0, 2)
  rw [hD, finrank_bot] at hdim ⊢
  simp_all

private theorem projective_class_condition_holds : projectiveClassCondition := by
  intro n ρ _
  have hr : r ^ 3 = 1 := by decide +kernel
  have hρ : ρ r ^ 3 = 1 := by rw [← map_pow, hr, map_one]
  let T := ρ r
  let u := Module.finrank F ↥(T - 1).ker
  obtain ⟨m, hm⟩ := two_dvd_finrank_range T hρ
  have hadd := positiveImage.add_mem (positiveImage.nsmul_mem fixed_generator_mem u)
    (positiveImage.nsmul_mem nontrivial_generator_mem m)
  change (u, Module.finrank F ↥(T - 1).range) ∈ positiveImage
  rw [hm]
  change (u • (1 : ℕ) + m • (0 : ℕ), u • (0 : ℕ) + m • (2 : ℕ)) ∈ positiveImage at hadd
  simpa [nsmul_eq_mul, Nat.mul_comm] using hadd

end

end OMA.Proof_arxiv_2507_21316

open OMA.Proof_arxiv_2507_21316 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_21316.main) := by
  intro h
  exact idempotents_do_not_all_lift (h.mpr projective_class_condition_holds)
