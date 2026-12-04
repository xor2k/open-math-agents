import OMAStatements.S_mo_433948
open OMA.S_mo_433948
open Polynomial
noncomputable def omaPoly (n : ℕ) : Polynomial (MvPolynomial (Fin n) ℂ) :=
  ∏ j : Fin n, (X - C (MvPolynomial.X j))
lemma omaPoly_map {n : ℕ} (G : SimpleGraph (Fin n)) (σ : G ≃g G) :
    (omaPoly n).map (MvPolynomial.rename (R := ℂ) σ).toRingHom = omaPoly n := by
  classical
  unfold omaPoly
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
  exact Equiv.prod_comp σ.toEquiv (fun j => X - C (MvPolynomial.X j))
lemma omaPoly_eval {n : ℕ} (i : Fin n) :
    (omaPoly n).eval (MvPolynomial.X i) = 0 := by
  classical
  unfold omaPoly
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp
lemma omaPoly_monic (n : ℕ) : (omaPoly n).Monic := by
  classical
  unfold omaPoly
  exact Polynomial.monic_prod_of_monic _ _ (fun j hj => Polynomial.monic_X_sub_C _)
noncomputable def omaLift {A : Type} [CommRing A] (S : Subring A) (p : Polynomial A)
    (h : ∀ k, p.coeff k ∈ S) : Polynomial S :=
  ∑ k ∈ p.support, monomial k (⟨p.coeff k, h k⟩ : S)
lemma omaLift_map {A : Type} [CommRing A] (S : Subring A) (p : Polynomial A)
    (h : ∀ k, p.coeff k ∈ S) : (omaLift S p h).map S.subtype = p := by
  classical
  simp only [omaLift, Polynomial.map_sum, Polynomial.map_monomial, Subring.subtype_apply]
  exact Polynomial.sum_monomial_eq p
lemma omaPoly_coeff_mem {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    (omaPoly n).coeff k ∈ invariantSubalgebra G := by
  intro σ
  have hh := congrArg (fun p : Polynomial (MvPolynomial (Fin n) ℂ) => p.coeff k)
    (omaPoly_map G σ)
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using hh

lemma omaFiniteOfCoeffs {n : ℕ} (S : Subalgebra ℂ (MvPolynomial (Fin n) ℂ))
    (h : ∀ k, (omaPoly n).coeff k ∈ S) :
    Module.Finite S (MvPolynomial (Fin n) ℂ) := by
  letI : Algebra.FiniteType S (MvPolynomial (Fin n) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (MvPolynomial (Fin n) ℂ)
  have hx (i : Fin n) : IsIntegral S (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) := by
    let p : Polynomial S := omaLift S.toSubring (omaPoly n) h
    have hp : p.map (algebraMap S (MvPolynomial (Fin n) ℂ)) = omaPoly n :=
      omaLift_map S.toSubring (omaPoly n) h
    refine ⟨p, ?_, ?_⟩
    · apply (Function.Injective.monic_map_iff (f := algebraMap S (MvPolynomial (Fin n) ℂ))
        Subtype.val_injective).mpr
      rw [hp]
      exact omaPoly_monic n
    · change Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) p = 0
      rw [← Polynomial.eval_map_algebraMap, hp]
      exact omaPoly_eval i
  letI : Algebra.IsIntegral S (MvPolynomial (Fin n) ℂ) := by
    constructor
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      change IsIntegral S (algebraMap S (MvPolynomial (Fin n) ℂ)
        (⟨MvPolynomial.C a, S.algebraMap_mem a⟩ : S))
      exact isIntegral_algebraMap
    | add p q hp hq => exact hp.add hq
    | mul_X p i hp => exact hp.mul (hx i)
  exact Algebra.IsIntegral.finite

lemma omaInvariantFG {n : ℕ} (G : SimpleGraph (Fin n)) :
    (invariantSubalgebra G).FG := by
  classical
  let T := invariantSubalgebra G
  let F := (omaPoly n).support.image (omaPoly n).coeff
  let S := Algebra.adjoin ℂ (F : Set (MvPolynomial (Fin n) ℂ))
  have hST : S ≤ T := by
    apply Algebra.adjoin_le
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    exact omaPoly_coeff_mem G k
  have hs : ∀ k, (omaPoly n).coeff k ∈ S := by
    intro k
    by_cases hk : k ∈ (omaPoly n).support
    · exact Algebra.subset_adjoin (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    · rw [Polynomial.notMem_support_iff.mp hk]
      exact S.zero_mem
  have hfg : S.FG := ⟨F, rfl⟩
  letI hCS : Algebra.FiniteType ℂ S := (Subalgebra.fg_iff_finiteType S).mp hfg
  letI : IsNoetherianRing S := isNoetherianRing_of_fg hfg
  letI : Module.Finite S (MvPolynomial (Fin n) ℂ) := omaFiniteOfCoeffs S hs
  letI : Algebra S T := (Subalgebra.inclusion hST).toAlgebra
  letI : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : Module.Finite S T := by
    apply Module.Finite.of_injective (f := ({
      toFun := fun x => x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } : T →ₗ[S] MvPolynomial (Fin n) ℂ))
    exact Subtype.val_injective
  letI hST' : Algebra.FiniteType S T := by infer_instance
  letI hCT : Algebra.FiniteType ℂ T := Algebra.FiniteType.trans hCS hST'
  exact (Subalgebra.fg_iff_finiteType T).mpr hCT

theorem OMA.solution : type_of% @OMA.S_mo_433948.main := by
  classical
  intro n
  choose S hS using fun G : SimpleGraph (Fin n) => omaInvariantFG G
  let B := Finset.univ.sup (fun G : SimpleGraph (Fin n) => (S G).sup MvPolynomial.totalDegree)
  refine ⟨B, fun G => ⟨S G, ?_, hS G⟩⟩
  intro p hp
  constructor
  · rw [← hS G]
    exact Algebra.subset_adjoin hp
  · exact (Finset.le_sup (f := MvPolynomial.totalDegree) hp).trans
      (Finset.le_sup (f := fun H : SimpleGraph (Fin n) =>
        (S H).sup MvPolynomial.totalDegree) (Finset.mem_univ G))
