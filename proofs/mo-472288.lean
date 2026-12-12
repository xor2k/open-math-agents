import OMAStatements.S_mo_472288
import Mathlib

open OMA.S_mo_472288
open scoped BigOperators

namespace GalAscentProof

private theorem hom_ext {L : Type} [CommRing L] {A B : LAlg L}
    {f g : LAlgHom A B} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

private def comp {L : Type} [CommRing L] {A B C : LAlg L}
    (f : LAlgHom A B) (g : LAlgHom B C) : LAlgHom A C :=
  ⟨g.toFun ∘ f.toFun, (congrArg g.toFun f.map_one).trans g.map_one,
    fun a b => (congrArg g.toFun (f.map_mul a b)).trans (g.map_mul _ _),
    (congrArg g.toFun f.map_zero).trans g.map_zero,
    fun a b => (congrArg g.toFun (f.map_add a b)).trans (g.map_add _ _),
    fun l => (congrArg g.toFun (f.commutes l)).trans (g.commutes l)⟩

private theorem map_comp' {L : Type} [CommRing L] (Y : LFunctor L) {A B C : LAlg L}
    (f : LAlgHom A B) (g : LAlgHom B C) (x : Y.obj A) :
    Y.map (comp f g) x = Y.map g (Y.map f x) := Y.map_comp f g x

private theorem map_id' {L : Type} [CommRing L] (Y : LFunctor L) {A : LAlg L}
    (f : LAlgHom A A) (h : f.toFun = id) (x : Y.obj A) : Y.map f x = x := by
  have hf : f = ⟨id, rfl, fun _ _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl⟩ :=
    hom_ext h
  rw [hf]
  exact Y.map_id A x

section Functors
variable {K L G : Type} [CommRing K] [CommRing L] [Algebra K L] [Group G]

private def twistedMap (gal : GaloisAction K L G) {A B : LAlg L}
    (σ : G) (f : LAlgHom A B) : LAlgHom (twistLAlg gal σ A) (twistLAlg gal σ B) :=
  ⟨f.toFun, f.map_one, f.map_mul, f.map_zero, f.map_add, fun l => f.commutes (gal.act σ l)⟩

private theorem fixedPoints (gal : GaloisAction K L G) (Y : LFunctor L)
    (R : SemilinearGAlg gal) :
    Nonempty ({ x : GalProd gal Y R.alg // ∀ τ : G, galProdDiagAct gal Y R τ x = x } ≃
        Y.obj R.alg) := by
  let lift (y : Y.obj R.alg) : GalProd gal Y R.alg := fun σ => Y.map (R.gmap σ) y
  have hlift (y : Y.obj R.alg) (τ : G) : galProdDiagAct gal Y R τ (lift y) = lift y := by
    funext σ
    change Y.map (twistInvMulHom gal τ σ R.alg)
      (Y.map (twistedMap gal (τ⁻¹ * σ) (R.gmap τ)) (Y.map (R.gmap (τ⁻¹ * σ)) y)) =
      Y.map (R.gmap σ) y
    rw [← map_comp', ← map_comp']
    congr 2
    exact hom_ext (funext fun z => by
      change (R.gmap τ).toFun ((R.gmap (τ⁻¹ * σ)).toFun z) = (R.gmap σ).toFun z
      rw [← R.gmap_mul, mul_inv_cancel_left])
  refine ⟨⟨fun x => Y.map (twistOneHom gal R.alg) (x.val 1),
    fun y => ⟨lift y, hlift y⟩, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    funext σ
    have h := congrFun (x.property σ) σ
    change Y.map (twistInvMulHom gal σ σ R.alg)
      (Y.map (twistedMap gal (σ⁻¹ * σ) (R.gmap σ)) (x.val (σ⁻¹ * σ))) = x.val σ at h
    rw [← map_comp'] at h
    have aux (s : G) (e : s = 1)
        (f : LAlgHom (twistLAlg gal s R.alg) (twistLAlg gal σ R.alg))
        (hf : f.toFun = (R.gmap σ).toFun) :
        Y.map f (x.val s) =
          Y.map (R.gmap σ) (Y.map (twistOneHom gal R.alg) (x.val 1)) := by
      subst s
      rw [← map_comp', hom_ext (g := comp (twistOneHom gal R.alg) (R.gmap σ)) hf]
    exact (aux _ (inv_mul_cancel σ) _ rfl).symm.trans h
  · intro y
    change Y.map (twistOneHom gal R.alg) (Y.map (R.gmap 1) y) = y
    rw [← map_comp']
    apply map_id'
    exact funext R.gmap_one

private theorem twist_one_eq (gal : GaloisAction K L G) (T : LAlg L) :
    twistLAlg gal 1 T = T := by
  cases T with
  | mk A r f =>
    have h : f.comp (gal.act 1).toRingEquiv.toRingHom = f :=
      RingHom.ext (fun l => congrArg f (gal.act_one l))
    exact congrArg (LAlg.mk A r) h

private theorem map_family {L : Type} [CommRing L] (Y₁ Y₂ : LFunctor L)
    (g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T) {A B : LAlg L}
    (e : A = B) (f : LAlgHom A B) (hf : HEq f.toFun (@id A.carrier)) (x : Y₁.obj A) :
    Y₂.map f (g A x) = g B (Y₁.map f x) := by
  subst B
  rw [map_id' Y₂ f (eq_of_heq hf), map_id' Y₁ f (eq_of_heq hf)]

private theorem twist_mul_eq (gal : GaloisAction K L G) (τ s : G) (T : LAlg L) :
    twistLAlg gal s (twistLAlg gal τ T) = twistLAlg gal (τ * s) T := by
  cases T with
  | mk A r f =>
    apply congrArg (LAlg.mk A r)
    exact RingHom.ext (fun l => congrArg f (gal.act_mul τ s l).symm)

private theorem map_transport {L : Type} [CommRing L] (Y : LFunctor L) {A B : LAlg L}
    (e : A = B) (f : LAlgHom A B) (hf : HEq f.toFun (@id A.carrier)) (x : Y.obj A) :
    Y.map f x = cast (congrArg Y.obj e) x := by
  subst B
  exact map_id' Y f (eq_of_heq hf) x

private theorem shift_surj (gal : GaloisAction K L G) (Y : LFunctor L) (τ : G)
    (T : LAlg L) : Function.Surjective (galProdShift gal Y τ T) := by
  intro x
  refine ⟨fun s => cast (congrArg Y.obj (twist_mul_eq gal τ s T).symm) (x (τ * s)), ?_⟩
  funext σ
  have aux (s : G) (h : τ * s = σ)
      (f : LAlgHom (twistLAlg gal s (twistLAlg gal τ T)) (twistLAlg gal σ T))
      (hf : HEq f.toFun (@id T.carrier)) :
      Y.map f (cast (congrArg Y.obj (twist_mul_eq gal τ s T).symm) (x (τ * s))) = x σ := by
    subst σ
    rw [map_transport Y (twist_mul_eq gal τ s T) f hf]
    simp
  exact aux _ (mul_inv_cancel_left τ σ) _ HEq.rfl

private theorem morphisms (gal : GaloisAction K L G) (Y₁ Y₂ : LFunctor L)
    (F : ∀ T : LAlg L, GalProd gal Y₁ T → GalProd gal Y₂ T)
    (hF : IsGalEquivMor gal Y₁ Y₂ F) :
    ((∃ g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T, F = diagMor gal Y₁ Y₂ g) ↔
      ∃ g : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T,
        ∀ (T : LAlg L) (x : GalProd gal Y₁ T),
          Y₂.map (twistOneHom gal T) (F T x 1) =
            g T (Y₁.map (twistOneHom gal T) (x 1))) ∧
    ((∀ T : LAlg L, Nonempty (Y₁.obj T)) →
      ∀ (g₁ g₂ : ∀ T : LAlg L, Y₁.obj T → Y₂.obj T),
        diagMor gal Y₁ Y₂ g₁ = diagMor gal Y₁ Y₂ g₂ → g₁ = g₂) := by
  classical
  constructor
  · constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, fun T x =>
        map_family Y₁ Y₂ g (twist_one_eq gal T) (twistOneHom gal T) HEq.rfl (x 1)⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      funext T x σ
      obtain ⟨z, rfl⟩ := shift_surj gal Y₁ σ T x
      rw [hF]
      let S := twistLAlg gal σ T
      have aux (s : G) (e : s = 1) (f : LAlgHom (twistLAlg gal s S) S)
          (hf : HEq f.toFun (@id S.carrier)) :
          Y₂.map f (F S z s) = g S (Y₁.map f (z s)) := by
        subst s
        rw [show f = twistOneHom gal S from hom_ext (eq_of_heq hf)]
        exact hg S z
      exact aux _ (inv_mul_cancel σ) _ HEq.rfl
  · intro hn g₁ g₂ h
    funext T y
    let x : GalProd gal Y₁ T := fun s => Classical.choice (hn (twistLAlg gal s T))
    let S := twistLAlg gal 1 T
    have e : S = T := twist_one_eq gal T
    let z : GalProd gal Y₁ T := Function.update x 1 (cast (congrArg Y₁.obj e.symm) y)
    have hz : z 1 = cast (congrArg Y₁.obj e.symm) y := Function.update_self _ _ _
    have h' : g₁ S (z 1) = g₂ S (z 1) :=
      congrFun (congrFun (congrFun h T) z) 1
    rw [hz] at h'
    have aux (U : LAlg L) (e' : U = T)
        (hu : g₁ U (cast (congrArg Y₁.obj e'.symm) y) =
          g₂ U (cast (congrArg Y₁.obj e'.symm) y)) : g₁ T y = g₂ T y := by
      subst U
      exact hu
    exact aux S e h'

end Functors
section Polynomials

open MvPolynomial

private theorem pderiv_C_mul {R I : Type} [CommRing R] (i : I) (a : R)
    (p : MvPolynomial I R) : pderiv i (C a * p) = C a * pderiv i p := by
  rw [Derivation.leibniz]
  simp [smul_eq_mul]

private theorem chain {R I J : Type} [CommRing R] [Fintype I]
    (v : I → MvPolynomial J R) (j : J) (p : MvPolynomial I R) :
    pderiv j (aeval v p) = ∑ i, pderiv j (v i) * aeval v (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, hp,
      pderiv_X, Pi.single_apply, apply_ite, map_zero, mul_add, mul_one, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.mul_sum]
    congr 1
    · exact mul_comm _ _
    · exact Finset.sum_congr rfl (fun k _ => mul_left_comm _ _ _)

private noncomputable def lin {R I J : Type} [CommRing R] [Fintype J]
    (A : Matrix I J R) (i : I) : MvPolynomial J R :=
  ∑ j, C (A i j) * X j

private theorem pderiv_lin {R I J : Type} [CommRing R] [Fintype J] [DecidableEq J]
    (A : Matrix I J R) (i : I) (j : J) :
    pderiv j (lin A i) = C (A i j) := by
  simp [lin, map_sum, pderiv_X, Pi.single_apply, mul_ite]

private theorem lin_one {R I : Type} [CommRing R] [Fintype I] [DecidableEq I] :
    lin (1 : Matrix I I R) = X := by
  funext i
  simp [lin, Matrix.one_apply, apply_ite, ite_mul]

private theorem lin_comp {R I J S : Type} [CommRing R] [Fintype J] [Fintype S]
    (A : Matrix I J R) (B : Matrix J S R) :
    (aeval (lin B)).comp (aeval (lin A)) = aeval (lin (A * B)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, aeval_X, lin, map_sum, map_mul, aeval_C, Matrix.mul_apply]
  simp only [Finset.mul_sum, ← mul_assoc, ← map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [MvPolynomial.algebraMap_eq, map_mul]

private theorem support_of_pderiv {R I : Type} [Field R] [CharZero R] (p : MvPolynomial I R)
    (i : I) (h : pderiv i p = 0) : i ∉ p.vars := by
  classical
  intro hi
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  have hn := Finsupp.mem_support_iff.mp hmi
  let n := m - Finsupp.single i 1
  have he : n + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [n]
      omega
    · simp [n, Finsupp.single_eq_of_ne hj]
  have hc := congrArg (coeff n) h
  rw [coeff_pderiv, he, coeff_zero] at hc
  exact (mem_support_iff.mp hm) ((mul_eq_zero.mp hc).resolve_right (by
    exact_mod_cast (Nat.succ_ne_zero (n i))))

private noncomputable def insertPoly {R I : Type} [CommRing R] (i : I) :
    Polynomial R →ₐ[R] MvPolynomial I R := Polynomial.aeval (X i)

private theorem insert_injective {R I : Type} [CommRing R] (i : I) :
    Function.Injective (insertPoly (R := R) i) := by
  let evalAll : MvPolynomial I R →ₐ[R] Polynomial R := aeval (fun _ => Polynomial.X)
  have he : evalAll.comp (insertPoly i) = AlgHom.id R (Polynomial R) := by
    apply Polynomial.algHom_ext
    simp [evalAll, insertPoly]
  exact Function.LeftInverse.injective (g := evalAll) (fun p => AlgHom.congr_fun he p)

private theorem insert_pderiv {R I : Type} [CommRing R] (i j : I)
    (h : i ≠ j) (q : Polynomial R) : pderiv j (insertPoly i q) = 0 := by
  change pderiv j (Polynomial.aeval (X i) q) = 0
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp [Derivation.leibniz_pow, pderiv_X_of_ne h]

private theorem exists_insertPoly {R I : Type} [Field R] [CharZero R]
    (i : I) (H : MvPolynomial I R) (h : ∀ j, j ≠ i → pderiv j H = 0) :
    ∃ Q, H = insertPoly i Q := by
  classical
  let f : Unit → I := fun _ => i
  obtain ⟨p, hp⟩ := exists_rename_eq_of_vars_subset_range H f
    (fun _ _ _ => Subsingleton.elim _ _) (by
      intro j hj
      have e : j = i := by
        by_contra hn
        exact support_of_pderiv H j (h j hn) hj
      exact ⟨(), e.symm⟩)
  refine ⟨aeval (fun _ : Unit => Polynomial.X) p, ?_⟩
  have he : (insertPoly (R := R) i).comp (aeval (fun _ : Unit => Polynomial.X)) = rename f := by
    apply MvPolynomial.algHom_ext
    intro u
    simp [insertPoly, f]
  rw [← hp]
  exact (AlgHom.congr_fun he p).symm

end Polynomials
section Coordinates
open MvPolynomial
variable {K L G : Type} {d : ℕ} [Field K] [Field L] [Algebra K L] [Group G]
  [Fintype G] [DecidableEq G]

private theorem coordinateCriteria [CharZero L] (B : FiniteGaloisBasis K L G d)
    (F : MvPolynomial (Fin d) L) :
    ((∃! Q : Polynomial L, F = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q) ↔
      (∃ D, ∀ j, pderiv j F = C (B.β j) * D)) ∧
    ((∃ D, ∀ j, pderiv j F = C (B.β j) * D) ↔
      (∃ H, galoisCoordMap B.gal B.β H = F ∧ ∀ σ : G, σ ≠ 1 → pderiv σ H = 0)) := by
  classical
  let e := B.idxEquiv
  let A : Matrix G (Fin d) L := Matrix.of (fun σ j => B.gal.act σ (B.β j))
  let M : Matrix G G L := A.submatrix id e
  let N : Matrix (Fin d) G L := M⁻¹.submatrix e.symm id
  have hM : IsUnit M.det := B.charMat_unit
  have hA : M.submatrix id e.symm = A := by
    ext i j
    simp [M, e]
  have hAN : A * N = 1 := by
    rw [← hA]
    change M.submatrix id e.symm * M⁻¹.submatrix e.symm id = _
    rw [← Matrix.submatrix_mul M M⁻¹ id e.symm id e.symm.bijective,
      Matrix.mul_nonsing_inv M hM]
    rfl
  have hNA : N * A = 1 := by
    rw [← hA]
    change M⁻¹.submatrix e.symm id * M.submatrix id e.symm = _
    rw [← Matrix.submatrix_mul M⁻¹ M e.symm id e.symm Function.bijective_id,
      Matrix.nonsing_inv_mul M hM]
    ext i j
    simp [Matrix.one_apply, Matrix.submatrix_apply, e.symm.injective.eq_iff]
  let φ : MvPolynomial G L →ₐ[L] MvPolynomial (Fin d) L := aeval (lin A)
  let ψ : MvPolynomial (Fin d) L →ₐ[L] MvPolynomial G L := aeval (lin N)
  have hψφ : ψ.comp φ = AlgHom.id L (MvPolynomial G L) := by
    change (aeval (lin N)).comp (aeval (lin A)) = _
    rw [lin_comp, hAN, lin_one, aeval_X_left]
  have hφψ : φ.comp ψ = AlgHom.id L (MvPolynomial (Fin d) L) := by
    change (aeval (lin A)).comp (aeval (lin N)) = _
    rw [lin_comp, hNA, lin_one, aeval_X_left]
  have hinj : Function.Injective φ :=
    Function.LeftInverse.injective (g := ψ) (fun p => AlgHom.congr_fun hψφ p)
  have hφ : φ = galoisCoordMap B.gal B.β := rfl
  have hβ (j : Fin d) : A 1 j = B.β j := B.gal.act_one _
  have hins : φ.comp (insertPoly (1 : G)) =
      Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) := by
    apply Polynomial.algHom_ext
    simp [insertPoly, φ]
    rfl
  let b := ∃ D, ∀ j, pderiv j F = C (B.β j) * D
  let z := ∃ H, galoisCoordMap B.gal B.β H = F ∧ ∀ σ : G, σ ≠ 1 → pderiv σ H = 0
  have hbz : b ↔ z := by
    constructor
    · rintro ⟨D, hD⟩
      refine ⟨ψ F, ?_, ?_⟩
      · rw [← hφ]
        exact AlgHom.congr_fun hφψ F
      · intro σ hσ
        have he : ∑ j : Fin d, N j σ * B.β j = 0 := by
          have hh := congrArg (fun T : Matrix G G L => T 1 σ) hAN
          simpa only [Matrix.mul_apply, Matrix.one_apply, if_neg (Ne.symm hσ), hβ, mul_comm] using hh
        change pderiv σ (aeval (lin N) F) = 0
        rw [chain]
        simp only [pderiv_lin, hD, map_mul]
        have hC (a : L) : aeval (lin N) (C a) = C a := by
          rw [aeval_C, MvPolynomial.algebraMap_eq]
        simp_rw [hC, ← mul_assoc, ← C.map_mul]
        rw [← Finset.sum_mul, ← map_sum C, he, map_zero, zero_mul]
    · rintro ⟨H, hH, hd⟩
      refine ⟨φ (pderiv 1 H), fun j => ?_⟩
      rw [← hH, ← hφ]
      change pderiv j (aeval (lin A) H) = _
      rw [chain, Finset.sum_eq_single (1 : G)]
      · rw [pderiv_lin, hβ]
      · intro σ _ hσ
        rw [hd σ hσ, map_zero, mul_zero]
      · simp
  refine ⟨?_, hbz⟩
  change (∃! Q : Polynomial L,
    F = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q) ↔ b
  rw [hbz]
  constructor
  · rintro ⟨Q, hQ, _⟩
    refine ⟨insertPoly (1 : G) Q, ?_, ?_⟩
    · rw [← hφ]
      exact (AlgHom.congr_fun hins Q).trans hQ.symm
    · exact fun σ hs => insert_pderiv 1 σ (Ne.symm hs) Q
  · rintro ⟨H, hH, hd⟩
    obtain ⟨Q, rfl⟩ := exists_insertPoly 1 H hd
    refine ⟨Q, ?_, ?_⟩
    · exact hH.symm.trans (AlgHom.congr_fun hins Q)
    · intro Q' hQ'
      apply insert_injective (1 : G)
      apply hinj
      exact (AlgHom.congr_fun hins Q').trans (hQ'.symm.trans hH.symm)

private theorem lift_injective (B : FiniteGaloisBasis K L G d) :
    Function.Injective (polyLift B.β : (Fin d → MvPolynomial (Fin d) K) → _) := by
  classical
  intro P Q h
  funext i
  ext m
  have he := congrArg (coeff m) h
  simp only [polyLift, coeff_sum, coeff_C_mul, coeff_map] at he
  have hz : (∑ j, algebraMap K L (coeff m (P j) - coeff m (Q j)) * B.β j) = 0 := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [mul_comm _ (B.β _)]
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (B.β_linIndep _ hz i)

private theorem lift_deriv (B : FiniteGaloisBasis K L G d)
    (P : Fin d → MvPolynomial (Fin d) K) (j : Fin d) :
    pderiv j (polyLift B.β P) = polyLift B.β (fun i => pderiv j (P i)) := by
  simp only [polyLift, map_sum, pderiv_C_mul, pderiv_map]

private theorem lift_mul (B : FiniteGaloisBasis K L G d)
    (P : Fin d → MvPolynomial (Fin d) K) (j : Fin d) :
    C (B.β j) * polyLift B.β P =
      polyLift B.β (fun i => ∑ k, C (B.mulMat j i k) * P k) := by
  simp only [polyLift, Finset.mul_sum, ← mul_assoc, ← map_mul, map_sum]
  simp only [B.mulMat_spec, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, map_C]
  ring

private theorem matrixCriterion (B : FiniteGaloisBasis K L G d)
    (P : Fin d → MvPolynomial (Fin d) K) :
    (∃ D, ∀ j, pderiv j (polyLift B.β P) = C (B.β j) * D) ↔
      ∀ j i, pderiv j (P i) =
        ∑ k, C (B.mulMat j i k) * pderiv ⟨0, B.hd⟩ (P k) := by
  constructor
  · rintro ⟨D, hD⟩
    have h0 := hD ⟨0, B.hd⟩
    rw [B.β_zero, map_one, one_mul] at h0
    intro j i
    have he := hD j
    rw [← h0, lift_deriv, lift_deriv, lift_mul] at he
    exact congrFun (lift_injective B he) i
  · intro h
    refine ⟨pderiv ⟨0, B.hd⟩ (polyLift B.β P), fun j => ?_⟩
    rw [lift_deriv, lift_deriv, lift_mul]
    exact congrArg (polyLift B.β) (funext (h j))

end Coordinates
section CharacteristicTwo
open MvPolynomial

private abbrev F₂ := ZMod 2
private abbrev F₄ := GaloisField 2 2
private abbrev G₂ := Multiplicative F₂

private noncomputable def frob : F₄ ≃ₐ[F₂] F₄ :=
  FiniteField.frobeniusAlgEquivOfAlgebraic F₂ F₄

private theorem frob_apply (x : F₄) : frob x = x ^ 2 := by
  change FiniteField.frobeniusAlgEquivOfAlgebraic F₂ F₄ x = _
  rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rfl

private theorem fourth (x : F₄) : x ^ 4 = x := by
  let : Fintype F₄ := Fintype.ofFinite F₄
  have hc : Fintype.card F₄ = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide : (2 : ℕ) ≠ 0)]
    decide
  simpa only [hc] using FiniteField.pow_card x

private noncomputable def gal₂ : GaloisAction F₂ F₄ G₂ where
  act g := if g = 1 then AlgEquiv.refl else frob
  act_one x := by simp
  act_mul σ τ x := by
    let s : G₂ := Multiplicative.ofAdd 1
    have hc : ∀ g : G₂, g = 1 ∨ g = s := by decide
    have hn : s ≠ 1 := by decide
    have hs : s * s = 1 := by decide
    rcases hc σ with rfl | rfl <;> rcases hc τ with rfl | rfl <;>
      simp [hn, hs, frob_apply, ← pow_mul, fourth]

private theorem exists_alpha : ∃ α : F₄, α ≠ 0 ∧ α ≠ 1 := by
  classical
  by_contra! h
  let : Fintype F₄ := Fintype.ofFinite F₄
  have hc : Fintype.card F₄ = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide : (2 : ℕ) ≠ 0)]
    decide
  have he : Function.Injective (fun x : F₄ => decide (x = 0)) := by
    intro x y he
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · exact hx.trans hy.symm
    · simp [hx, hy] at he
    · simp [hx, hy] at he
    · exact (h x hx).trans (h y hy).symm
  have := Fintype.card_le_of_injective _ he
  simp [hc] at this

private theorem two_zero : (2 : F₄) = 0 := by
  exact (CharP.cast_eq_zero_iff F₄ 2 2).2 (dvd_refl 2)

private theorem alpha_sq (α : F₄) (h0 : α ≠ 0) (h1 : α ≠ 1) :
    α ^ 2 = α + 1 := by
  have hf : α * (α - 1) * (α ^ 2 + α + 1) = 0 := by
    linear_combination fourth α
  have hh := (mul_eq_zero.mp hf).resolve_left (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  linear_combination hh - α * two_zero - two_zero

private theorem separation :
    (∃ (K L G : Type) (_ : Field K) (_ : Field L) (_ : Algebra K L)
      (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (B : FiniteGaloisBasis K L G 2) (P : Fin 2 → MvPolynomial (Fin 2) K),
      (1 + 1 : K) = 0 ∧
      (∀ j i : Fin 2,
        pderiv j (P i) =
          ∑ k : Fin 2, C (B.mulMat j i k) * pderiv ⟨0, B.hd⟩ (P k)) ∧
      (¬ ∃ Q : Polynomial L,
        polyLift B.β P = Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G)) Q)) := by
  classical
  obtain ⟨α, h0, h1⟩ := exists_alpha
  let β : Fin 2 → F₄ := ![1, α]
  let e : G₂ ≃ Fin 2 := Equiv.refl _
  have hα := alpha_sq α h0 h1
  let B : FiniteGaloisBasis F₂ F₄ G₂ 2 :=
    { gal := gal₂
      β := β
      hd := by decide
      β_zero := rfl
      β_linIndep := by
        intro c hc i
        rw [Fin.sum_univ_two] at hc
        have hcases : ∀ a : F₂, a = 0 ∨ a = 1 := by decide
        rcases hcases (c 0) with h00 | h00 <;> rcases hcases (c 1) with h11 | h11 <;>
          fin_cases i <;> simp_all [β, ← eq_neg_iff_add_eq_zero]
      mulMat := ![1, !![0, 1; 1, 1]]
      mulMat_spec := by
        intro j k
        fin_cases j <;> fin_cases k <;>
          simp [β, Fin.sum_univ_two, Matrix.one_apply]
        all_goals grind
      idxEquiv := e
      charMat_unit := by
        let M : Matrix G₂ G₂ F₄ :=
          (Matrix.of fun (σ : G₂) (j : Fin 2) => gal₂.act σ (β j)).submatrix id e
        change IsUnit M.det
        rw [← Matrix.det_submatrix_equiv_self e.symm M, Matrix.det_fin_two]
        have he0 : e.symm 0 = 1 := rfl
        have he1 : e.symm 1 ≠ 1 := by decide
        have he : e 1 = 0 := rfl
        simp [M, gal₂, β, he0, he1, he, frob_apply, hα] }
  let P : Fin 2 → MvPolynomial (Fin 2) F₂ := fun i => X i ^ 2
  refine ⟨F₂, F₄, G₂, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, B, P, by decide, ?_, ?_⟩
  · have h (j i : Fin 2) : pderiv j (P i) = 0 := by
      have htwo : (2 : MvPolynomial (Fin 2) F₂) = 0 := by
        exact (CharP.cast_eq_zero_iff _ 2 2).2 (dvd_refl 2)
      simp [P, Derivation.leibniz_pow, htwo]
    simp [h]
  · rintro ⟨Q, hQ⟩
    let v : Fin 2 → F₄ := ![α, 1]
    have hz : α + α = 0 := by linear_combination α * two_zero
    have hEval (w : Fin 2 → F₄) :
        w 0 ^ 2 + α * w 1 ^ 2 = Polynomial.aeval (w 0 + α * w 1) Q := by
      let ev : MvPolynomial (Fin 2) F₄ →ₐ[F₄] F₄ := MvPolynomial.aeval w
      have h := congrArg ev hQ
      change ev (polyLift B.β P) =
        (ev.comp (Polynomial.aeval (galoisLinearForm B.gal B.β (1 : G₂)))) Q at h
      rw [← Polynomial.aeval_algHom] at h
      simpa [ev, B, P, β, polyLift, galoisLinearForm, gal₂, Fin.sum_univ_two] using h
    have ha := hEval v
    have hb := hEval (fun _ => 0)
    simp [v, hz] at ha
    simp at hb
    rw [← hb, hα] at ha
    have hh : (1 : F₄) = 0 := by linear_combination ha - hz
    exact one_ne_zero hh

end CharacteristicTwo
end GalAscentProof

theorem OMA.solution : type_of% @OMA.S_mo_472288.main := by
  refine ⟨?_, ?_, ?_, GalAscentProof.separation⟩
  · intro K L G _ _ _ _ gal Y R
    exact GalAscentProof.fixedPoints gal Y R
  · intro K L G _ _ _ _ gal Y₁ Y₂ F hF
    exact GalAscentProof.morphisms gal Y₁ Y₂ F hF
  · intro K L G d _ _ _ _ _ _ _ B P
    obtain ⟨h₁, h₂⟩ := GalAscentProof.coordinateCriteria B (polyLift B.β P)
    exact ⟨h₁, GalAscentProof.matrixCriterion B P, h₂⟩
