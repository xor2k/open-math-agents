import OMAStatements.S_mo_485558

open scoped TensorProduct

namespace OMA.Mo485558Proof

open OMA.S_mo_485558

private theorem cancel_comp {R T A : Type} [CommRing R] [CommRing T] [CommRing A]
    (i : R →+* T) (hi : Function.Injective i) (a b : A →+* R)
    (h : i.comp a = i.comp b) : a = b := by
  ext x
  exact hi (DFunLike.congr_fun h x)

private theorem diagonal {S A R : Type} [CommRing S] [CommRing A] [CommRing R]
    [Algebra S A] [Algebra S R] (a b h : A →ₐ[S] R)
    (e : h.comp (Algebra.TensorProduct.lmul' S) =
      Algebra.TensorProduct.lift a b (fun _ _ => Commute.all _ _)) :
    h = a ∧ h = b := by
  constructor
  · ext x
    simpa [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lift_tmul] using
      DFunLike.congr_fun e (x ⊗ₜ[S] (1 : A))
  · ext x
    simpa [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lift_tmul] using
      DFunLike.congr_fun e ((1 : A) ⊗ₜ[S] x)

private theorem cocycle {R R' K K' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    [Field K] [Algebra R K] [Field K'] [Algebra R K'] [Algebra R' K'] [Algebra K K']
    [IsScalarTower R R' K'] [IsScalarTower R K K']
    (I : AlgebraFunctor.{0, 0} R) (hs : IsGenericallySeparated I R' K K')
    (g : I.obj K) (g' : I.obj R')
    (hg : I.map (IsScalarTower.toAlgHom R R' K') g' =
      I.map (IsScalarTower.toAlgHom R K K') g) :
    I.map (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) g' =
      I.map (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) g' := by
  let L : K' →ₐ[K] K' ⊗[K] K' := Algebra.TensorProduct.includeLeft
  let P : K' →ₐ[K] K' ⊗[K] K' := Algebra.TensorProduct.includeRight
  have hL : (tensorSquareMap R R' K K').comp
      (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := R') (B := R')) =
      (L.restrictScalars R).comp (IsScalarTower.toAlgHom R R' K') := by
    ext x
    simp [tensorSquareMap, Algebra.TensorProduct.includeLeft_apply, L]
  have hP : (tensorSquareMap R R' K K').comp
      (Algebra.TensorProduct.includeRight (R := R) (A := R') (B := R')) =
      (P.restrictScalars R).comp (IsScalarTower.toAlgHom R R' K') := by
    ext x
    simp [tensorSquareMap, Algebra.TensorProduct.includeRight_apply, P]
  have hK : (L.restrictScalars R).comp (IsScalarTower.toAlgHom R K K') =
      (P.restrictScalars R).comp (IsScalarTower.toAlgHom R K K') := by
    ext x
    change L (algebraMap K K' x) = P (algebraMap K K' x)
    exact (L.commutes x).trans (P.commutes x).symm
  apply hs
  rw [← I.map_comp, ← I.map_comp, hL, hP, I.map_comp, I.map_comp, hg,
    ← I.map_comp, ← I.map_comp, hK]

private theorem from_base {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] (f : B →ₐ[R] C) :
    f.comp (Algebra.ofId R B) = Algebra.ofId R C := by
  exact AlgHom.ext fun x => f.commutes x

end OMA.Mo485558Proof

open OMA.S_mo_485558 OMA.Mo485558Proof

theorem OMA.solution : type_of% @OMA.S_mo_485558.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R R' A _ _ _ i hi a b
    exact ⟨cancel_comp i hi a b, fun h => congrArg (fun c => i.comp c) h⟩
  · intro R K S A _ _ _ _ j f
    constructor
    · intro hu a b hab hj
      refine ⟨R, inferInstance, RingHom.id R, fun _ _ h => h, ?_⟩
      rw [hu a b hab hj]
    · intro hu a b hab hj
      obtain ⟨T, _, i, hi, e⟩ := hu a b hab hj
      exact cancel_comp i hi a b e
  · intro S A R _ _ _ _ _ a b
    refine ⟨⟨?_, ?_⟩, fun h e => (diagonal a b h e).1⟩
    · rintro ⟨h, e⟩
      exact (diagonal a b h e).1.symm.trans (diagonal a b h e).2
    · rintro rfl
      refine ⟨a, Algebra.TensorProduct.ext' fun x y => ?_⟩
      simp [Algebra.TensorProduct.lmul'_apply_tmul, Algebra.TensorProduct.lift_tmul]
  · intro R R' K K' _ _ _ _ _ _ _ _ _ _ _ I hd hs hi g
    have hc := cocycle I hs g
    refine ⟨hc, ⟨?_, ?_⟩, hd.1⟩
    · rintro ⟨g', hg'⟩
      obtain ⟨g₀, hg₀⟩ := hd.2 g' (hc g' hg')
      refine ⟨g₀, hi ?_⟩
      rw [← I.map_comp, from_base, ← hg', ← hg₀, ← I.map_comp, from_base]
    · rintro ⟨g₀, hg₀⟩
      refine ⟨I.map (Algebra.ofId R R') g₀, ?_⟩
      rw [← I.map_comp, from_base, ← hg₀, ← I.map_comp, from_base]
  · intro R K _ _ _ _ hRK t ht0 ht
    refine ⟨⟨(1 : Rˣ)⟩, ?_⟩
    intro R' K' _ _ _ _ _ _ _ _ _ _ hi
    refine ⟨⟨(1 : R'ˣ)⟩, ?_⟩
    rintro ⟨u', hu'⟩
    change R'ˣ at u'
    have e : algebraMap R' K' (u' : R') = algebraMap K K' (algebraMap R K t) :=
      congrArg (fun u : K'ˣ => (u : K')) hu'
    rw [← IsScalarTower.algebraMap_apply R K K',
      IsScalarTower.algebraMap_apply R R' K'] at e
    have he := hi e
    exact ht ((isUnit_map_iff (algebraMap R R') t).mp (he ▸ u'.isUnit))
