import OMAStatements.S_mo_395155

open OMA.S_mo_395155
open AlgebraicGeometry CategoryTheory

abbrev Plane := MvPolynomial (Fin 2) ℂ

noncomputable def planeEval : Poly 2 →ₐ[ℂ] Plane :=
  MvPolynomial.aeval (fun p =>
    if p.1 then (if p.2.2 = 1 then MvPolynomial.X p.2.1 else 0)
    else (if p.2.1 = p.2.2 then 1 else 0))

@[simp] lemma planeEval_false (i j : Fin 2) :
    planeEval (genericMatrix 2 false i j) = (1 : Matrix (Fin 2) (Fin 2) Plane) i j := by
  simp [genericMatrix, planeEval, Matrix.one_apply]

@[simp] lemma planeEval_true (i j : Fin 2) :
    planeEval (genericMatrix 2 true i j) = (if j = 1 then MvPolynomial.X i else 0) := by
  simp [genericMatrix, planeEval]

lemma planeEval_mul (b c : Bool) (i j : Fin 2) :
    planeEval ((genericMatrix 2 b * genericMatrix 2 c) i j) =
    ((genericMatrix 2 b).map planeEval * (genericMatrix 2 c).map planeEval) i j := by
  simp [Matrix.mul_apply, Matrix.map_apply]

lemma planeEval_id : (genericMatrix 2 false).map planeEval = 1 := by
  apply Matrix.ext
  intro i j
  exact planeEval_false i j

noncomputable def planeMap : Coord 2 →+* Plane :=
  Ideal.Quotient.lift (commutingIdeal 2) planeEval.toRingHom (by
    intro a ha
    have h : Ideal.span (Set.range (fun ij : Fin 2 × Fin 2 =>
        (genericMatrix 2 false * genericMatrix 2 true -
          genericMatrix 2 true * genericMatrix 2 false) ij.1 ij.2)) ≤
        RingHom.ker planeEval.toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨i,j⟩, rfl⟩
      change planeEval ((genericMatrix 2 false * genericMatrix 2 true -
          genericMatrix 2 true * genericMatrix 2 false) i j) = 0
      simp [Matrix.sub_apply, planeEval_mul, planeEval_id]
    have hp : (RingHom.ker planeEval.toRingHom).IsPrime := RingHom.ker_isPrime _
    exact (hp.radical ▸ Ideal.radical_mono h) ha)

lemma planeMap_product (i j : Fin 2) :
    planeMap (productMatrix 2 i j) = if j = 1 then MvPolynomial.X i else 0 := by
  change planeEval ((genericMatrix 2 false * genericMatrix 2 true) i j) = _
  rw [planeEval_mul, planeEval_id, one_mul]
  exact planeEval_true i j

lemma planeMap_cyclic (v : Fin 2 → Coord 2) :
    planeMap (cyclicDet 2 v) =
      planeMap (v 0) * (MvPolynomial.X 1 * planeMap (v 1)) -
        (MvPolynomial.X 0 * planeMap (v 1)) * planeMap (v 1) := by
  unfold cyclicDet
  rw [Matrix.det_fin_two (fun i j : Fin 2 =>
    Matrix.mulVec (productMatrix 2 ^ (j : ℕ)) v i)]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, planeMap_product,
    Matrix.one_apply]

noncomputable def planeImmersion : Spec (CommRingCat.of Plane) ⟶
    Spec (CommRingCat.of (Coord 2)) := Spec.map (CommRingCat.ofHom planeMap)

lemma plane_preimage :
    planeImmersion ⁻¹ᵁ regularLocus 2 =
      PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2)) ⊔
      PrimeSpectrum.basicOpen (MvPolynomial.X (1 : Fin 2)) := by
  classical
  apply TopologicalSpace.Opens.ext
  apply Set.ext
  intro p
  change PrimeSpectrum Plane at p
  change PrimeSpectrum.comap planeMap p ∈ regularLocus 2 ↔
    p ∈ (PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2)) ⊔
      PrimeSpectrum.basicOpen (MvPolynomial.X (1 : Fin 2)) :
        TopologicalSpace.Opens (PrimeSpectrum Plane))
  rw [regularLocus, TopologicalSpace.Opens.mem_iSup, TopologicalSpace.Opens.mem_sup]
  simp only [PrimeSpectrum.mem_basicOpen]
  change (∃ v, planeMap (cyclicDet 2 v) ∉ p.asIdeal) ↔ _
  simp only [planeMap_cyclic]
  constructor
  · rintro ⟨v, hv⟩
    by_contra! h
    exact hv (p.asIdeal.sub_mem
      (p.asIdeal.mul_mem_left _ (p.asIdeal.mul_mem_right _ h.2))
      (p.asIdeal.mul_mem_right _ (p.asIdeal.mul_mem_right _ h.1)))
  · intro h
    by_cases h0 : MvPolynomial.X (0 : Fin 2) ∈ p.asIdeal
    · refine ⟨fun _ => 1, ?_⟩
      simp only [map_one, mul_one, one_mul]
      intro hh
      have hadd := p.asIdeal.add_mem hh h0
      rw [sub_add_cancel] at hadd
      exact h.resolve_left (fun hn => hn h0) hadd
    · refine ⟨fun i => if i = 0 then 0 else 1, ?_⟩
      simpa using h0

open Opposite

noncomputable def sectionRes {X : Scheme} {U V : X.Opens} (h : V ≤ U) :
    Γ(X, U) →+* Γ(X, V) := CommRingCat.Hom.hom (X.presheaf.map (homOfLE h).op)

@[simp] lemma sectionRes_comp {X : Scheme} {U V W : X.Opens}
    (h : V ≤ U) (k : W ≤ V) (z : Γ(X,U)) :
    sectionRes k (sectionRes h z) = sectionRes (k.trans h) z := by
  unfold sectionRes
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma sectionRes_basic {X : Scheme} {U : X.Opens} (x : Γ(X,⊤)) :
    X.basicOpen (sectionRes (show U ≤ ⊤ from le_top) x) = U ⊓ X.basicOpen x :=
  X.basicOpen_res x (homOfLE le_top).op

lemma section_on_union {X : Scheme} [IsAffine X] [IsDomain (Γ(X,⊤))]
    (x y : Γ(X,⊤)) (hx : Prime x) (hy : ¬ x ∣ y)
    (s : Γ(X, X.basicOpen x ⊔ X.basicOpen y)) :
    ∃ c : Γ(X,⊤), sectionRes le_sup_left s = sectionRes le_top c := by
  let V := X.basicOpen x
  let W := X.basicOpen y
  let T := X.basicOpen (x * y)
  have ht : T = V ⊓ W := X.basicOpen_mul x y
  have tV : T ≤ V := ht ▸ inf_le_left
  have tW : T ≤ W := ht ▸ inf_le_right
  have lx : IsLocalization.Away x (Γ(X,V)) := (isAffineOpen_top X).isLocalization_basicOpen x
  have ly : IsLocalization.Away y (Γ(X,W)) := (isAffineOpen_top X).isLocalization_basicOpen y
  have lt : IsLocalization.Away (x*y) (Γ(X,T)) :=
    (isAffineOpen_top X).isLocalization_basicOpen (x*y)
  rcases IsLocalization.Away.surj x (sectionRes (show V ≤ V ⊔ W from le_sup_left) s) with
    ⟨m, a, ha⟩
  rcases IsLocalization.Away.surj y (sectionRes (show W ≤ V ⊔ W from le_sup_right) s) with
    ⟨n, b, hb⟩
  change sectionRes le_sup_left s * sectionRes le_top x ^ m = sectionRes le_top a at ha
  change sectionRes le_sup_right s * sectionRes le_top y ^ n = sectionRes le_top b at hb
  have haT := congrArg (sectionRes tV) ha
  have hbT := congrArg (sectionRes tW) hb
  simp only [map_mul, map_pow, sectionRes_comp] at haT hbT
  have inj : Function.Injective (sectionRes (show T ≤ ⊤ from le_top)) :=
    IsLocalization.injective (Γ(X,T)) (M := Submonoid.powers (x*y))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr
        (mul_ne_zero hx.ne_zero (by
          intro h
          exact hy (h.symm ▸ dvd_zero x)))))
  have hab : y ^ n * a = x ^ m * b := by
    apply inj
    simp only [map_mul, map_pow, ← haT, ← hbT]
    ring
  obtain ⟨c, hc⟩ := hx.pow_dvd_of_dvd_mul_left m
    (fun h => hy (hx.dvd_of_dvd_pow h)) (hab.symm ▸ dvd_mul_right (x^m) b)
  refine ⟨c, ?_⟩
  have hu : IsUnit (sectionRes (show V ≤ ⊤ from le_top) x) :=
    IsLocalization.Away.algebraMap_isUnit x
  apply (hu.pow m).mul_right_cancel
  rw [ha, hc, map_mul, map_pow, mul_comm]

lemma basic_union_not_affine {X : Scheme} [IsAffine X] [IsDomain (Γ(X,⊤))]
    (x y : Γ(X,⊤)) (hx : Prime x) (hy : ¬ x ∣ y)
    (hp : ∀ a b : Γ(X,⊤), a*x + b*y ≠ 1) :
    ¬ IsAffineOpen (X.basicOpen x ⊔ X.basicOpen y) := by
  intro h
  let U := X.basicOpen x ⊔ X.basicOpen y
  let xU := sectionRes (show U ≤ ⊤ from le_top) x
  let yU := sectionRes (show U ≤ ⊤ from le_top) y
  have hX : X.basicOpen xU = X.basicOpen x :=
    (sectionRes_basic x).trans (inf_eq_right.mpr le_sup_left)
  have hY : X.basicOpen yU = X.basicOpen y :=
    (sectionRes_basic y).trans (inf_eq_right.mpr le_sup_right)
  have hcover' : (h.fromSpec ⁻¹ᵁ X.basicOpen x) ⊔
      (h.fromSpec ⁻¹ᵁ X.basicOpen y) = ⊤ := by
    rw [← Scheme.Hom.preimage_sup]
    exact h.fromSpec_preimage_self
  have hcover : PrimeSpectrum.basicOpen xU ⊔ PrimeSpectrum.basicOpen yU = ⊤ := by
    rw [← h.fromSpec_preimage_basicOpen xU, ← h.fromSpec_preimage_basicOpen yU, hX, hY]
    exact hcover'
  let f : Bool → Γ(X,U) := fun i => if i then xU else yU
  have hf : Set.range f = {xU, yU} := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      cases i <;> simp [f]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨true, rfl⟩
      · exact ⟨false, rfl⟩
  have hspan : Ideal.span {xU,yU} = ⊤ := by
    rw [← hf, ← PrimeSpectrum.iSup_basicOpen_eq_top_iff, iSup_bool_eq]
    exact hcover
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp ((Ideal.eq_top_iff_one _).mp hspan)
  obtain ⟨a', ha⟩ := section_on_union x y hx hy a
  obtain ⟨b', hb⟩ := section_on_union x y hx hy b
  let V := X.basicOpen x
  have lx : IsLocalization.Away x (Γ(X,V)) := (isAffineOpen_top X).isLocalization_basicOpen x
  have inj : Function.Injective (sectionRes (show V ≤ ⊤ from le_top)) :=
    IsLocalization.injective (Γ(X,V)) (M := Submonoid.powers x)
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hx.ne_zero))
  apply hp a' b'
  apply inj
  have hr := congrArg (sectionRes (show V ≤ U from le_sup_left)) hab
  simpa only [map_add, map_mul, map_one, xU, yU, sectionRes_comp, ha, hb] using hr

theorem OMA.solution : type_of% @OMA.S_mo_395155.main := by
  intro h
  let R := CommRingCat.of Plane
  let X := Spec R
  let e : Plane ≃+* Γ(X,⊤) :=
    RingEquiv.ofBijective (CommRingCat.Hom.hom (Scheme.ΓSpecIso R).inv)
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv)
  let : IsDomain (Γ(X,⊤)) := Function.Injective.isDomain e.symm e.symm.injective
  let x : Γ(X,⊤) := e (MvPolynomial.X (0 : Fin 2))
  let y : Γ(X,⊤) := e (MvPolynomial.X (1 : Fin 2))
  have hx : Prime x := (MulEquiv.prime_iff e).2 MvPolynomial.X_prime
  have hy : ¬ x ∣ y := by
    intro hd
    have hh : (MvPolynomial.X (0 : Fin 2) : Plane) ∣ MvPolynomial.X (1 : Fin 2) := by
      simpa [x,y] using map_dvd e.symm hd
    let ev : Plane →+* ℂ := MvPolynomial.eval fun i => if i = 0 then 0 else 1
    have hh' : (0 : ℂ) ∣ 1 := by
      simpa [ev] using map_dvd ev hh
    simp at hh'
  have hp (a b : Γ(X,⊤)) : a*x + b*y ≠ 1 := by
    intro he
    let ev : Plane →+* ℂ := MvPolynomial.eval fun _ => 0
    have he' := congrArg (ev.comp e.symm.toRingHom) he
    simp [ev,x,y] at he'
  have hh := (h 2 (by decide)).preimage planeImmersion
  rw [plane_preimage] at hh
  have hxy : X.basicOpen x ⊔ X.basicOpen y =
      PrimeSpectrum.basicOpen (MvPolynomial.X (0 : Fin 2) : Plane) ⊔
      PrimeSpectrum.basicOpen (MvPolynomial.X (1 : Fin 2) : Plane) :=
    congrArg₂ (fun A B : X.Opens => A ⊔ B)
      (basicOpen_eq_of_affine (R := R) (MvPolynomial.X (0 : Fin 2)))
      (basicOpen_eq_of_affine (R := R) (MvPolynomial.X (1 : Fin 2)))
  exact basic_union_not_affine x y hx hy hp (hxy.symm ▸ hh)
