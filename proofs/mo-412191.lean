import OMAStatements.S_mo_412191

open AlgebraicGeometry CategoryTheory

namespace OrientedGram
open OMA.S_mo_412191
noncomputable section

universe u

private abbrev R := ULift.{u} ℝ
private abbrev C := ULift.{u} ℂ

local instance : Algebra R.{u} C.{u} := ULift.algebra' ℝ C.{u}

private def realInComplex : R.{u} →ₐ[R.{u}] C.{u} := Algebra.ofId _ _
private lemma realInComplex_injective : Function.Injective (realInComplex.{u}) :=
  realInComplex.toRingHom.injective

private def imaginaryUnit : C.{u} := ⟨Complex.I⟩

private lemma imaginaryUnit_sq : imaginaryUnit.{u} ^ 2 = -1 := by
  apply ULift.down_injective
  exact Complex.I_sq

private lemma imaginaryUnit_ne : imaginaryUnit.{u} ≠ 0 :=
  fun h => Complex.I_ne_zero (congrArg ULift.down h)

private abbrev J := Fin 2 × Fin 2
private abbrev P := MatrixCoordinates R.{u} 2
private abbrev L := GeneralLinearCoordinateRing R.{u} 2
private abbrev Q := quotientCoordinateRing R.{u} 2
private abbrev A := universalInvertibleMatrix R.{u} 2
private abbrev d : P.{u} := (coordinateMatrix R.{u} 2).det

private lemma d_ne : d.{u} ≠ 0 := by
  intro h
  have hh := congrArg (MvPolynomial.eval fun ij : J => if ij.1 = ij.2 then (1 : R.{u}) else 0) h
  simp [d, coordinateMatrix, Matrix.det_fin_two] at hh

private def twist (x : R.{u}) : C.{u} := imaginaryUnit * realInComplex x

private lemma twist_injective : Function.Injective twist := by
  intro x y h
  exact realInComplex_injective (mul_left_cancel₀ imaginaryUnit_ne h)

private lemma twist_mul (x y : R.{u}) : twist x * twist y = realInComplex (-(x * y)) := by
  simp only [twist, map_neg, map_mul]
  calc
    _ = imaginaryUnit ^ 2 * (realInComplex x * realInComplex y) := by ring
    _ = _ := by rw [imaginaryUnit_sq, neg_one_mul]

private def ev (t : J → R.{u}) : P.{u} →ₐ[R.{u}] C.{u} := MvPolynomial.aeval (twist ∘ t)

private lemma exists_ev (p : P.{u}) (hp : p ≠ 0) : ∃ t, ev t p ≠ 0 := by
  by_contra! h
  have hm : MvPolynomial.map realInComplex.toRingHom p = 0 := by
    apply MvPolynomial.funext_set (fun _ : J => Set.range twist)
      (fun _ => Set.infinite_range_of_injective twist_injective)
    intro x hx
    have hex : ∀ i, ∃ t, twist t = x i := by
      intro i
      exact hx i (Set.mem_univ i)
    choose t ht using hex
    have he : x = twist ∘ t := funext fun i => (ht i).symm
    subst x
    change MvPolynomial.eval₂Hom (RingHom.id C.{u}) (twist ∘ t)
      (MvPolynomial.map realInComplex.toRingHom p) = MvPolynomial.eval _ 0
    rw [MvPolynomial.eval₂Hom_map_hom, map_zero]
    exact h t
  apply hp
  apply MvPolynomial.map_injective realInComplex.toRingHom realInComplex_injective
  simpa using hm

private def loc (t : J → R.{u}) (ht : ev t d.{u} ≠ 0) : L.{u} →ₐ[R.{u}] C.{u} :=
  IsLocalization.Away.liftAlgHom d.{u} (f := ev t) (isUnit_iff_ne_zero.mpr ht)

private lemma loc_poly (t : J → R.{u}) (ht : ev t d.{u} ≠ 0) (p : P.{u}) :
    loc t ht (algebraMap P.{u} L.{u} p) = ev t p :=
  IsLocalization.Away.lift_eq d.{u} (isUnit_iff_ne_zero.mpr ht) p

private lemma loc_entry (t : J → R.{u}) (ht : ev t d.{u} ≠ 0) (i j : Fin 2) :
    loc t ht (A.{u} i j) = twist (t (i,j)) := by
  change loc t ht (algebraMap P.{u} L.{u} (MvPolynomial.X (i,j))) = _
  rw [loc_poly]
  simp [ev]

private lemma loc_gram (t : J → R.{u}) (ht : ev t d.{u} ≠ 0) (i j : Fin 2) :
    loc t ht ((A.{u} * A.{u}.transpose) i j) =
      realInComplex (-(t (i,0) * t (j,0)) + -(t (i,1) * t (j,1))) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, map_add, map_mul,
    loc_entry, twist_mul]

private lemma ev_det (t : J → R.{u}) :
    ev t d.{u} = realInComplex (-(t (0,0) * t (1,1)) - -(t (0,1) * t (1,0))) := by
  simp [d, coordinateMatrix, Matrix.det_fin_two, ev, twist_mul]

private lemma det_loc : A.{u}.det = algebraMap P.{u} L.{u} d.{u} := by
  simp [A, universalInvertibleMatrix, d, Matrix.det_fin_two]

private lemma loc_real (t : J → R.{u}) (ht : ev t d.{u} ≠ 0) (x : Q.{u}) :
    loc t ht (x : L.{u}) ∈ realInComplex.range := by
  have hle : Q.{u} ≤ realInComplex.range.comap (loc t ht) := by
    apply Algebra.adjoin_le
    rintro z (⟨⟨i,j⟩, rfl⟩ | hz)
    · exact ⟨_, (loc_gram t ht i j).symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · change loc t ht A.{u}.det ∈ realInComplex.range
        rw [det_loc, loc_poly]
        exact ⟨_, (ev_det t).symm⟩
      · let r := -(t (0,0) * t (1,1)) - -(t (0,1) * t (1,0))
        have hr : ev t d.{u} = realInComplex r := ev_det t
        have hmul := congrArg (loc t ht) (IsLocalization.Away.mul_invSelf (S := L.{u}) d.{u})
        simp only [map_mul, map_one, loc_poly, hr] at hmul
        refine ⟨r⁻¹, ?_⟩
        change realInComplex r⁻¹ = _
        rw [map_inv₀]
        exact inv_eq_of_mul_eq_one_right hmul
  exact hle x.property

private def realEval (t : J → R.{u}) (ht : ev t d.{u} ≠ 0) : Q.{u} →ₐ[R.{u}] R.{u} :=
  (AlgEquiv.ofInjective realInComplex realInComplex_injective).symm.toAlgHom.comp
    (((loc t ht).comp Q.{u}.val).codRestrict realInComplex.range (loc_real t ht))

private lemma realEval_apply (t : J → R.{u}) (ht : ev t d.{u} ≠ 0) (x : Q.{u}) :
    realInComplex (realEval t ht x) = loc t ht (x : L.{u}) := by
  exact congrArg Subtype.val
    ((AlgEquiv.ofInjective realInComplex realInComplex_injective).apply_symm_apply _)

private def gram (i j : Fin 2) : Q.{u} :=
  ⟨(A.{u} * A.{u}.transpose) i j, Algebra.subset_adjoin (Or.inl ⟨(i,j), rfl⟩)⟩

private lemma negative_points (a : Q.{u}) (ha : a ≠ 0) :
    ∃ f : Q.{u} →+* R.{u}, f a ≠ 0 ∧ (f (gram.{u} 0 0)).down < 0 := by
  have ha' : (a : L.{u}) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨⟨p, m⟩, he⟩ := IsLocalization.surj (Submonoid.powers d.{u}) (a : L.{u})
  have hp : p ≠ 0 := by
    intro hp
    have hu := IsLocalization.map_units L.{u} m
    rw [hp, map_zero] at he
    exact ha' (hu.mul_right_cancel (he.trans (zero_mul _).symm))
  let v : P.{u} := MvPolynomial.X (0,0)
  obtain ⟨t, h⟩ := exists_ev (p * d.{u} * v) (mul_ne_zero (mul_ne_zero hp d_ne) (MvPolynomial.X_ne_zero _))
  simp only [map_mul, mul_ne_zero_iff] at h
  let f := realEval t h.1.2
  refine ⟨f.toRingHom, ?_, ?_⟩
  · intro hfa
    have hz : loc t h.1.2 (a : L.{u}) = 0 := by
      rw [← realEval_apply, show f a = 0 from hfa, map_zero]
    have he' := congrArg (loc t h.1.2) he
    simp only [map_mul, loc_poly, hz, zero_mul] at he'
    exact h.1.1 he'.symm
  · have hh : f (gram.{u} 0 0) = -(t (0,0) * t (0,0)) + -(t (0,1) * t (0,1)) :=
      realInComplex_injective ((realEval_apply t h.1.2 _).trans (loc_gram t h.1.2 _ _))
    change (f (gram.{u} 0 0)).down < 0
    rw [hh]
    change -((t (0,0)).down * (t (0,0)).down) + -((t (0,1)).down * (t (0,1)).down) < 0
    have ht : (t (0,0)).down ≠ 0 := by
      intro ht
      have ht' : t (0,0) = 0 := ULift.down_injective ht
      apply h.2
      simp [v, ev, twist, ht']
    nlinarith [mul_self_pos.mpr ht, mul_self_nonneg (t (0,1)).down]

private abbrev X := specialOrthogonalQuotient R.{u} 2
private abbrev Y := generalLinearVariety R.{u} 2
private abbrev π : Y.{u} ⟶ X.{u} := quotientProjection R.{u} 2

private lemma section_open (s : X.{u}.RationalMap Y.{u})
    (hs : s.compHom π.{u} = Scheme.RationalMap.id X.{u}) :
    ∃ U : X.{u}.Opens, Dense (U : Set X.{u}) ∧ ∃ f : U.toScheme ⟶ Y.{u}, f ≫ π.{u} = U.ι := by
  obtain ⟨s⟩ := s
  change (s.compHom π.{u}).toRationalMap = (Scheme.Hom.toPartialMap (𝟙 X.{u})).toRationalMap at hs
  obtain ⟨U, hU, h₁, h₂, h⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hs
  have hDom : U ≤ s.domain := h₁
  refine ⟨U, hU, X.{u}.homOfLE hDom ≫ s.hom, ?_⟩
  have htop : U ≤ (⊤ : X.{u}.Opens) := le_top
  change X.{u}.homOfLE hDom ≫ (s.hom ≫ π.{u}) =
    X.{u}.homOfLE htop ≫ (X.{u}.topIso.hom ≫ 𝟙 X.{u}) at h
  rw [Category.comp_id, Scheme.topIso_hom, X.{u}.homOfLE_ι htop] at h
  rw [Category.assoc]
  exact h

private lemma no_real_lift (f : Q.{u} →+* R.{u}) (hf : (f (gram.{u} 0 0)).down < 0)
    (g : Spec (.of R.{u}) ⟶ Y.{u}) (hg : g ≫ π.{u} = Spec.map (CommRingCat.ofHom f)) : False := by
  change Spec (.of R.{u}) ⟶ Spec (.of L.{u}) at g
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  change Spec.map φ ≫ Spec.map (CommRingCat.ofHom Q.{u}.val.toRingHom) = _ at hg
  rw [← Spec.map_comp] at hg
  have he := Spec.map_injective hg
  have h := congrArg (fun k : CommRingCat.of Q.{u} ⟶ CommRingCat.of R.{u} => k.hom (gram.{u} 0 0)) he
  change φ.hom ((A.{u} * A.{u}.transpose) 0 0) = f (gram.{u} 0 0) at h
  have hnn : 0 ≤ (φ.hom ((A.{u} * A.{u}.transpose) 0 0)).down := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, map_add, map_mul]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  exact (not_lt_of_ge (h ▸ hnn)) hf

private lemma no_section (s : X.{u}.RationalMap Y.{u})
    (hs : s.compHom π.{u} = Scheme.RationalMap.id X.{u}) : False := by
  obtain ⟨U, hU, g, hg⟩ := section_open s hs
  let : IsDomain L.{u} := IsLocalization.Away.isDomain (S := L.{u}) d_ne
  let : Nonempty X.{u} := (inferInstance : Nonempty (PrimeSpectrum Q.{u}))
  obtain ⟨x, hx⟩ := hU.nonempty
  have hB := PrimeSpectrum.isTopologicalBasis_basic_opens (R := Q.{u})
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ := hB.exists_subset_of_mem_open hx U.isOpen
  have ha : a ≠ 0 := by
    intro he
    exact (PrimeSpectrum.mem_basicOpen a (show PrimeSpectrum Q.{u} from x)).mp hxa
      (he ▸ Ideal.zero_mem _)
  obtain ⟨f, hfa, hf⟩ := negative_points a ha
  let e : Spec (.of R.{u}) ⟶ X.{u} := Spec.map (CommRingCat.ofHom f)
  have he : Set.range e ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    apply haU
    let y' : PrimeSpectrum R.{u} := y
    change PrimeSpectrum.comap f y' ∈ PrimeSpectrum.basicOpen a
    rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    have hy : y'.asIdeal = ⊥ := Ideal.eq_bot_of_prime y'.asIdeal
    simpa [hy] using hfa
  let l := IsOpenImmersion.lift U.ι e he
  apply no_real_lift f hf (l ≫ g)
  rw [Category.assoc, hg, IsOpenImmersion.lift_fac]

end
end OrientedGram

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412191.main) := by
  intro h
  obtain ⟨s, hs⟩ := @h (ULift ℝ) inferInstance
    ⟨fun hz => (two_ne_zero : (2 : ℝ) ≠ 0) (congrArg ULift.down hz)⟩ 2
  exact OrientedGram.no_section s hs
