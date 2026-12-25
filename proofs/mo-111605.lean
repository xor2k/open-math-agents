import OMAStatements.S_mo_111605

universe v

open OMA.S_mo_111605

namespace P111605

variable {R S T : Type v} [CommRing R] [CommRing S] [CommRing T]

lemma push_single (φ : R →+* S) (p : PrimeSpectrum S) (n : ℤ) :
    push φ (Finsupp.single p n) =
      Finsupp.single (⟨p.asIdeal.comap φ, inferInstance⟩ : PrimeSpectrum R)
        ((degree φ p : ℤ) * n) := by
  simp [push, Finsupp.liftAddHom_apply_single]

lemma points (R : Type v) [CommRing R] : ∃ e : Quot (Extends (R := R)) ≃ PrimeSpectrum R,
    ∀ x : FieldPoint R, (e (Quot.mk _ x)).asIdeal = RingHom.ker x.hom := by
  let f : Quot (Extends (R := R)) → PrimeSpectrum R :=
    Quot.lift (fun x => ⟨RingHom.ker x.hom, RingHom.ker_isPrime _⟩) (by
      rintro x y ⟨ι, h⟩
      apply PrimeSpectrum.ext
      change RingHom.ker x.hom = RingHom.ker y.hom
      rw [← h]
      ext r
      simp [RingHom.mem_ker, map_eq_zero])
  let g : PrimeSpectrum R → Quot (Extends (R := R)) := fun p =>
    Quot.mk _ { K := p.asIdeal.ResidueField, hom := algebraMap R p.asIdeal.ResidueField }
  have fg : ∀ p, f (g p) = p := fun p =>
    PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField p.asIdeal)
  have gf : ∀ q, g (f q) = q := by
    intro q
    induction q using Quot.ind with
    | mk x =>
      apply Quot.sound
      let I : Ideal R := RingHom.ker x.hom
      have : I.IsPrime := RingHom.ker_isPrime _
      let h1 : (R ⧸ I) →+* x.K := Ideal.Quotient.lift I x.hom (fun a ha => ha)
      have inj : Function.Injective h1 := by
        apply RingHom.lift_injective_of_ker_le_ideal
        exact le_rfl
      refine ⟨IsFractionRing.lift (K := I.ResidueField) inj, ?_⟩
      ext r
      change IsFractionRing.lift (K := I.ResidueField) inj (algebraMap R I.ResidueField r) = x.hom r
      rw [IsScalarTower.algebraMap_apply R (R ⧸ I) I.ResidueField,
        IsFractionRing.lift_algebraMap]
      rfl
  exact ⟨⟨f, g, gf, fg⟩, fun x => rfl⟩

lemma degree_surj (φ : R →+* S) (hφ : Function.Surjective φ) (p : PrimeSpectrum S) :
    degree φ p = 1 := by
  unfold degree
  letI := (Ideal.ResidueField.map (p.asIdeal.comap φ) p.asIdeal φ rfl).toAlgebra
  have surj : Function.Surjective
      (algebraMap (p.asIdeal.comap φ).ResidueField p.asIdeal.ResidueField) := by
    intro z
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := S ⧸ p.asIdeal) z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, rfl⟩ := hφ a
    obtain ⟨b, rfl⟩ := hφ b
    refine ⟨algebraMap R _ a / algebraMap R _ b, ?_⟩
    change Ideal.ResidueField.map (p.asIdeal.comap φ) p.asIdeal φ rfl _ = _
    rw [map_div₀, Ideal.ResidueField.map_algebraMap, Ideal.ResidueField.map_algebraMap]
    rfl
  let e := AlgEquiv.ofBijective (Algebra.ofId (p.asIdeal.comap φ).ResidueField
    p.asIdeal.ResidueField) ⟨(algebraMap (p.asIdeal.comap φ).ResidueField
      p.asIdeal.ResidueField).injective, surj⟩
  rw [← e.toLinearEquiv.finrank_eq, Module.finrank_self]

lemma degree_comp (φ : R →+* S) (ψ : S →+* T) (p : PrimeSpectrum T) :
    degree (ψ.comp φ) p =
      degree φ ⟨p.asIdeal.comap ψ, inferInstance⟩ * degree ψ p := by
  unfold degree
  let I0 := (p.asIdeal.comap ψ).comap φ
  let I1 := p.asIdeal.comap ψ
  let f1 : I0.ResidueField →+* I1.ResidueField := Ideal.ResidueField.map I0 I1 φ rfl
  let f2 : I1.ResidueField →+* p.asIdeal.ResidueField := Ideal.ResidueField.map I1 p.asIdeal ψ rfl
  letI : Algebra I0.ResidueField I1.ResidueField := f1.toAlgebra
  letI : Algebra I1.ResidueField p.asIdeal.ResidueField := f2.toAlgebra
  letI : Algebra I0.ResidueField p.asIdeal.ResidueField := (f2.comp f1).toAlgebra
  haveI : IsScalarTower I0.ResidueField I1.ResidueField p.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e : Ideal.ResidueField.map I0 p.asIdeal (ψ.comp φ) rfl = f2.comp f1 := by
    apply Ideal.ResidueField.ringHom_ext
    ext r
    change Ideal.ResidueField.map I0 p.asIdeal (ψ.comp φ) rfl (algebraMap R I0.ResidueField r) =
      f2 (f1 (algebraMap R I0.ResidueField r))
    have a1 : f1 (algebraMap R I0.ResidueField r) = algebraMap S I1.ResidueField (φ r) :=
      Ideal.ResidueField.map_algebraMap I0 I1 φ rfl r
    have a2 : f2 (algebraMap S I1.ResidueField (φ r)) =
        algebraMap T p.asIdeal.ResidueField (ψ (φ r)) :=
      Ideal.ResidueField.map_algebraMap I1 p.asIdeal ψ rfl (φ r)
    rw [a1, a2]
    exact Ideal.ResidueField.map_algebraMap I0 p.asIdeal (ψ.comp φ) rfl r
  change (letI := (Ideal.ResidueField.map I0 p.asIdeal (ψ.comp φ) rfl).toAlgebra
          Module.finrank I0.ResidueField p.asIdeal.ResidueField) = _
  rw [e]
  exact (Module.finrank_mul_finrank I0.ResidueField I1.ResidueField p.asIdeal.ResidueField).symm

lemma push_comp (φ : R →+* S) (ψ : S →+* T) : push (ψ.comp φ) = (push φ).comp (push ψ) := by
  refine Finsupp.addHom_ext fun p n => ?_
  rw [AddMonoidHom.comp_apply, push_single, push_single, push_single, degree_comp]
  congr 1
  push_cast
  ring

lemma push_surj (φ : R →+* S) (hφ : Function.Surjective φ) : Function.Injective (push φ) := by
  let c : PrimeSpectrum S → PrimeSpectrum R := fun p => ⟨p.asIdeal.comap φ, inferInstance⟩
  have inj : Function.Injective c := by
    intro p q h
    apply PrimeSpectrum.ext
    exact Ideal.comap_injective_of_surjective φ hφ (congrArg PrimeSpectrum.asIdeal h)
  have e : push φ = Finsupp.mapDomain.addMonoidHom c := by
    refine Finsupp.addHom_ext fun p n => ?_
    rw [push_single, degree_surj φ hφ]
    simp [c]
  rw [e]
  exact Finsupp.mapDomain_injective inj

lemma push_id (R : Type v) [CommRing R] : push (RingHom.id R) = AddMonoidHom.id _ := by
  refine Finsupp.addHom_ext fun p n => ?_
  rw [push_single, degree_surj (RingHom.id R) Function.surjective_id]
  simp

end P111605

theorem OMA.solution : type_of% @OMA.S_mo_111605.main :=
  ⟨P111605.points, P111605.push_id, fun _ _ _ _ _ _ φ ψ => P111605.push_comp φ ψ,
    fun _ _ _ _ φ h => ⟨P111605.degree_surj φ h, P111605.push_surj φ h⟩⟩
