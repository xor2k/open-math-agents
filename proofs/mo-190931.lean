import OMAStatements.S_mo_190931
open OMA.S_mo_190931
open scoped TensorProduct

universe u

lemma oma_lift_injective {A K : Type u} [CommRing A] [Field K]
    (p : Ideal A) (f : A →+* K) (h : RingHom.ker f = p) :
    Function.Injective (Ideal.Quotient.lift p f
      (fun _ ha => RingHom.mem_ker.mp (h.symm ▸ ha))) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply sub_eq_zero.mp
  rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← h]
  apply RingHom.mem_ker.mpr
  rw [map_sub, sub_eq_zero]
  simpa only [Ideal.Quotient.lift_mk] using hab

lemma oma_fraction_point {A : Type u} [CommRing A]
    (p : Ideal A) [p.IsPrime] :
    ∃ z : Point A, RingHom.ker z.map = p ∧
      ∀ x : Point A, RingHom.ker x.map = p →
        ∃ i : z.K →+* x.K, i.comp z.map = x.map := by
  let z : Point A :=
    { K := FractionRing (A ⧸ p)
      field := inferInstance
      map := (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp (Ideal.Quotient.mk p) }
  refine ⟨z, ?_, ?_⟩
  · change RingHom.ker ((algebraMap (A ⧸ p) (FractionRing (A ⧸ p))).comp
      (Ideal.Quotient.mk p)) = p
    rw [RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)]
    ext a
    exact Ideal.Quotient.eq_zero_iff_mem
  · intro x h
    let f : A ⧸ p →+* x.K :=
      Ideal.Quotient.lift p x.map (fun _ ha => RingHom.mem_ker.mp (h.symm ▸ ha))
    have hf : Function.Injective f := oma_lift_injective p x.map h
    let i : FractionRing (A ⧸ p) →+* x.K := IsFractionRing.lift hf
    refine ⟨i, ?_⟩
    ext a
    change IsFractionRing.lift hf (algebraMap (A ⧸ p) (FractionRing (A ⧸ p))
      (Ideal.Quotient.mk p a)) = x.map a
    rw [IsFractionRing.lift_algebraMap]
    rfl

lemma oma_target_of_source {A : Type u} [CommRing A]
    (x y : Point A) (h : commonSource x y) : commonTarget x y := by
  obtain ⟨z, i, j, hi, hj⟩ := h
  let : Algebra z.K x.K := i.toAlgebra
  let : Algebra z.K y.K := j.toAlgebra
  let T := x.K ⊗[z.K] y.K
  obtain ⟨m, hm⟩ := Ideal.exists_maximal T
  let : m.IsMaximal := hm
  let : Field (T ⧸ m) := Ideal.Quotient.field m
  let l : x.K →ₐ[z.K] T := Algebra.TensorProduct.includeLeft
  let r : y.K →ₐ[z.K] T := Algebra.TensorProduct.includeRight
  let q : T →+* T ⧸ m := Ideal.Quotient.mk m
  refine ⟨⟨T ⧸ m, (q.comp l.toRingHom).comp x.map⟩,
    q.comp l.toRingHom, q.comp r.toRingHom, rfl, ?_⟩
  ext a
  have ha : i (z.map a) = x.map a := DFunLike.congr_fun hi a
  have hb : j (z.map a) = y.map a := DFunLike.congr_fun hj a
  change q (r (y.map a)) = q (l (x.map a))
  rw [← ha, ← hb]
  change q (r (algebraMap z.K y.K (z.map a))) =
    q (l (algebraMap z.K x.K (z.map a)))
  rw [r.commutes, l.commutes]

theorem OMA.solution : type_of% @OMA.S_mo_190931.main := by
  classical
  intro A hA
  constructor
  · intro x y
    have hs : RingHom.ker x.map = RingHom.ker y.map → commonSource x y := by
      intro h
      let p := RingHom.ker x.map
      let : p.IsPrime := RingHom.ker_isPrime x.map
      obtain ⟨z, _, hz⟩ := oma_fraction_point p
      obtain ⟨i, hi⟩ := hz x rfl
      obtain ⟨j, hj⟩ := hz y h.symm
      exact ⟨z, i, j, hi, hj⟩
    constructor
    · refine ⟨?_, hs⟩
      rintro ⟨z, i, j, hi, hj⟩
      rw [← hi, ← hj, RingHom.ker_comp_of_injective _ i.injective,
        RingHom.ker_comp_of_injective _ j.injective]
    · refine ⟨?_, fun h => oma_target_of_source x y (hs h)⟩
      rintro ⟨z, i, j, hi, hj⟩
      calc
        RingHom.ker x.map = RingHom.ker (i.comp x.map) :=
          (RingHom.ker_comp_of_injective _ i.injective).symm
        _ = RingHom.ker (j.comp y.map) := by rw [hi, hj]
        _ = RingHom.ker y.map := RingHom.ker_comp_of_injective _ j.injective
  · let f : Quotient (kernelSetoid A) → PrimeSpectrum A :=
      Quotient.lift (fun x : Point A => ⟨RingHom.ker x.map, RingHom.ker_isPrime x.map⟩)
        (fun _ _ h => PrimeSpectrum.ext h)
    have hf : Function.Bijective f := by
      constructor
      · intro a b
        refine Quotient.inductionOn₂ a b ?_
        intro x y h
        apply Quotient.sound
        exact congrArg PrimeSpectrum.asIdeal h
      · intro p
        let : p.asIdeal.IsPrime := p.isPrime
        obtain ⟨z, hz, _⟩ := oma_fraction_point p.asIdeal
        exact ⟨Quotient.mk _ z, PrimeSpectrum.ext hz⟩
    exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩
