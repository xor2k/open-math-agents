import OMAStatements.S_mo_66279

open OMA.S_mo_66279
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_66279.main := by
  intro A _ I
  let P : Subring (A × A) :=
    ((Ideal.Quotient.mk I).comp (RingHom.fst A A)).eqLocus
      ((Ideal.Quotient.mk I).comp (RingHom.snd A A))
  let p₁ : CommRingCat.of P ⟶ CommRingCat.of A :=
    CommRingCat.ofHom ((RingHom.fst A A).comp P.subtype)
  let p₂ : CommRingCat.of P ⟶ CommRingCat.of A :=
    CommRingCat.ofHom ((RingHom.snd A A).comp P.subtype)
  have hp : p₁ ≫ q A I = p₂ ≫ q A I := by
    ext x
    exact x.property
  let l := pullback.lift p₁ p₂ hp
  refine ⟨Cofork.IsColimit.mk _
    (fun s => CommRingCat.ofHom (Ideal.Quotient.lift I s.π.hom (fun x hx => ?_)))
    ?_ ?_⟩
  · have heq : p₁ ≫ s.π = p₂ ≫ s.π := by
      calc
        p₁ ≫ s.π = l ≫ pullback.fst (q A I) (q A I) ≫ s.π := by
          rw [← Category.assoc, show l ≫ pullback.fst (q A I) (q A I) = p₁ from
            pullback.lift_fst p₁ p₂ hp]
        _ = l ≫ pullback.snd (q A I) (q A I) ≫ s.π := by rw [s.condition]
        _ = p₂ ≫ s.π := by
          rw [← Category.assoc, show l ≫ pullback.snd (q A I) (q A I) = p₂ from
            pullback.lift_snd p₁ p₂ hp]
    have hz : Ideal.Quotient.mk I x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    let a : P := ⟨(x, 0), by
      change Ideal.Quotient.mk I x = Ideal.Quotient.mk I 0
      rw [hz, map_zero]⟩
    have ha := congrArg (fun f : CommRingCat.of P ⟶ s.pt => f.hom a) heq
    change s.π.hom x = s.π.hom 0 at ha
    simpa only [map_zero] using ha
  · intro s
    ext x
    rfl
  · intro s m hm
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact congrArg (fun f : CommRingCat.of A ⟶ s.pt => f.hom x) hm
