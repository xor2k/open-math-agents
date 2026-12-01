import OMAStatements.S_mo_434379

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

private noncomputable def cokernelOfDistinguished {T : Type*} [Category T]
    [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
    (S : Triangle T) (hS : S ∈ distTriang T) (hz : S.mor₃ = 0) :
    IsColimit (CokernelCofork.ofπ S.mor₂ (comp_distTriang_mor_zero₁₂ S hS)) := by
  letI : Epi S.mor₂ := S.epi₂ hS hz
  refine CokernelCofork.IsColimit.ofπ' _ _ (fun k hk => ?_)
  have h := S.yoneda_exact₂ hS k hk
  exact ⟨h.choose, h.choose_spec.symm⟩

private lemma isPushout_iff_cokernel {T : Type*} [Category T] [Preadditive T]
    {A B C D : T} [HasBinaryBiproduct C B]
    {f' : A ⟶ C} {g' : A ⟶ B} {g : C ⟶ D} {f : B ⟶ D}
    (w : f' ≫ g = g' ≫ f) :
    IsPushout f' g' g f ↔
      Nonempty (IsColimit (CokernelCofork.ofπ (biprod.desc g (-f))
        (show biprod.lift f' g' ≫ biprod.desc g (-f) = 0 by simp [w]))) := by
  constructor
  · intro h
    let : Epi (biprod.desc g (-f)) := by
      constructor
      intro W a b hab
      apply h.hom_ext
      · simpa using biprod.inl ≫= hab
      · simpa using biprod.inr ≫= hab
    refine ⟨CokernelCofork.IsColimit.ofπ' _ _ (fun k hk => ?_)⟩
    have he : f' ≫ biprod.inl ≫ k = g' ≫ (-(biprod.inr ≫ k)) := by
      rw [Preadditive.comp_neg, ← add_eq_zero_iff_eq_neg]
      simpa [biprod.lift_eq, Preadditive.add_comp, Category.assoc] using hk
    refine ⟨h.desc _ _ he, ?_⟩
    apply biprod.hom_ext'
    · simp
    · simp
  · rintro ⟨h⟩
    let : Epi (biprod.desc g (-f)) := Cofork.IsColimit.epi h
    refine IsPushout.mk' w ?_ ?_
    · intro W a b ha hb
      apply (cancel_epi (biprod.desc g (-f))).mp
      apply biprod.hom_ext' <;> simp [ha, hb]
    · intro W a b hab
      obtain ⟨d, hd⟩ :=
        CokernelCofork.IsColimit.desc' h (biprod.desc a (-b)) (by simp [hab])
      exact ⟨d, by simpa using biprod.inl ≫= hd, by simpa using biprod.inr ≫= hd⟩

theorem OMA.solution : type_of% @OMA.S_mo_434379.main := by
  intro T _ _ _ _ _ _ _ A B C D f' g' g f w
  let i := biprod.lift f' g'
  let p := biprod.desc g (-f)
  let S := Triangle.mk i p (0 : D ⟶ A⟦(1 : ℤ)⟧)
  change S ∈ distTriang T ↔ _
  constructor
  · intro hS
    let : Mono i := S.mono₁ hS rfl
    let : IsSplitMono i := isSplitMono_of_mono i
    refine ⟨(isPushout_iff_cokernel w).mpr ⟨cokernelOfDistinguished S hS rfl⟩, ?_⟩
    let r := retraction i
    refine ⟨biprod.inl ≫ r, biprod.inr ≫ r, ?_⟩
    simpa [i, biprod.lift_eq, Preadditive.add_comp, Category.assoc] using
      (show i ≫ r = 𝟙 A by simp [r])
  · rintro ⟨hP, r, s, hrs⟩
    have hr : i ≫ biprod.desc r s = 𝟙 A := by simpa [i] using hrs
    let : IsSplitMono i := ⟨⟨biprod.desc r s, hr⟩⟩
    obtain ⟨E, q, δ, hR⟩ := distinguished_cocone_triangle i
    let R := Triangle.mk i q δ
    have hz : R.mor₃ = 0 := R.mor₃_eq_zero_of_mono₁ hR (show Mono i by infer_instance)
    let hQ := cokernelOfDistinguished R hR hz
    obtain ⟨hD⟩ := (isPushout_iff_cokernel w).mp hP
    let e : E ≅ D := hQ.coconePointUniqueUpToIso hD
    have he : q ≫ e.hom = p :=
      hQ.comp_coconePointUniqueUpToIso_hom hD WalkingParallelPair.one
    refine isomorphic_distinguished R hR S (Triangle.isoMk R S (Iso.refl _) (Iso.refl _) e
      ?_ ?_ ?_).symm
    · change i ≫ 𝟙 _ = 𝟙 _ ≫ i
      simp
    · change q ≫ e.hom = 𝟙 _ ≫ p
      simpa using he
    · change R.mor₃ ≫ _ = e.hom ≫ 0
      simp [hz]
      rfl
