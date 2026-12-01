import OMAStatements.S_mo_288073

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_288073.main := by
  intro B L E q z hz e
  let U : L.Opens := ⟨(Set.range z)ᶜ, (z.isClosedEmbedding.isClosed_range).isOpen_compl⟩
  let g : U.toScheme ⟶ B := U.ι ≫ q
  refine ⟨pullback e g, pullback.fst e g, pullback.snd e g ≫ U.ι, ?_, ?_, ?_⟩
  · rw [Category.assoc]
    exact pullback.condition
  · intro x
    rw [Scheme.Hom.comp_apply]
    exact (pullback.snd e g x).property
  · intro T a b hab hb
    have hRange : Set.range b ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x, rfl⟩
      exact hb x
    let bU := IsOpenImmersion.lift U.ι b hRange
    have hbU : bU ≫ U.ι = b := IsOpenImmersion.lift_fac U.ι b hRange
    have hCompat : a ≫ e = bU ≫ g := by
      rw [show g = U.ι ≫ q from rfl, ← Category.assoc, hbU]
      exact hab
    refine ⟨pullback.lift a bU hCompat, ⟨pullback.lift_fst _ _ _, ?_⟩, ?_⟩
    · rw [← Category.assoc, pullback.lift_snd, hbU]
    · rintro h ⟨hr, hs⟩
      apply pullback.hom_ext
      · rw [hr, pullback.lift_fst]
      · rw [pullback.lift_snd, ← cancel_mono U.ι, Category.assoc, hs, hbU]
