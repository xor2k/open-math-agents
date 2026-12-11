import OMAStatements.S_mo_507272

namespace OMA.SyzygyProof

open OMA.S_mo_507272 LinearMap
open scoped DirectSum

section Quotient

variable {R P : Type} [Ring R] [AddCommGroup P] [Module R P]

private theorem separates_iff (N : Submodule R P) (t : Module.End R P)
    (e : Module.End R (P ⧸ N)) (h : ∀ x, N.mkQ (t x) = e (N.mkQ x)) :
    separates N t ↔ e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  classical
  have hm (x : P) : x ∈ N ↔ N.mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero N).symm
  have hp (x : P) (hx : x ∈ N) : t x ∈ N := by
    rw [hm, h, (hm x).mp hx, map_zero]
  have hidem : (∀ x, t (t x) - t x ∈ N) ↔ e * e = e := by
    simp only [hm, map_sub, sub_eq_zero, h, DFunLike.ext_iff, Module.End.mul_apply]
    exact (N.mkQ_surjective.forall (p := fun y => e (e y) = e y)).symm
  have hzero : (∃ x, t x ∉ N) ↔ e ≠ 0 := by
    simp only [hm, h, ne_eq, ← not_forall, DFunLike.ext_iff, LinearMap.zero_apply]
    exact not_congr (N.mkQ_surjective.forall (p := fun y => e y = 0)).symm
  have hone : (∃ x, t x - x ∉ N) ↔ e ≠ 1 := by
    simp only [hm, map_sub, sub_eq_zero, h, ne_eq, ← not_forall, DFunLike.ext_iff,
      Module.End.one_apply]
    exact not_congr (N.mkQ_surjective.forall (p := fun y => e y = y)).symm
  rw [separates, hidem, hzero, hone, and_iff_right hp]

private theorem quotient_test [Module.Projective R P] (N : Submodule R P) :
    ¬unsplit R (P ⧸ N) ↔ ∃ t : Module.End R P, separates N t := by
  classical
  unfold unsplit
  push Not
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨t, ht⟩ := Module.projective_lifting_property N.mkQ (e.comp N.mkQ) N.mkQ_surjective
    exact ⟨t, (separates_iff N t e (LinearMap.congr_fun ht)).2 he⟩
  · rintro ⟨t, ht⟩
    let e := N.mapQ N t ht.1
    exact ⟨e, (separates_iff N t e (fun _ => rfl)).1 ht⟩

private theorem projective_criterion (R : Type) [Ring R] :
    preservesSyzygies R ↔ projectiveTest R := by
  classical
  constructor
  · intro h P _ _ _ _ N hs hn hd
    exact (quotient_test N).1 fun hq => hd (h P N hs hn hq)
  · intro h P _ _ _ _ N hs hn hq
    by_contra hd
    exact (quotient_test N).2 (h P N hs hn hd) hq

end Quotient

section Cyclic

variable {R M C : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup C] [Module R C]

private theorem cyclic_of_retract (hM : Indecomposable R M) (r : M →ₗ[R] C)
    (s : C →ₗ[R] M) (hrs : Function.LeftInverse r s)
    {x : M} (hx : r x ≠ 0) (f : R →ₗ[R] C) (hf : Function.Surjective f) :
    ∃ g : R →ₗ[R] M, Function.Surjective g := by
  have hp : IsProj (range s) (s.comp r) := by
    refine ⟨fun y => ⟨r y, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact congrArg s (hrs z)
  have hs : range s ≠ ⊥ := by
    intro h
    have hz := range_eq_bot.mp h
    have hz' := hrs (r x)
    exact hx (by simpa [hz] using hz'.symm)
  have hinj := ker_eq_bot.mp ((hM.2 _ _ hp.isCompl).resolve_left hs)
  refine ⟨s.comp f, fun y => ?_⟩
  obtain ⟨a, ha⟩ := hf (r y)
  refine ⟨a, hinj ?_⟩
  change s (r (s (f a))) = s (r y)
  rw [ha, hrs (r y)]

private theorem cyclic_of_indecomposable [IsDomain R] [IsPrincipalIdealRing R]
    [Module.Finite R M] (hM : Indecomposable R M) :
    ∃ f : R →ₗ[R] M, Function.Surjective f := by
  classical
  obtain ⟨n, ι, _, p, _, k, ⟨e⟩⟩ := Module.equiv_free_prod_directSum R M
  let C : ι → Type := fun i => R ⧸ Submodule.span R {p i ^ k i}
  change M ≃ₗ[R] (Fin n →₀ R) × (⨁ i, C i) at e
  obtain ⟨x, hx⟩ := (nontrivial_iff_exists_ne (0 : M)).mp hM.1
  by_cases h : (e x).1 = 0
  · obtain ⟨i, hi⟩ : ∃ i : ι, (e x).2 i ≠ 0 := by
      by_contra! hz
      apply hx
      apply e.injective
      rw [map_zero]
      exact Prod.ext h (DFinsupp.ext fun i => hz i)
    exact cyclic_of_retract hM
      ((DirectSum.component R ι C i).comp ((snd R _ _).comp e.toLinearMap))
      (e.symm.toLinearMap.comp ((inr R _ _).comp (DirectSum.lof R ι C i)))
      (fun z => by simp [DirectSum.component.lof_self]) hi
      (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  · obtain ⟨i, hi⟩ : ∃ i : Fin n, (e x).1 i ≠ 0 := by
      by_contra! hz
      exact h (Finsupp.ext fun i => hz i)
    exact cyclic_of_retract hM
      ((Finsupp.lapply i).comp ((fst R _ _).comp e.toLinearMap))
      (e.symm.toLinearMap.comp ((inl R _ _).comp (Finsupp.lsingle i)))
      (fun z => by simp) hi LinearMap.id Function.surjective_id

end Cyclic

section Covers

variable {R M P Q : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

private theorem surjective_of_cover_comp {f : P →ₗ[R] M} (hf : IsProjectiveCover f)
    (u : Q →ₗ[R] P) (hu : Function.Surjective (f.comp u)) : Function.Surjective u :=
  range_eq_top.mp (hf.minimal (range u) (by rw [← range_comp, range_eq_top.mpr hu]))

private theorem cover_injective [Module.Projective R M] {f : P →ₗ[R] M}
    (hf : IsProjectiveCover f) : Function.Injective f := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (range_eq_top.mpr hf.surjective)
  have hsurj := surjective_of_cover_comp hf s (hs.symm ▸ Function.surjective_id)
  have h₁ : Function.LeftInverse f s := LinearMap.congr_fun hs
  have h₂ : Function.LeftInverse s f := h₁.rightInverse_of_surjective hsurj
  exact h₂.injective

private theorem covers_equiv {f : P →ₗ[R] M} {g : Q →ₗ[R] M}
    (hf : IsProjectiveCover f) (hg : IsProjectiveCover g) :
    ∃ e : P ≃ₗ[R] Q, g.comp e.toLinearMap = f := by
  let _ : Module.Projective R P := hf.projective
  let _ : Module.Projective R Q := hg.projective
  obtain ⟨u, hu⟩ := Module.projective_lifting_property g f hg.surjective
  have hc : IsProjectiveCover u := by
    refine ⟨hf.projective, surjective_of_cover_comp hg u (hu.symm ▸ hf.surjective), ?_⟩
    intro S hS
    apply hf.minimal
    rw [← hu, Submodule.map_comp, hS, Submodule.map_top, range_eq_top.mpr hg.surjective]
  exact ⟨LinearEquiv.ofBijective u ⟨cover_injective hc, hc.surjective⟩, hu⟩

private theorem local_sup [IsLocalRing R] {S T : Submodule R R} (h : S ⊔ T = ⊤) :
    S = ⊤ ∨ T = ⊤ := by
  by_contra! hne
  have hb : S ⊔ T ≤ IsLocalRing.maximalIdeal R :=
    sup_le (IsLocalRing.le_maximalIdeal hne.1) (IsLocalRing.le_maximalIdeal hne.2)
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_unique (h ▸ hb))

private theorem cover_of_surjective [IsLocalRing R] (hM : Nontrivial M)
    {f : R →ₗ[R] M} (hf : Function.Surjective f) : IsProjectiveCover f := by
  refine ⟨inferInstance, hf, fun S hS => ?_⟩
  have hs := (map_eq_top_iff (range_eq_top.mpr hf)).mp hS
  refine (local_sup hs).resolve_right (fun hk => ?_)
  obtain ⟨y, hy⟩ := (nontrivial_iff_exists_ne (0 : M)).mp hM
  obtain ⟨x, rfl⟩ := hf y
  exact hy (LinearMap.congr_fun (ker_eq_top.mp hk) x)

private theorem indecomposable_of_equiv_ring [IsLocalRing R]
    (e : M ≃ₗ[R] R) : Indecomposable R M := by
  refine ⟨e.symm.injective.nontrivial, fun S T h => ?_⟩
  let o := Submodule.orderIsoMapComap e
  have hc := o.isCompl_iff.mp h
  rcases local_sup hc.sup_eq_top with hS | hT
  · have hb : o T = ⊥ := by simpa [hS] using hc.inf_eq_bot
    exact Or.inr (o.injective (hb.trans o.map_bot.symm))
  · have hb : o S = ⊥ := by simpa [hT] using hc.inf_eq_bot
    exact Or.inl (o.injective (hb.trans o.map_bot.symm))

private theorem dvr_covers [IsDomain R] [IsDiscreteValuationRing R] [Module.Finite R M]
    (hM : Indecomposable R M) :
    (∃ f : R →ₗ[R] M, IsProjectiveCover f) ∧
      ∀ (P : Type) [AddCommGroup P] [Module R P] (f : P →ₗ[R] M), IsProjectiveCover f →
        (ker f = ⊥ ∨ Nonempty (ker f ≃ₗ[R] R)) ∧
        (ker f = ⊥ ∨ Indecomposable R (ker f)) ∧
        ∀ (Q : Type) [AddCommGroup Q] [Module R Q] (g : Q →ₗ[R] ker f),
          IsProjectiveCover g → ker g = ⊥ := by
  obtain ⟨f₀, hf₀⟩ := cyclic_of_indecomposable hM
  have hc₀ := cover_of_surjective hM.1 hf₀
  refine ⟨⟨f₀, hc₀⟩, fun P _ _ f hf => ?_⟩
  obtain ⟨e, he⟩ := covers_equiv hc₀ hf
  have hm : (ker f₀).map e.toLinearMap = ker f := by
    rw [← he, ker_comp, Submodule.map_comap_eq_of_surjective e.surjective]
  by_cases hk : ker f₀ = ⊥
  · have hb : ker f = ⊥ := by simpa [hk] using hm.symm
    let _ : Subsingleton (ker f) := Submodule.subsingleton_iff_eq_bot.mpr hb
    exact ⟨Or.inl hb, Or.inl hb, fun Q _ _ g hg => ker_eq_bot.mpr (cover_injective hg)⟩
  · let e' : ker f ≃ₗ[R] R :=
      ((Ideal.isoBaseOfIsPrincipal hk).trans (e.ofSubmodules _ _ hm)).symm
    let _ : Module.Projective R (ker f) := Module.Projective.of_equiv e'.symm
    exact ⟨Or.inr ⟨e'⟩, Or.inr (indecomposable_of_equiv_ring e'),
      fun Q _ _ g hg => ker_eq_bot.mpr (cover_injective hg)⟩

end Covers
end OMA.SyzygyProof

theorem OMA.solution : type_of% @OMA.S_mo_507272.main := by
  constructor
  · intro K A _ _ _ _
    exact OMA.SyzygyProof.projective_criterion Aᵐᵒᵖ
  · intro R M _ _ _ _ _ _ hM
    exact OMA.SyzygyProof.dvr_covers hM
