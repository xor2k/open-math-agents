import OMAStatements.S_mo_177489

open CategoryTheory InnerProductSpace
open scoped InnerProductSpace

private theorem mono_splits_of_module_equivalence {R : Type} [Ring R]
    (e : ModuleCat.{0} ℂ ≌ ModuleCat.{0} R) {X Y : ModuleCat.{0} R}
    (f : X ⟶ Y) [Mono f] : ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  let g := e.inverse.map f
  have : Mono g := inferInstanceAs (Mono (e.inverse.map f))
  obtain ⟨s, hs⟩ := g.hom.exists_leftInverse_of_injective (ModuleCat.ker_eq_bot_of_mono g)
  let r : Y ⟶ X := e.inverse.preimage (ModuleCat.ofHom s)
  refine ⟨r, e.inverse.map_injective ?_⟩
  rw [Functor.map_comp, CategoryTheory.Functor.map_id]
  change g ≫ e.inverse.map (e.inverse.preimage (ModuleCat.ofHom s)) = 𝟙 _
  rw [Functor.map_preimage]
  exact ModuleCat.hom_ext hs

private theorem no_module_equivalence {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u : H) (hu : u ≠ 0) (hH : ¬ FiniteDimensional ℂ H) :
    ¬ Nonempty (ModuleCat.{0} ℂ ≌ ModuleCat.{0} (H →L[ℂ] H)) := by
  rintro ⟨e⟩
  let R := H →L[ℂ] H
  -- The finite-rank operators form a left ideal of the operator ring.
  let I : Ideal R :=
    { carrier := {T | T.toLinearMap.HasFiniteRange}
      zero_mem' := LinearMap.HasFiniteRange.zero
      add_mem' := fun hT hS => LinearMap.HasFiniteRange.add hT hS
      smul_mem' := fun T _ hS => LinearMap.HasFiniteRange.comp_left hS T.toLinearMap }
  have hrankOne (y : H) : rankOne ℂ u y ∈ I := by
    change (rankOne ℂ u y).toLinearMap.HasFiniteRange
    rw [rankOne_def']
    exact LinearMap.HasFiniteRange.comp_right
      (LinearMap.HasFiniteRange.of_finite_dom (f := (ContinuousLinearMap.toSpanSingleton ℂ u).toLinearMap))
      (innerSL ℂ y).toLinearMap
  let f : ModuleCat.of R I ⟶ ModuleCat.of R R := ModuleCat.ofHom I.subtype
  have : Mono f := (ModuleCat.mono_iff_ker_eq_bot f).2 I.ker_subtype
  obtain ⟨r, hr⟩ := mono_splits_of_module_equivalence e f
  let p : R := (r (1 : R)).val
  -- A retraction would make its value at the identity a right identity on the ideal.
  have hp (T : I) : T.val * p = T.val := by
    have hretract : r (T : R) = T := by
      exact congrArg (fun h : ModuleCat.of R I ⟶ ModuleCat.of R I => h T) hr
    have hsmul := r.hom.map_smul (T : R) (1 : R)
    change r ((T : R) * 1) = (T : R) • r (1 : R) at hsmul
    rw [mul_one, hretract] at hsmul
    exact (congrArg Subtype.val hsmul).symm
  have hp_one : p = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    have h := congrArg (fun T : R => T x) (hp ⟨rankOne ℂ u y, hrankOne y⟩)
    exact smul_left_injective ℂ hu h
  have hp_finite : p.toLinearMap.HasFiniteRange := (r (1 : R)).property
  rw [hp_one] at hp_finite
  change (LinearMap.id : H →ₗ[ℂ] H).HasFiniteRange at hp_finite
  have htop : (⊤ : Submodule ℂ H).FG := by
    simpa [LinearMap.HasFiniteRange] using hp_finite
  exact hH (Module.finite_def.2 htop)

theorem OMA.solution : type_of% @OMA.S_mo_177489.main := by
  let H : Type := lp (fun _ : ℕ => ℂ) 2
  let e : ℕ → H := fun n => lp.single 2 n (1 : ℂ)
  have he : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(lp.single 2 i (1 : ℂ) : H), (lp.single 2 j (1 : ℂ) : H)⟫_ℂ = _
    rw [lp.inner_single_left (G := fun _ : ℕ => ℂ)]
    by_cases h : i = j
    · subst j
      simp
    · rw [lp.single_apply_ne _ _ _ h, inner_zero_right, if_neg h]
  have hu : e 0 ≠ 0 := by
    intro h
    simpa [h] using he.norm_eq_one 0
  have hH : ¬ FiniteDimensional ℂ H := by
    intro h
    exact Module.Finite.not_linearIndependent_of_infinite e he.linearIndependent
  refine ⟨H, inferInstance, inferInstance, inferInstance, fun x y => rankOne ℂ x y,
    fun _ _ _ => rfl, ?_, ?_, no_module_equivalence (e 0) hu hH⟩
  · intro T hT
    apply ContinuousLinearMap.ext
    intro x
    have h := hT x (e 0)
    rw [ContinuousLinearMap.mul_def, comp_rankOne, rankOne_eq_zero] at h
    exact h.resolve_right hu
  · intro c hc
    exact (mul_eq_zero.mp (hc (e 0) (e 0))).resolve_right ((inner_self_ne_zero (𝕜 := ℂ)).2 hu)
