import OMAStatements.S_mo_115538

open Filter MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_115538.main := by
  intro Ω E mΩ hΩ hnonempty hE hSpace hComplete hCount hMeas hBorel P hP m
  dsimp only
  let _ : MeasurableSpace Ω := mΩ
  intro hm H D M hH hD hM hderiv hbound
  have hH_slice (t : ℝ) : Measurable (fun y => H (t, y)) :=
    hH.comp measurable_prodMk_left
  have hD_slice (t : ℝ) : Measurable (fun y => D (t, y)) :=
    hD.comp measurable_prodMk_left
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact (condExp_ae_eq_integral_condExpKernel hm
      (hM.mono' (hH_slice t).aestronglyMeasurable
        (Eventually.of_forall fun y => (hbound t y).1))).symm
  · intro t
    exact (condExp_ae_eq_integral_condExpKernel hm
      (hM.mono' (hD_slice t).aestronglyMeasurable
        (Eventually.of_forall fun y => (hbound t y).2))).symm
  · -- Integrability of the common envelope gives a single exceptional set.
    filter_upwards [hM.condExpKernel_ae (m := m)] with ω hMω
    intro t
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y => H (s, y)) (F' := fun s y => D (s, y))
      (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun s => (hH_slice s).aestronglyMeasurable)
      (hMω.mono' (hH_slice t).aestronglyMeasurable
        (Eventually.of_forall fun y => (hbound t y).1))
      (hD_slice t).aestronglyMeasurable
      (Eventually.of_forall fun y s _ => (hbound s y).2)
      hMω (Eventually.of_forall fun y s _ => hderiv s y)).2
  · intro u hu
    have huΩ : Measurable u := hu.mono hm le_rfl
    -- On the product of the conditioning and ambient σ-algebras, the joint law is diagonal.
    have hsame : ∀ᵐ ω ∂P, ∀ᵐ y ∂condExpKernel P m ω, u ω = u y := by
      apply ae_of_ae_trim hm
      refine Measure.ae_ae_of_ae_compProd (p := fun z : Ω × Ω => u z.1 = u z.2) ?_
      rw [compProd_trim_condExpKernel hm]
      have hdiag : Measurable[mΩ, m.prod mΩ] (Function.diag : Ω → Ω × Ω) :=
        (measurable_id'' hm).prodMk measurable_id
      have heq : MeasurableSet[m.prod mΩ] {z : Ω × Ω | u z.1 = u z.2} :=
        measurableSet_eq_fun (hu.comp (@measurable_fst Ω Ω m mΩ))
          (huΩ.comp (@measurable_snd Ω Ω m mΩ))
      have hdiag_ae := @Measurable.aemeasurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag P hdiag
      exact (ae_map_iff hdiag_ae heq).2
        (Eventually.of_forall fun _ => rfl)
    have hD_u : Integrable (fun y => D (u y, y)) P :=
      hM.mono' (hD.comp (huΩ.prodMk measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun y => (hbound (u y) y).2)
    refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel hm hD_u).symm
    filter_upwards [hsame] with ω hω
    exact integral_congr_ae (hω.mono fun y hy => by rw [hy])
