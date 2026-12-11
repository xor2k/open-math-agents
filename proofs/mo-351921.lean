import OMAStatements.S_mo_351921

open MeasureTheory ProbabilityTheory OMA.S_mo_351921

namespace OMA.S_mo_351921.Helper

private lemma measurable_restrictField {A : Type*} (U : Set A) :
    Measurable (restrictField U) :=
  measurable_pi_lambda _ fun s => measurable_pi_apply s.1

private lemma kernelProps {Ω B : Type*} [MeasurableSpace Ω] [Fintype B]
    {S : B → Type*} [∀ b, Fintype (S b)]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ ψ : Ω → Field S} (hζ : Measurable ζ) (hψ : Measurable ψ)
    (h_indep : IndepFun ζ ψ P)
    (h_iindep : iIndepFun (fun b ω => ζ ω b) P)
    (K : (b : B) → ((S b → ℝ) × (S b → ℝ)) → ℝ)
    (hK : ∀ b, Measurable (K b)) :
    Measurable (globalKernel K) ∧
    Measurable (fun y => ∫ z, globalKernel K (z, y) ∂P.map ζ) ∧
    (∀ b, Measurable (fun y => ∫ z, K b (z, y) ∂P.map (fun ω => ζ ω b))) ∧
    (∀ b (y : Field S), (∫ z, K b (z b, y b) ∂P.map ζ) =
      ∫ z, K b (z, y b) ∂P.map (fun ω => ζ ω b)) ∧
    (∀ y, (∫ z, globalKernel K (z, y) ∂P.map ζ) =
      ∏ b, ∫ z, K b (z, y b) ∂P.map (fun ω => ζ ω b)) ∧
    (Integrable (fun ω => globalKernel K (ζ ω, ψ ω)) P →
      ∀ᵐ y ∂P.map ψ, Integrable (fun z => globalKernel K (z, y)) (P.map ζ)) := by
  have hblock (b : B) : Measurable (fun ω => ζ ω b) :=
    (measurable_pi_apply b).comp hζ
  have hGK : Measurable (globalKernel K) := by
    unfold globalKernel
    exact Finset.measurable_prod _ fun b _ =>
      (hK b).comp (((measurable_pi_apply b).comp measurable_fst).prodMk
        ((measurable_pi_apply b).comp measurable_snd))
  have : IsProbabilityMeasure (P.map ζ) := Measure.isProbabilityMeasure_map hζ.aemeasurable
  have : IsProbabilityMeasure (P.map ψ) := Measure.isProbabilityMeasure_map hψ.aemeasurable
  refine ⟨hGK, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hGK.stronglyMeasurable.integral_prod_left' (μ := P.map ζ)).measurable
  · intro b
    have : IsProbabilityMeasure (P.map (fun ω => ζ ω b)) :=
      Measure.isProbabilityMeasure_map (hblock b).aemeasurable
    exact ((hK b).stronglyMeasurable.integral_prod_left'
      (μ := P.map (fun ω => ζ ω b))).measurable
  · intro b y
    have hmap : (P.map ζ).map (fun z : Field S => z b) = P.map (fun ω => ζ ω b) :=
      Measure.map_map (measurable_pi_apply b) hζ
    rw [← hmap, integral_map (measurable_pi_apply b).aemeasurable
      ((hK b).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable]
  · intro y
    have hpi : P.map ζ = Measure.pi (fun b => P.map (fun ω => ζ ω b)) :=
      h_iindep.map_fun_eq_pi_map (fun b => (hblock b).aemeasurable)
    rw [hpi]
    exact integral_fintype_prod_eq_prod (fun b z => K b (z, y b))
  · intro hint
    have hmap : P.map (fun ω => (ζ ω, ψ ω)) = (P.map ζ).prod (P.map ψ) :=
      h_indep.map_prod_eq_prod_map_map hζ.aemeasurable hψ.aemeasurable
    have hint' : Integrable (globalKernel K) ((P.map ζ).prod (P.map ψ)) := by
      rw [← hmap]
      exact (integrable_map_measure hGK.aestronglyMeasurable
        (hζ.prodMk hψ).aemeasurable).mpr hint
    exact hint'.prod_left_ae

end OMA.S_mo_351921.Helper

open OMA.S_mo_351921.Helper in
theorem OMA.solution : type_of% @OMA.S_mo_351921.main := by
  intro Ω B _ _ S J _ _ T P _ ζ ψ F hζ hψ h_indep hG hcov
  have hcoord (b : B) (s : S b) : AEMeasurable (fun ω => ζ ω b s) P :=
    ((measurable_pi_apply s).comp ((measurable_pi_apply b).comp hζ)).aemeasurable
  have h_iindep : iIndepFun (fun b ω => ζ ω b) P :=
    hG.iIndepFun_of_covariance_eq_zero
      (X := fun b s ω => ζ ω b s) hcoord hcov
  refine ⟨?_, ?_⟩
  · intro hF
    have hf_ex : ∀ b i, ∃ f : (T b i → ℝ) → ℝ, Measurable f ∧
        ∀ ω, F b i ω = f (restrictField (T b i) ((ζ ω + ψ ω) b)) := by
      intro b i
      obtain ⟨f, hf_meas, hf_eq⟩ := (hF b i).exists_eq_measurable_comp
      exact ⟨f, hf_meas, fun ω => congrFun hf_eq ω⟩
    choose f hf_meas hf_eq using hf_ex
    have hbp : ∀ b, Measurable (blockProduct T f b) := by
      intro b
      unfold blockProduct
      exact Finset.measurable_prod _ fun i _ =>
        (hf_meas b i).comp (measurable_restrictField (T b i))
    have hfp : Measurable (fieldProduct (blockProduct T f)) := by
      unfold fieldProduct
      exact Finset.measurable_prod _ fun b _ => (hbp b).comp (measurable_pi_apply b)
    have hfp_eq (ω : Ω) :
        fieldProduct (blockProduct T f) (ζ ω + ψ ω) = ∏ b, ∏ i, F b i ω := by
      simp [fieldProduct, blockProduct, hf_eq]
    let K (b : B) (p : (S b → ℝ) × (S b → ℝ)) : ℝ :=
      blockProduct T f b (p.1 + p.2)
    have hK : ∀ b, Measurable (K b) := fun b =>
      (hbp b).comp (measurable_fst.add measurable_snd)
    obtain ⟨_, hglobal, hlocal, hmap, hprod, hslice⟩ :=
      kernelProps hζ hψ h_indep h_iindep K hK
    refine ⟨f, fun b i => ⟨hf_meas b i, hf_eq b i⟩, hfp, hfp_eq,
      hglobal, hlocal, hmap, hprod, ?_⟩
    intro hint
    apply hslice
    convert hint using 1
    ext ω
    exact hfp_eq ω
  · intro hF
    have hg_ex : ∀ b i, ∃ g : ((T b i → ℝ) × (T b i → ℝ)) → ℝ, Measurable g ∧
        ∀ ω, F b i ω = g (restrictField (T b i) (ζ ω b), restrictField (T b i) (ψ ω b)) := by
      intro b i
      obtain ⟨g, hg_meas, hg_eq⟩ := (hF b i).exists_eq_measurable_comp
      exact ⟨g, hg_meas, fun ω => congrFun hg_eq ω⟩
    choose g hg_meas hg_eq using hg_ex
    let K (b : B) (p : (S b → ℝ) × (S b → ℝ)) : ℝ :=
      ∏ i, g b i (restrictField (T b i) p.1, restrictField (T b i) p.2)
    have hK : ∀ b, Measurable (K b) := by
      intro b
      refine Finset.measurable_prod _ fun i _ => ?_
      exact (hg_meas b i).comp
        (((measurable_restrictField (T b i)).comp measurable_fst).prodMk
          ((measurable_restrictField (T b i)).comp measurable_snd))
    have hK_eq (b : B) (ω : Ω) : K b (ζ ω b, ψ ω b) = ∏ i, F b i ω := by
      simp [K, hg_eq]
    have hGK_eq (ω : Ω) : globalKernel K (ζ ω, ψ ω) = ∏ b, ∏ i, F b i ω := by
      simp [globalKernel, hK_eq]
    obtain ⟨hGK, hglobal, hlocal, hmap, hprod, hslice⟩ :=
      kernelProps hζ hψ h_indep h_iindep K hK
    refine ⟨K, fun b => ⟨hK b, hK_eq b⟩, hGK, hGK_eq,
      hglobal, hlocal, hmap, hprod, ?_⟩
    intro hint
    exact hslice (by rwa [funext hGK_eq])
