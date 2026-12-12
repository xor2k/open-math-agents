import OMAStatements.S_mo_486561
import Mathlib.Probability.Kernel.Composition.MeasureComp

open MeasureTheory ProbabilityTheory Set

namespace OMA.Mo486561

variable {W S : Type} [MeasurableSpace W] [MeasurableSpace S] [StandardBorelSpace S]

private theorem diagonal :
    MeasurableSet {p : S × S | p.1 = p.2} :=
  measurableSet_eq_fun measurable_fst measurable_snd

private theorem eq_on_fibers (ν : Measure W) [SFinite ν]
    (κ η : Kernel W S) [IsMarkovKernel κ] [IsMarkovKernel η]
    (h : (ν ⊗ₘ Kernel.prod κ η) {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) :
    ∀ᵐ w ∂ν, ∀ᵐ p ∂(Kernel.prod κ η) w, p.1 = p.2 :=
  (Measure.ae_compProd_iff (measurable_snd (diagonal (S := S)))).mp (ae_iff.mpr h)

private theorem law (μ₁ μ₂ : Measure (W × S)) [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [Nonempty S] (hm : μ₁.fst = μ₂.fst)
    (h : (μ₁.fst ⊗ₘ Kernel.prod μ₁.condKernel μ₂.condKernel)
        {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) : μ₁ = μ₂ := by
  have he : μ₁.condKernel =ᵐ[μ₁.fst] μ₂.condKernel := by
    filter_upwards [eq_on_fibers μ₁.fst μ₁.condKernel μ₂.condKernel h] with w hw
    have hh : ((Kernel.prod μ₁.condKernel μ₂.condKernel) w).map Prod.fst =
        ((Kernel.prod μ₁.condKernel μ₂.condKernel) w).map Prod.snd :=
      Measure.map_congr hw
    rwa [← Kernel.fst_apply, ← Kernel.snd_apply, Kernel.fst_prod, Kernel.snd_prod] at hh
  calc
    μ₁ = μ₁.fst ⊗ₘ μ₁.condKernel := (μ₁.disintegrate μ₁.condKernel).symm
    _ = μ₁.fst ⊗ₘ μ₂.condKernel := Measure.compProd_congr he
    _ = μ₂ := by rw [hm, Measure.disintegrate]

private theorem exists_dirac (κ : Kernel W S) [IsMarkovKernel κ] (w : W)
    (hw : (Kernel.prod κ κ) w {p : S × S | p.1 ≠ p.2} = 0) :
    ∃ x, κ w = Measure.dirac x := by
  have ha : ∀ᵐ p ∂(Kernel.prod κ κ) w, p.1 = p.2 := ae_iff.mpr hw
  rw [Kernel.prod_apply] at ha
  obtain ⟨x, hx⟩ := ((Measure.ae_prod_iff_ae_ae diagonal).mp ha).exists
  have he : (fun y : S => y) =ᵐ[κ w] (fun _ => x) := hx.mono fun _ hy => hy.symm
  exact ⟨x, by simpa [Measure.map_id', Measure.map_const] using Measure.map_congr he⟩

private theorem measurable_choice [Nonempty S] (κ : Kernel W S) [IsMarkovKernel κ] :
    ∃ F : W → S, Measurable F ∧
      ∀ w, (Kernel.prod κ κ) w {p : S × S | p.1 ≠ p.2} = 0 →
        κ w = Measure.dirac (F w) := by
  classical
  let G := {w : W | (Kernel.prod κ κ) w {p : S × S | p.1 ≠ p.2} = 0}
  have hG : MeasurableSet G :=
    measurableSet_eq_fun ((Kernel.prod κ κ).measurable_coe diagonal.compl) measurable_const
  have hex (w : W) (hw : w ∈ G) : ∃ x, κ w = Measure.dirac x := exists_dirac κ w hw
  let x₀ : S := Classical.choice inferInstance
  let F (w : W) : S := if hw : w ∈ G then (hex w hw).choose else x₀
  have hd (w : W) (hw : w ∈ G) : κ w = Measure.dirac (F w) := by
    simpa [F, hw] using (hex w hw).choose_spec
  refine ⟨F, ?_, hd⟩
  intro t ht
  have hm : MeasurableSet {w | κ w t = 1} :=
    measurableSet_eq_fun (κ.measurable_coe ht) measurable_const
  have he : F ⁻¹' t = (G ∩ {w | κ w t = 1}) ∪ (Gᶜ ∩ (fun _ : W => x₀) ⁻¹' t) := by
    ext w
    by_cases hw : w ∈ G
    · simp [hw, hd w hw, Measure.dirac_apply' _ ht, Set.indicator]
    · simp [F, hw]
  rw [he]
  exact (hG.inter hm).union (hG.compl.inter (ht.preimage measurable_const))

private theorem strong [Nonempty S] (μ : Measure (W × S)) [IsProbabilityMeasure μ]
    (h : (μ.fst ⊗ₘ Kernel.prod μ.condKernel μ.condKernel)
        {p : W × (S × S) | p.2.1 ≠ p.2.2} = 0) :
    ∃ F : W → S, Measurable F ∧
      μ {p : W × S | p.2 ≠ F p.1} = 0 ∧
      μ = μ.fst.map (fun w => (w, F w)) ∧
      (∀ F' : W → S, Measurable F' →
        μ = μ.fst.map (fun w => (w, F' w)) → F' =ᵐ[μ.fst] F) := by
  obtain ⟨F, hF, hd⟩ := measurable_choice μ.condKernel
  have he : μ.condKernel =ᵐ[μ.fst] Kernel.deterministic F hF := by
    filter_upwards [eq_on_fibers μ.fst μ.condKernel μ.condKernel h] with w hw
    rw [Kernel.deterministic_apply]
    exact hd w (ae_iff.mp hw)
  have hmap : μ = μ.fst.map (fun w => (w, F w)) := by
    calc
      μ = μ.fst ⊗ₘ μ.condKernel := (μ.disintegrate μ.condKernel).symm
      _ = μ.fst ⊗ₘ Kernel.deterministic F hF := Measure.compProd_congr he
      _ = _ := Measure.compProd_deterministic hF
  have hgraph : MeasurableSet {p : W × S | p.2 = F p.1} :=
    measurableSet_eq_fun measurable_snd (hF.comp measurable_fst)
  have hFmap : Measurable (fun w : W => (w, F w)) := measurable_id.prodMk hF
  have hg : ∀ᵐ p ∂μ, p.2 = F p.1 := by
    rw [hmap, ae_map_iff hFmap.aemeasurable hgraph]
    exact Filter.Eventually.of_forall fun _ => rfl
  refine ⟨F, hF, ae_iff.mp hg, hmap, ?_⟩
  intro F' hF' hmap'
  have hF'map : Measurable (fun w : W => (w, F' w)) := measurable_id.prodMk hF'
  rwa [hmap', ae_map_iff hF'map.aemeasurable hgraph] at hg

end OMA.Mo486561

theorem OMA.solution : type_of% @OMA.S_mo_486561.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W S _ _ _ _ μ₁ μ₂ _ _ hm h
    exact OMA.Mo486561.law μ₁ μ₂ hm h
  · intro W S _ _ _ _ μ _ h
    exact OMA.Mo486561.strong μ h
  · intro W E _ _ _ _ _ _ _ μ _ h
    obtain ⟨F, hF, hg, hm, _⟩ := OMA.Mo486561.strong μ h
    exact ⟨F, hF, hg, hm⟩
