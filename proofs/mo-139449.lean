import OMAStatements.S_mo_139449

open Set Filter OMA.S_mo_139449
open scoped Topology

namespace MixedHelpers

private lemma slice_limit {f : ℝ → ℝ → ℝ} {g₀ g₁ : ℝ → ℝ}
    (h : IsMixedSolution f g₀ g₁) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (deriv (deriv (fun x => f x t))) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 t)) := by
  have hc : ContinuousOn (fun x => f x t) (Icc (-1 : ℝ) 1) :=
    h.1.comp (f := fun x : ℝ => (x, t))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, ht⟩)
  have hc0 : ContinuousAt (fun x => f x t) 0 :=
    hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨a, ha⟩ := (h.2.2.1 t ht).2
  have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (ha.mul hx).add (hc0.tendsto.mono_left nhdsWithin_le_nhds)
  rw [mul_zero, zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx0
  change x ≠ 0 at hx0
  rw [div_mul_cancel₀ _ hx0, sub_add_cancel]

private lemma trace_limits {f : ℝ → ℝ → ℝ} {g₀ g₁ : ℝ → ℝ}
    (h : IsMixedSolution f g₀ g₁) :
    Tendsto (deriv (deriv g₀)) (𝓝[>] (0 : ℝ)) (𝓝 (g₀ 0)) ∧
    Tendsto (deriv (deriv g₁)) (𝓝[<] (0 : ℝ)) (𝓝 (g₁ 0)) := by
  obtain ⟨h₀, h₁⟩ := h.2.2.2
  constructor
  · have he : EqOn (fun x => f x 0) g₀ (Ioo 0 1) :=
      fun x hx => h₀ x ⟨hx.1.le, hx.2.le⟩
    rw [← h₀ 0 (by norm_num)]
    exact ((slice_limit h (t := 0) (by norm_num)).mono_left (nhdsGT_le_nhdsNE 0)).congr'
      (((he.deriv isOpen_Ioo).deriv isOpen_Ioo).eventuallyEq_of_mem
        (Ioo_mem_nhdsGT zero_lt_one))
  · have he : EqOn (fun x => f x 1) g₁ (Ioo (-1) 0) :=
      fun x hx => h₁ x ⟨hx.1.le, hx.2.le⟩
    rw [← h₁ 0 (by norm_num)]
    exact ((slice_limit h (t := 1) (by norm_num)).mono_left (nhdsLT_le_nhdsNE 0)).congr'
      (((he.deriv isOpen_Ioo).deriv isOpen_Ioo).eventuallyEq_of_mem
        (Ioo_mem_nhdsLT (by norm_num)))

end MixedHelpers

theorem OMA.solution : type_of% @OMA.S_mo_139449.main := by
  refine ⟨fun _ _ _ h => MixedHelpers.trace_limits h, ?_⟩
  rintro g₀ ⟨f, hf⟩
  have h := (MixedHelpers.trace_limits hf).2
  have hz : deriv (deriv (fun _ : ℝ => (1 : ℝ))) = fun _ => 0 := by
    funext x
    simp
  rw [hz] at h
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
