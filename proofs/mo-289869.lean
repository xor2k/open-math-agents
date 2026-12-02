import OMAStatements.S_mo_289869
import Mathlib

open MeasureTheory

namespace MO289869

/-- A Hilbert basis (indexed by ℕ) can be chosen inside any dense submodule. -/
theorem exists_basis_in {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] (U : Submodule ℝ E)
    (hU : U.topologicalClosure = ⊤) (hli : ∃ v : ℕ → E, LinearIndependent ℝ v) :
    ∃ b : HilbertBasis ℕ ℝ E, ∀ n, b n ∈ U := by
  classical
  obtain ⟨v, hv⟩ := hli
  let u : ℕ → E := fun n => (TopologicalSpace.denseSeq U n : E)
  have hu : ∀ n, u n ∈ U := fun n => (TopologicalSpace.denseSeq U n).2
  let g := InnerProductSpace.gramSchmidtNormed ℝ u
  let S : Set ℕ := {i | g i ≠ 0}
  have horth : Orthonormal ℝ (fun i : S => g i) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal' (𝕜 := ℝ) u
  have hgU : ∀ i, g i ∈ U := by
    intro i
    have h1 : g i ∈ Submodule.span ℝ (Set.range g) := Submodule.subset_span ⟨i, rfl⟩
    rw [InnerProductSpace.span_gramSchmidtNormed_range, InnerProductSpace.span_gramSchmidt] at h1
    refine (Submodule.span_le.2 ?_ : Submodule.span ℝ (Set.range u) ≤ U) h1
    rintro _ ⟨n, rfl⟩; exact hu n
  have hspan : Submodule.span ℝ (Set.range (fun i : S => g i)) =
      Submodule.span ℝ (Set.range g) := by
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
    · apply Submodule.span_le.2
      rintro _ ⟨i, rfl⟩
      by_cases h : g i = 0
      · rw [h]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨i, h⟩, rfl⟩
  have hdense : ⊤ ≤ (Submodule.span ℝ (Set.range (fun i : S => g i))).topologicalClosure := by
    rw [hspan, InnerProductSpace.span_gramSchmidtNormed_range,
      InnerProductSpace.span_gramSchmidt]
    have h2 : (U : Set E) ⊆ closure (Set.range u) := by
      intro x hx
      have h3 : (⟨x, hx⟩ : U) ∈ closure (Set.range (TopologicalSpace.denseSeq U)) :=
        (TopologicalSpace.denseRange_denseSeq U) ⟨x, hx⟩
      rw [closure_subtype] at h3
      have : Subtype.val '' Set.range (TopologicalSpace.denseSeq U) = Set.range u := by
        ext y; simp [u]
      rwa [this] at h3
    have h4 : (U : Set E) ⊆ (Submodule.span ℝ (Set.range u)).topologicalClosure :=
      h2.trans (closure_mono Submodule.subset_span)
    have h5 : closure (U : Set E) ⊆ (Submodule.span ℝ (Set.range u)).topologicalClosure :=
      closure_minimal h4 (Submodule.isClosed_topologicalClosure _)
    intro x _
    have : x ∈ U.topologicalClosure := by rw [hU]; trivial
    exact h5 this
  have hS : S.Infinite := by
    intro hfin
    haveI : Finite S := hfin.to_subtype
    have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun i : S => g i))) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
    have hcl : IsClosed (Submodule.span ℝ (Set.range (fun i : S => g i)) : Set E) :=
      Submodule.closed_of_finiteDimensional _
    have htop : Submodule.span ℝ (Set.range (fun i : S => g i)) = ⊤ := by
      rw [eq_top_iff]
      exact hdense.trans (Submodule.topologicalClosure_minimal _ le_rfl hcl)
    have : Module.Finite ℝ E := by
      rw [htop] at hfd
      exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := E))
    haveI := hv.finite
    exact not_finite ℕ
  haveI : Infinite S := hS.to_subtype
  obtain ⟨e⟩ : Nonempty (ℕ ≃ S) := nonempty_equiv_of_countable
  have horth' : Orthonormal ℝ (fun n => g (e n)) := horth.comp e e.injective
  have hrange : Set.range (fun n => g (e n)) = Set.range (fun i : S => g i) := by
    ext y; constructor
    · rintro ⟨n, rfl⟩; exact ⟨e n, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨e.symm i, by simp⟩
  refine ⟨HilbertBasis.mk horth' (by rw [hrange]; exact hdense), fun n => ?_⟩
  rw [HilbertBasis.coe_mk]
  exact hgU _

/-- Integrable members of `L²(ℝ)` with integral zero. -/
def U : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {f | Integrable f volume ∧ ∫ x, f x = 0}
  add_mem' := by
    rintro f g ⟨hf, hf0⟩ ⟨hg, hg0⟩
    refine ⟨?_, ?_⟩
    · exact (hf.add hg).congr (Lp.coeFn_add f g).symm
    · rw [integral_congr_ae (Lp.coeFn_add f g)]; simp only [Pi.add_apply]; rw [integral_add hf hg, hf0, hg0]; simp
  zero_mem' := by
    refine ⟨?_, ?_⟩
    · exact (integrable_zero ℝ ℝ volume).congr (Lp.coeFn_zero ℝ 2 volume).symm
    · rw [integral_congr_ae (Lp.coeFn_zero ℝ 2 volume)]; simp
  smul_mem' := by
    rintro c f ⟨hf, hf0⟩
    refine ⟨?_, ?_⟩
    · exact (hf.smul c).congr (Lp.coeFn_smul c f).symm
    · rw [integral_congr_ae (Lp.coeFn_smul c f)]; simp only [Pi.smul_apply]; rw [integral_smul, hf0]; simp

theorem U_dense : U.topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro f _
  show f ∈ closure (U : Set (Lp ℝ 2 (volume : Measure ℝ)))
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hf := Lp.memLp f
  obtain ⟨g, hgc, hg1, hgcont, hg2⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by norm_num)
      (ε := ENNReal.ofReal (ε / 2)) (by simp; linarith)
  have hgi : Integrable g volume := hgcont.integrable_of_hasCompactSupport hgc
  set c : ℝ := ∫ x, g x with hc
  set m : ℝ := 2 * |c| / ε + 1 with hm
  have hm0 : 0 < m := by positivity
  have hmc : |c| / m < ε / 2 := by
    rw [div_lt_iff₀ hm0, hm]
    have : 2 * |c| / ε * (ε / 2) = |c| := by field_simp
    nlinarith [abs_nonneg c]
  set M : ℝ := m ^ 2 with hM
  have hM0 : 0 < M := by positivity
  have hfin : volume (Set.Ioc (0:ℝ) M) ≠ ⊤ := by simp
  set H : Lp ℝ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Ioc (a := (0:ℝ)) (b := M)) hfin (c / M) with hH
  set G : Lp ℝ 2 (volume : Measure ℝ) := hg2.toLp g with hG
  have hGi : Integrable (G : ℝ → ℝ) volume := hgi.congr (MemLp.coeFn_toLp hg2).symm
  have hHi : Integrable (H : ℝ → ℝ) volume :=
    integrable_indicatorConstLp (measurableSet_Ioc (a := (0:ℝ)) (b := M)) hfin _
  have hGint : ∫ x, G x = c := integral_congr_ae (MemLp.coeFn_toLp hg2)
  have hHint : ∫ x, H x = c := by
    rw [hH, integral_indicatorConstLp]
    simp [Real.volume_real_Ioc, hM0.le]
    field_simp
  refine ⟨G - H, ⟨?_, ?_⟩, ?_⟩
  · exact (hGi.sub hHi).congr (Lp.coeFn_sub G H).symm
  · rw [integral_congr_ae (Lp.coeFn_sub G H)]
    simp only [Pi.sub_apply]
    rw [integral_sub hGi hHi, hGint, hHint]; simp
  · have h1 : ‖f - G‖ ≤ ε / 2 := by
      rw [Lp.norm_def]
      have : eLpNorm (⇑(f - G)) 2 volume = eLpNorm (⇑f - g) 2 volume := by
        apply eLpNorm_congr_ae
        filter_upwards [Lp.coeFn_sub f G, MemLp.coeFn_toLp hg2] with x h1 h2
        rw [h1]; simp [hG, h2]
      rw [this]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) hg1
    have h2 : ‖H‖ < ε / 2 := by
      rw [hH, norm_indicatorConstLp (by norm_num) (by norm_num)]
      have : (volume.real (Set.Ioc (0:ℝ) M)) ^ (1 / (2:ENNReal).toReal) = m := by
        rw [Real.volume_real_Ioc_of_le hM0.le]
        simp only [sub_zero, ENNReal.toReal_ofNat, hM]
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hm0.le]
      rw [this, Real.norm_eq_abs, abs_div, abs_of_pos hM0]
      have : |c| / M * m = |c| / m := by rw [hM]; field_simp
      rw [this]; exact hmc
    rw [dist_eq_norm]
    have : f - (G - H) = (f - G) + H := by abel
    rw [this]
    calc ‖(f - G) + H‖ ≤ ‖f - G‖ + ‖H‖ := norm_add_le _ _
      _ < ε := by linarith

theorem exists_li : ∃ v : ℕ → Lp ℝ 2 (volume : Measure ℝ), LinearIndependent ℝ v := by
  have hfin : ∀ k : ℕ, volume (Set.Ico (k : ℝ) (k + 1)) ≠ ⊤ := fun k => by simp
  let v : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun k =>
    indicatorConstLp 2 (measurableSet_Ico (a := (k : ℝ)) (b := k + 1)) (hfin k) (1 : ℝ)
  have hinner : ∀ i j, inner ℝ (v i) (v j) = volume.real (Set.Ico (i : ℝ) (i + 1) ∩ Set.Ico (j : ℝ) (j + 1)) := by
    intro i j
    exact L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℝ) _ _ (hfin i) (hfin j)
  refine ⟨v, linearIndependent_of_ne_zero_of_inner_eq_zero (fun i h => ?_) (fun i j hij => ?_)⟩
  · have := hinner i i
    rw [h] at this
    simp at this
  · show inner ℝ (v i) (v j) = 0
    rw [hinner]
    have : Set.Ico (i : ℝ) (i + 1) ∩ Set.Ico (j : ℝ) (j + 1) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨h1, h2⟩, h3, h4⟩
      have : (i : ℝ) < j + 1 := by linarith
      have : (j : ℝ) < i + 1 := by linarith
      have h5 : i < j + 1 := by exact_mod_cast ‹(i : ℝ) < j + 1›
      have h6 : j < i + 1 := by exact_mod_cast ‹(j : ℝ) < i + 1›
      omega
    simp [this]

end MO289869

theorem OMA.solution : type_of% @OMA.S_mo_289869.main := by
  intro H
  haveI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨b, hb⟩ := MO289869.exists_basis_in MO289869.U MO289869.U_dense MO289869.exists_li
  have hmem : ∀ n, MeasureTheory.MemLp (b n) 1 MeasureTheory.volume :=
    fun n => MeasureTheory.memLp_one_iff_integrable.2 (hb n).1
  let f : MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    MeasureTheory.indicatorConstLp 1 (measurableSet_Icc (a := (0:ℝ)) (b := 1)) (by simp) (1 : ℝ)
  obtain ⟨c, hc, -⟩ := H 1 (by simp) b hmem f
  let Φ : MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure ℝ) →L[ℝ] ℝ :=
    MeasureTheory.L1.integralCLM
  have hΦ : ∀ g : MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      Φ g = ∫ x, g x := fun g => by
    rw [← MeasureTheory.L1.integral_eq_integral, MeasureTheory.L1.integral_eq]
  have h0 : ∀ n, Φ ((hmem n).toLp (b n)) = 0 := fun n => by
    rw [hΦ, MeasureTheory.integral_congr_ae (MeasureTheory.MemLp.coeFn_toLp (hmem n))]
    exact (hb n).2
  have h1 := (Φ.continuous.tendsto f).comp hc
  have h2 : ∀ N, (Φ ∘ fun N => ∑ n ∈ Finset.range N, c n • (hmem n).toLp (b n)) N = 0 := by
    intro N
    simp [map_sum, h0]
  have h1' : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (Φ f)) := by
    convert h1 using 1
    funext N
    exact (h2 N).symm
  have h3 : Φ f = 1 := by
    rw [hΦ]
    simp [f, MeasureTheory.integral_indicatorConstLp]
  have h4 := tendsto_nhds_unique h1' tendsto_const_nhds
  rw [h3] at h4
  norm_num at h4
