import OMAStatements.S_mo_381816
import Mathlib

open Set MeasureTheory ProbabilityTheory TopologicalSpace Filter Topology

namespace H381816

theorem part1 (X : Type) [TopologicalSpace X] [T1Space X] [MeasurableSpace X] [BorelSpace X]
      (A : Set X) (hA : A ≠ univ) :
      ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ A = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
    by_contra h; push Not at h; exact hA (eq_univ_of_forall h)
  refine ⟨Measure.dirac x, inferInstance, ?_, ?_⟩
  · refine { lt_top_of_isCompact := fun K _ => measure_lt_top _ _, outerRegular := ?_, innerRegular := ?_ }
    · intro B hB r hr
      by_cases hxB : x ∈ B
      · refine ⟨univ, subset_univ _, isOpen_univ, ?_⟩
        rw [Measure.dirac_apply_of_mem hxB] at hr
        simpa using hr
      · refine ⟨{x}ᶜ, fun y hy => ?_, isOpen_compl_singleton, ?_⟩
        · rintro rfl; exact hxB hy
        · have h0 : Measure.dirac x ({x}ᶜ : Set X) = 0 := by
            rw [Measure.dirac_apply' _ (measurableSet_singleton x).compl]; simp
          rw [h0]; exact lt_of_le_of_lt (zero_le) hr
    · intro U hU r hr
      have hxU : x ∈ U := by
        by_contra h
        rw [Measure.dirac_apply' _ hU.measurableSet] at hr
        simp [h] at hr
      refine ⟨{x}, by simpa using hxU, isCompact_singleton, ?_⟩
      rw [Measure.dirac_apply_of_mem (mem_singleton x)]
      exact lt_of_lt_of_le hr prob_le_one
  · apply measure_mono_null (t := {x}ᶜ)
    · intro y hy; rintro rfl; exact hx hy
    · rw [Measure.dirac_apply' _ (measurableSet_singleton x).compl]; simp

theorem part3 : ∃ A : Set ℝ, IsClosed A ∧ IsMeagre A ∧ 0 < gaussianReal 0 1 A := by
  set μ := gaussianReal 0 1
  have hsmall : ∀ (x : ℝ) (δ : ENNReal), 0 < δ → ∃ r : ℝ, 0 < r ∧ μ (Metric.closedBall x r) < δ := by
    intro x δ hδ
    have h0 : μ {x} = 0 := gaussianReal_absolutelyContinuous 0 one_ne_zero (Real.volume_singleton)
    have ht := tendsto_measure_cthickening_of_isClosed (μ := μ) (s := {x})
      ⟨1, one_pos, measure_ne_top _ _⟩ isClosed_singleton
    rw [h0] at ht
    have hev := ht.eventually (gt_mem_nhds hδ)
    obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨ε / 2, by positivity, ?_⟩
    have := @hεs (ε / 2) (by rw [Real.dist_eq]; rw [abs_of_pos (by linarith)]; linarith)
    simpa [Metric.cthickening_singleton _ (by positivity : (0:ℝ) ≤ ε / 2)] using this
  obtain ⟨q, hq⟩ := exists_dense_seq ℝ
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℕ
  choose r hrpos hr using fun n => hsmall (q n) (ε' n) (by exact_mod_cast hε'pos n)
  set U := ⋃ n, Metric.ball (q n) (r n)
  have hUo : IsOpen U := isOpen_iUnion fun n => Metric.isOpen_ball
  have hUd : Dense U := hq.mono (by
    rintro _ ⟨n, rfl⟩; exact mem_iUnion.2 ⟨n, Metric.mem_ball_self (hrpos n)⟩)
  have hUμ : μ U < 1 := by
    calc μ U ≤ ∑' n, μ (Metric.ball (q n) (r n)) := measure_iUnion_le _
      _ ≤ ∑' n, (ε' n : ENNReal) := ENNReal.tsum_le_tsum fun n =>
          (measure_mono Metric.ball_subset_closedBall).trans (hr n).le
      _ < 1 := hε'sum
  refine ⟨Uᶜ, hUo.isClosed_compl, ?_, ?_⟩
  · apply IsNowhereDense.isMeagre
    rw [hUo.isClosed_compl.isNowhereDense_iff, interior_compl, hUd.closure_eq, compl_univ]
  · rw [pos_iff_ne_zero]
    intro h0
    have : μ univ ≤ μ U + μ Uᶜ := by
      rw [← union_compl_self U]; exact measure_union_le _ _
    rw [h0, measure_univ, add_zero] at this
    exact absurd hUμ (not_lt.2 this)

noncomputable def V (n : ℕ) : Submodule ℝ (ℕ → ℝ) :=
  Submodule.span ℝ ((fun i : ℕ => (Pi.single i 1 : ℕ → ℝ)) '' Iio n)

noncomputable def S : Submodule ℝ (ℕ → ℝ) := ⨆ n, V n

theorem V_mono : Monotone V := fun _ _ h =>
  Submodule.span_mono (image_mono (Iio_subset_Iio h))

instance (n : ℕ) : FiniteDimensional ℝ (V n) :=
  FiniteDimensional.span_of_finite ℝ ((finite_Iio n).image _)

theorem single_notin (n : ℕ) : (Pi.single n 1 : ℕ → ℝ) ∉ V n := by
  have hle : V n ≤ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) n) := by
    apply Submodule.span_le.2
    rintro _ ⟨i, hi, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply]
    rw [Pi.single_apply, if_neg (Nat.ne_of_gt hi)]
  intro h
  have := hle h
  simp [LinearMap.mem_ker] at this

theorem single_mem_S (n : ℕ) : (Pi.single n 1 : ℕ → ℝ) ∈ S :=
  (le_iSup V (n+1)) (Submodule.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩)

theorem part2 : (∃ (X : Type) (_ : TopologicalSpace X) (_ : MetrizableSpace X)
      (_ : AddCommGroup X) (_ : Module ℝ X)
      (_ : ContinuousAdd X) (_ : ContinuousSMul ℝ X) (_ : LocallyConvexSpace ℝ X)
      (_ : MeasurableSpace X) (_ : BorelSpace X),
      IsMeagre (univ : Set X) ∧
        ¬ (∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ μ univ = 0)) := by
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  refine ⟨S, inferInstance, Topology.IsEmbedding.subtypeVal.metrizableSpace, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · have hcov : (univ : Set S) ⊆ ⋃ n, ((V n).comap S.subtype : Set S) := by
      intro x _
      have hx : (x : ℕ → ℝ) ∈ ⨆ n, V n := x.2
      rw [Submodule.mem_iSup_of_directed V V_mono.directed_le] at hx
      obtain ⟨n, hn⟩ := hx
      exact mem_iUnion.2 ⟨n, hn⟩
    refine IsMeagre.mono hcov (isMeagre_iUnion fun n => IsNowhereDense.isMeagre ?_)
    have hcl : IsClosed (((V n).comap S.subtype : Submodule ℝ S) : Set S) :=
      (Submodule.closed_of_finiteDimensional (V n)).preimage continuous_subtype_val
    rw [hcl.isNowhereDense_iff]
    by_contra hne
    have htop := Submodule.eq_top_of_nonempty_interior' _ (nonempty_iff_ne_empty.2 hne)
    have : (⟨Pi.single n 1, single_mem_S n⟩ : S) ∈ (V n).comap S.subtype := by
      rw [htop]; trivial
    exact single_notin n this
  · rintro ⟨μ, hμ, _, h0⟩
    simp at h0

end H381816

theorem OMA.solution : type_of% @OMA.S_mo_381816.main :=
  ⟨H381816.part1, H381816.part2, H381816.part3⟩
