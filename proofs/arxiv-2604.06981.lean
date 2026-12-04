import OMAStatements.S_arxiv_2604_06981

open OMA.S_arxiv_2604_06981
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_06981.main := by
  classical
  intro n ε hε
  let invert : Space n → Space n := EuclideanGeometry.inversion 0 1
  have hinjective : Function.Injective invert :=
    EuclideanGeometry.inversion_injective (0 : Space n) (one_ne_zero : (1 : ℝ) ≠ 0)
  have hinvert_zero : invert 0 = 0 :=
    EuclideanGeometry.inversion_self (0 : Space n) 1
  have hnonzero (x : Exterior n ε) : x.val ≠ (0 : Space n) := by
    intro hx
    have hpos : 0 < ‖x.val‖ := lt_of_lt_of_le hε x.property
    rw [hx, norm_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hcoord (i : Fin n) (x : Exterior n ε) :
      EuclideanSpace.proj (𝕜 := ℝ) i (invert x.val) = generator i x := by
    have hform : invert x.val = (1 / ‖x.val‖) ^ (2 : ℕ) • x.val := by
      change (1 / dist x.val (0 : Space n)) ^ (2 : ℕ) • (x.val - 0) + 0 = _
      rw [dist_zero_right, sub_zero, add_zero]
    rw [hform, map_smul]
    change (1 / ‖x.val‖) ^ (2 : ℕ) * x.val i = x.val i / ‖x.val‖ ^ (2 : ℕ)
    rw [div_pow, one_pow]
    simp only [div_eq_mul_inv, one_mul, mul_comm]
  have hval : Continuous (fun x : Exterior n ε => x.val) := by
    first | exact continuous_subtypeVal | exact continuous_subtype_val
  have hcontinuous : Continuous (fun x : Exterior n ε => invert x.val) :=
    Continuous.inversion continuous_const continuous_const hval hnonzero
  have hclosed : IsClosed {x : Space n | ε ≤ ‖x‖} :=
    isClosed_le continuous_const continuous_norm
  have hproper : Tendsto (fun x : Exterior n ε => x.val)
      (cocompact (Exterior n ε)) (cocompact (Space n)) := by
    first
    | exact (Topology.IsClosedEmbedding.subtypeVal hclosed).tendsto_cocompact
    | exact hclosed.isClosedEmbedding_subtypeVal.tendsto_cocompact
    | exact hclosed.isClosedEmbedding_subtype_val.tendsto_cocompact
  have hnorm_top : Tendsto (fun x : Exterior n ε => ‖x.val‖)
      (cocompact (Exterior n ε)) atTop :=
    (tendsto_norm_cocompact_atTop :
      Tendsto (fun x : Space n => ‖x‖) (cocompact (Space n)) atTop).comp hproper
  have hlimit : Tendsto (fun x : Exterior n ε => invert x.val)
      (cocompact (Exterior n ε)) (𝓝 (0 : Space n)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hnorm (x : Space n) : ‖invert x‖ = ‖x‖⁻¹ := by
      simpa only [invert, dist_zero_right, one_pow, one_div] using
        EuclideanGeometry.dist_inversion_center (0 : Space n) x 1
    simpa only [hnorm, Function.comp_def] using
      (tendsto_inv_atTop_zero :
        Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).comp hnorm_top
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hp : Continuous (EuclideanSpace.proj (𝕜 := ℝ) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    constructor
    · simpa only [Function.comp_def, hcoord] using hp.comp hcontinuous
    · have ht : Tendsto (EuclideanSpace.proj (𝕜 := ℝ) i)
          (𝓝 (0 : Space n)) (𝓝 (EuclideanSpace.proj (𝕜 := ℝ) i 0)) :=
        hp.continuousAt.tendsto
      simpa only [Function.comp_def, hcoord, map_zero] using ht.comp hlimit
  · intro x y hxy
    by_contra! h
    apply hxy
    apply Subtype.ext
    apply hinjective
    apply PiLp.ext
    intro i
    change EuclideanSpace.proj (𝕜 := ℝ) i (invert x.val) =
      EuclideanSpace.proj (𝕜 := ℝ) i (invert y.val)
    simpa only [hcoord] using h i
  · intro x
    by_contra! h
    apply hnonzero x
    apply hinjective
    rw [hinvert_zero]
    apply PiLp.ext
    intro i
    change EuclideanSpace.proj (𝕜 := ℝ) i (invert x.val) =
      EuclideanSpace.proj (𝕜 := ℝ) i (0 : Space n)
    simpa only [hcoord, map_zero] using h i
