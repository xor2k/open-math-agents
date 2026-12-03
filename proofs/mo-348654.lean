import OMAStatements.S_mo_348654
import Mathlib

open OMA.S_mo_348654

lemma mo348654_fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨n + 3, h⟩ => absurd h (by omega)

lemma mo348654_axisRotation_00 (θ : ℝ) : axisRotation θ 0 0 = Real.cos θ := rfl
lemma mo348654_axisRotation_01 (θ : ℝ) : axisRotation θ 0 1 = -Real.sin θ := rfl
lemma mo348654_axisRotation_02 (θ : ℝ) : axisRotation θ 0 2 = 0 := rfl
lemma mo348654_axisRotation_10 (θ : ℝ) : axisRotation θ 1 0 = Real.sin θ := rfl
lemma mo348654_axisRotation_11 (θ : ℝ) : axisRotation θ 1 1 = Real.cos θ := rfl
lemma mo348654_axisRotation_12 (θ : ℝ) : axisRotation θ 1 2 = 0 := rfl
lemma mo348654_axisRotation_20 (θ : ℝ) : axisRotation θ 2 0 = 0 := rfl
lemma mo348654_axisRotation_21 (θ : ℝ) : axisRotation θ 2 1 = 0 := rfl
lemma mo348654_axisRotation_22 (θ : ℝ) : axisRotation θ 2 2 = 1 := rfl

lemma mo348654_continuous_axisRotation : Continuous axisRotation := by
  refine continuous_pi ?_
  refine mo348654_fin3_cases ?_ ?_ ?_ <;> refine continuous_pi ?_ <;>
    refine mo348654_fin3_cases ?_ ?_ ?_ <;>
    simp only [mo348654_axisRotation_00, mo348654_axisRotation_01, mo348654_axisRotation_02,
      mo348654_axisRotation_10, mo348654_axisRotation_11, mo348654_axisRotation_12,
      mo348654_axisRotation_20, mo348654_axisRotation_21, mo348654_axisRotation_22]
  · exact Real.continuous_cos
  · exact Real.continuous_sin.neg
  · exact continuous_const
  · exact Real.continuous_sin
  · exact Real.continuous_cos
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

lemma mo348654_axisRotation_zero : axisRotation 0 = 1 := by
  refine Matrix.ext ?_
  refine mo348654_fin3_cases ?_ ?_ ?_ <;> refine mo348654_fin3_cases ?_ ?_ ?_ <;>
    simp [Matrix.one_apply,
      mo348654_axisRotation_00, mo348654_axisRotation_01, mo348654_axisRotation_02,
      mo348654_axisRotation_10, mo348654_axisRotation_11, mo348654_axisRotation_12,
      mo348654_axisRotation_20, mo348654_axisRotation_21, mo348654_axisRotation_22]

lemma mo348654_axisRotation_transpose (θ : ℝ) :
    (axisRotation θ).transpose = axisRotation (-θ) := by
  refine Matrix.ext ?_
  refine mo348654_fin3_cases ?_ ?_ ?_ <;> refine mo348654_fin3_cases ?_ ?_ ?_ <;>
    simp [Matrix.transpose_apply,
      mo348654_axisRotation_00, mo348654_axisRotation_01, mo348654_axisRotation_02,
      mo348654_axisRotation_10, mo348654_axisRotation_11, mo348654_axisRotation_12,
      mo348654_axisRotation_20, mo348654_axisRotation_21, mo348654_axisRotation_22]

lemma mo348654_axisRotation_add (α β : ℝ) :
    axisRotation α * axisRotation β = axisRotation (α + β) := by
  refine Matrix.ext ?_
  refine mo348654_fin3_cases ?_ ?_ ?_ <;> refine mo348654_fin3_cases ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add,
      mo348654_axisRotation_00, mo348654_axisRotation_01, mo348654_axisRotation_02,
      mo348654_axisRotation_10, mo348654_axisRotation_11, mo348654_axisRotation_12,
      mo348654_axisRotation_20, mo348654_axisRotation_21, mo348654_axisRotation_22] <;>
    ring

lemma mo348654_axisRotation_transpose_mul_self (θ : ℝ) :
    (axisRotation θ).transpose * axisRotation θ = 1 := by
  have h : -θ + θ = 0 := by ring
  rw [mo348654_axisRotation_transpose, mo348654_axisRotation_add, h,
    mo348654_axisRotation_zero]

lemma mo348654_axisRotation_det (θ : ℝ) : (axisRotation θ).det = 1 := by
  rw [Matrix.det_fin_three]
  simp only [mo348654_axisRotation_00, mo348654_axisRotation_01, mo348654_axisRotation_02,
    mo348654_axisRotation_10, mo348654_axisRotation_11, mo348654_axisRotation_12,
    mo348654_axisRotation_20, mo348654_axisRotation_21, mo348654_axisRotation_22]
  refine Eq.trans ?_ (Real.cos_sq_add_sin_sq θ)
  ring

theorem OMA.solution : type_of% @OMA.S_mo_348654.main := by
  intro α β
  refine ⟨mo348654_continuous_axisRotation.comp (continuous_id.mul continuous_const),
    mo348654_continuous_axisRotation.comp (continuous_id.mul continuous_const),
    mo348654_axisRotation_zero, fun t => ?_⟩
  refine ⟨mo348654_axisRotation_transpose_mul_self (t * α),
    mo348654_axisRotation_det (t * α),
    mo348654_axisRotation_transpose_mul_self (t * β),
    mo348654_axisRotation_det (t * β), ?_⟩
  rw [mo348654_axisRotation_add, mo348654_axisRotation_add, add_comm]
