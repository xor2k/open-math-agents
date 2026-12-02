import OMAStatements.S_mo_186728
import Mathlib

open MeasureTheory ProbabilityTheory

/-- A fair sign has mean zero and absolute deviation one at both outcomes. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186728.main) := by
  intro h
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  let μ : Fin 1 → Measure Bool := fun _ => bernoulliMeasure true false p
  let hμ : ∀ i, IsProbabilityMeasure (μ i) := fun _ =>
    inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false p))
  let sign : Bool → ℝ := fun b => if b then 1 else -1
  let f : (Fin 1 → Bool) → ℝ := fun x => sign (x 0)
  have hsign : Measurable sign := measurable_of_countable sign
  have hf : StronglyMeasurable f :=
    (hsign.comp (measurable_pi_apply 0)).stronglyMeasurable
  have hnorm (x : Fin 1 → Bool) : ‖f x‖ = 1 := by
    change ‖sign (x 0)‖ = 1
    cases x 0 <;> norm_num [sign]
  have hdiff (x : Fin 1 → Bool) (i : Fin 1) (y : Bool) :
      ‖f x - f (Function.update x i y)‖ ≤ 2 := by
    calc
      ‖f x - f (Function.update x i y)‖ ≤ ‖f x‖ + ‖f (Function.update x i y)‖ :=
        norm_sub_le _ _
      _ = 2 := by rw [hnorm, hnorm]; norm_num
  have hmean : ∫ x, f x ∂(Measure.pi μ) = 0 := by
    change ∫ x, sign (x 0) ∂(Measure.pi μ) = 0
    rw [integral_comp_eval hsign.aestronglyMeasurable]
    change ∫ b, sign b ∂(bernoulliMeasure true false p) = 0
    rw [integral_bernoulliMeasure]
    norm_num [p, sign, smul_eq_mul]
  have hevent : {x | (1 / 2 : ℝ) < ‖f x - ∫ z, f z ∂(Measure.pi μ)‖} = Set.univ := by
    rw [hmean]
    ext x
    norm_num [hnorm]
  have hbound := h 1 Bool μ hμ ℝ f (fun _ => 2) hf hdiff (1 / 2) (by norm_num)
  rw [hevent, measure_univ] at hbound
  apply (not_le_of_gt ?_) hbound
  rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]
  norm_num [Fin.sum_univ_one]
