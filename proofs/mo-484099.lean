import OMAStatements.S_mo_484099
import Mathlib

namespace OMAH
open MeasureTheory ProbabilityTheory OMA.S_mo_484099

instance probG (n : ℕ) : IsProbabilityMeasure (gauss n) := by
  unfold gauss; infer_instance

lemma intId (n : ℕ) : Integrable (fun z : Fin n → ℝ => z) (gauss n) := by
  rw [integrable_pi_iff]
  intro i
  exact integrable_eval ((memLp_one_iff_integrable).mp (memLp_id_gaussianReal 1))

lemma negInv (n : ℕ) : (gauss n).map (fun z => -z) = gauss n := by
  have h := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun _ (t : ℝ) => -t) (fun _ => by fun_prop)
  have e : (fun (x : Fin n → ℝ) (i : Fin n) => -(x i)) = fun z => -z := by
    funext x i; rfl
  rw [e] at h
  rw [gauss, h]
  congr 1
  funext i
  rw [gaussianReal_map_neg, neg_zero]

lemma intNorm (n : ℕ) (x : Fin n → ℝ) : Integrable (fun z : Fin n → ℝ => ‖x + z‖) (gauss n) := by
  refine Integrable.mono' ((integrable_const ‖x‖).add (intId n).norm)
    (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
  simpa using norm_add_le x z

end OMAH

open MeasureTheory ProbabilityTheory OMA.S_mo_484099 OMAH in
theorem OMA.solution : type_of% @OMA.S_mo_484099.main := by
  intro n x hx
  have i1 := intNorm n x
  have i2 : Integrable (fun z : Fin n → ℝ => ‖z‖) (gauss n) := (intId n).norm
  have hF : F n x = (∫ z, ‖x + z‖ ∂(gauss n)) - ∫ z, ‖z‖ ∂(gauss n) := by
    rw [F, integral_sub i1 i2]
  have hsym : (∫ z, ‖x + z‖ ∂(gauss n)) = ∫ z, ‖x - z‖ ∂(gauss n) := by
    conv_lhs => rw [← negInv n]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [sub_eq_add_neg]
  have i3 := intNorm n x
  have hlow : ‖x‖ ≤ ∫ z, ‖x + z‖ ∂(gauss n) := by
    have i4 : Integrable (fun z : Fin n → ℝ => ‖x - z‖) (gauss n) := by
      refine Integrable.mono' ((integrable_const ‖x‖).add (intId n).norm)
        (by fun_prop) (Filter.Eventually.of_forall fun z => ?_)
      simpa using norm_sub_le x z
    have : ∫ z, (2 * ‖x‖) ∂(gauss n) ≤ ∫ z, (‖x + z‖ + ‖x - z‖) ∂(gauss n) := by
      apply integral_mono (integrable_const _) (i1.add i4)
      intro z
      have := norm_add_le (x + z) (x - z)
      have e : x + z + (x - z) = (2 : ℝ) • x := by rw [two_smul]; abel
      rw [e, norm_smul] at this
      simp at this
      simp only [Pi.add_apply]
      linarith
    rw [integral_add i1 i4, ← hsym, integral_const] at this
    simp at this
    linarith
  have hup : (∫ z, ‖x + z‖ ∂(gauss n)) ≤ ‖x‖ + ∫ z, ‖z‖ ∂(gauss n) := by
    have ic : Integrable (fun z : Fin n → ℝ => ‖x‖ + ‖z‖) (gauss n) := (integrable_const ‖x‖).add i2
    have := integral_mono i1 ic (fun z => norm_add_le x z)
    rw [integral_add (integrable_const _) i2] at this
    simpa using this
  constructor <;> rw [hF] <;> linarith
