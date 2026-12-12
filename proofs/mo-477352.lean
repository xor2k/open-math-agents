import OMAStatements.S_mo_477352
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set
open scoped BigOperators

namespace OMA.ResolventHelpers

private lemma integral_exp_abs :
    (∫ x : ℝ, Real.exp (-|x|)) = 2 := by
  have hleft : Set.EqOn (fun x : ℝ => Real.exp (-|x|)) Real.exp (Iic 0) := by
    intro x hx
    simp only [abs_of_nonpos (mem_Iic.mp hx), neg_neg]
  have hright : Set.EqOn (fun x : ℝ => Real.exp (-|x|))
      (fun x => Real.exp (-x)) (Ioi 0) := by
    intro x hx
    simp only [abs_of_pos (mem_Ioi.mp hx)]
  have hi : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi, integrableOn_union]
    exact ⟨(integrableOn_exp_Iic 0).congr_fun hleft.symm measurableSet_Iic,
      (integrableOn_exp_neg_Ioi 0).congr_fun hright.symm measurableSet_Ioi⟩
  rw [← integral_add_compl measurableSet_Iic hi, compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hleft,
    setIntegral_congr_fun measurableSet_Ioi hright,
    integral_exp_Iic_zero, integral_exp_neg_Ioi]
  norm_num

end OMA.ResolventHelpers

open OMA.S_mo_477352 OMA.ResolventHelpers

theorem OMA.solution : type_of% @OMA.S_mo_477352.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam y hlam
    constructor
    · simp [resolventKernel1D]
    have ha := Real.sqrt_pos.2 hlam
    have hs := Real.sq_sqrt hlam.le
    simp only [resolventKernel1D, integral_const_mul]
    have hshift (x : ℝ) :
        Real.exp (-Real.sqrt lam * |y - x|) =
          Real.exp (-|Real.sqrt lam * (x + -y)|) := by
      rw [abs_mul, abs_of_pos ha, neg_mul, ← sub_eq_add_neg, abs_sub_comm y x]
    simp_rw [hshift]
    rw [integral_add_right_eq_self (fun x : ℝ => Real.exp (-|Real.sqrt lam * x|)) (-y),
      Measure.integral_comp_mul_left (fun x : ℝ => Real.exp (-|x|)),
      integral_exp_abs]
    simp only [abs_of_pos (inv_pos.mpr ha), smul_eq_mul]
    field_simp
    nlinarith [hs]
  · intro n T i hT
    have hsym (j : Fin n) : T j i = T i j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hT
    have heq : (T * T) i i = (T i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (T i j) ^ 2 := by
      simp only [Matrix.mul_apply, hsym, ← sq]
      rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    refine ⟨heq, ?_⟩
    rw [heq, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (T i j))]
    simp
  · dsimp only
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
