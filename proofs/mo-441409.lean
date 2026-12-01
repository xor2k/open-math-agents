import OMAStatements.S_mo_441409
import Mathlib

open MeasureTheory ProbabilityTheory
open OMA.S_mo_441409 (bernsteinBound empirical)
open scoped NNReal

private theorem bernsteinBound_mono {K t u v : ℝ} (hK : 0 < K) (ht : 0 < t)
    (hu : 0 ≤ u) (huv : u ≤ v) : bernsteinBound K t u ≤ bernsteinBound K t v := by
  have hpos : 0 < u + K * t / 3 := by positivity
  unfold bernsteinBound
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  simp only [neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_left (by positivity) hpos (add_le_add huv le_rfl))

/-- Hoeffding's inequality for the squared observations supplies a confidence margin
for the empirical Bernstein bound. -/
theorem OMA.solution : type_of% @OMA.S_mo_441409.main := by
  intro Ω D _ _ μ _ ν _ n m K t η hm hK ht hη X Y hY h_indep h_bound h_moment v p hp
  let a (j : Fin n × Fin m) : ℝ := ∫ d, (Y j d) ^ 2 ∂ν
  let W (j : Fin n × Fin m) (d : D) : ℝ := a j - (Y j d) ^ 2
  have hv : 0 ≤ v := Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hmean : ∑ j, a j = (m : ℝ) * v := by
    calc
      (∑ j, a j) = ∑ j : Fin n × Fin m, ∫ ω, (X j.1 ω) ^ 2 ∂μ :=
        Finset.sum_congr rfl fun j _ => h_moment j
      _ = (m : ℝ) * v := by
        rw [Fintype.sum_prod_type]
        simp [v, nsmul_eq_mul, Finset.mul_sum]
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsubset :
      {d | bernsteinBound K t (empirical Y d + η) < p} ⊆
        {d | (m : ℝ) * η ≤ ∑ j, W j d} := by
    intro d hd
    have hlt : empirical Y d + η < v :=
      lt_of_not_ge fun hle => (not_lt_of_ge (hp.trans (bernsteinBound_mono hK ht hv hle))) hd
    have hscaled : (∑ j, (Y j d) ^ 2) < (v - η) * (m : ℝ) :=
      (div_lt_iff₀ hmR).mp (lt_sub_iff_add_lt.mpr hlt)
    change (m : ℝ) * η ≤ ∑ j, (a j - (Y j d) ^ 2)
    rw [Finset.sum_sub_distrib, hmean]
    linarith only [hscaled]
  refine (measureReal_mono hsubset).trans ?_
  have hW : iIndepFun W ν :=
    h_indep.comp (fun j (x : ℝ) => a j - x ^ 2)
      (fun j => measurable_const.sub (measurable_id.pow_const 2))
  let c : ℝ≥0 := (‖K ^ 2 - (0 : ℝ)‖₊ / 2) ^ 2
  have hsubG (j : Fin n × Fin m) : HasSubgaussianMGF (W j) c ν := by
    have hmem : ∀ᵐ d ∂ν, (Y j d) ^ 2 ∈ Set.Icc (0 : ℝ) (K ^ 2) :=
      ae_of_all ν fun d =>
        let hy := abs_le.mp (h_bound j d)
        ⟨sq_nonneg _, sq_le_sq' hy.1 hy.2⟩
    have h := hasSubgaussianMGF_of_mem_Icc ((hY j).pow_const 2).aemeasurable hmem
    have hneg : HasSubgaussianMGF (fun d => -((Y j d) ^ 2 - a j)) c ν := h.neg
    simpa only [neg_sub] using hneg
  have hc : (c : ℝ) = (K ^ 2 / 2) ^ 2 := by
    simp [c, Real.norm_eq_abs]
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    (s := Finset.univ) hW (c := fun _ => c) (fun j _ => hsubG j)
    (mul_nonneg hmR.le hη.le)
  simpa [NNReal.coe_sum, nsmul_eq_mul, hc, mul_assoc] using htail
