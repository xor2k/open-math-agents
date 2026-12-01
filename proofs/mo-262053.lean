import OMAStatements.S_mo_262053

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.S_mo_262053

private noncomputable def coefficient (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private lemma coefficient_nonneg (k : ℕ) : 0 ≤ coefficient k := by
  unfold coefficient
  positivity

private lemma log_series {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ENNReal.ofReal (-Real.log (1 - t) / t) =
      ∑' k : ℕ, ENNReal.ofReal (coefficient k) * ENNReal.ofReal t ^ k := by
  have habs : |t| < 1 := by rwa [abs_of_pos ht]
  have heq (k : ℕ) : t ^ (k + 1) / ((k : ℝ) + 1) / t = coefficient k * t ^ k := by
    rw [pow_succ, coefficient]
    field_simp [ht.ne']
  have hs : HasSum (fun k : ℕ => coefficient k * t ^ k) (-Real.log (1 - t) / t) := by
    simpa only [heq] using (Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const t
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (coefficient_nonneg k) (pow_nonneg ht.le k)) hs.summable]
  simp only [ENNReal.ofReal_mul (coefficient_nonneg _), ENNReal.ofReal_pow ht.le]

private lemma tsum_pow (a : ℕ → ℝ≥0∞) (m : ℕ) :
    (∑' k, a k) ^ m = ∑' k : Fin m → ℕ, ∏ j, a (k j) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', ih]
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).tsum_eq, ENNReal.tsum_prod']
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioo 0 1)

private lemma lintegral_interval_pow (s : ℕ) :
    (∫⁻ x : ℝ, ENNReal.ofReal x ^ s ∂unitIntervalMeasure) =
      ENNReal.ofReal (coefficient s) := by
  unfold unitIntervalMeasure
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  calc
    _ = ∫⁻ x in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (x ^ s) := by
      apply setLIntegral_congr_fun measurableSet_Ioc
      intro x hx
      exact (ENNReal.ofReal_pow hx.1.le s).symm
    _ = ENNReal.ofReal (∫ x in (0 : ℝ)..1, x ^ s) := by
      rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal]
      · exact (intervalIntegral.intervalIntegrable_pow (a := 0) (b := 1) s).1
      · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
          with x hx using pow_nonneg hx.1.le s
    _ = _ := by simp [integral_pow, coefficient]

-- adapted from `measure_pi_boundedSum_gt_le` in proofs/LennonPittel.lennon_pittel_conjecture.R3.H2.R1.H2.R1.H2.R1.H1.lean
private lemma lintegral_cube_pow (n s : ℕ) :
    (∫⁻ x : Fin n → ℝ, ∏ i, ENNReal.ofReal (x i) ^ s
        ∂(Measure.pi fun _ => unitIntervalMeasure)) =
      ENNReal.ofReal ((coefficient s) ^ n) := by
  have : IsProbabilityMeasure unitIntervalMeasure := ⟨by
    simp [unitIntervalMeasure, Real.volume_Ioo]⟩
  have h : Measurable (fun x : ℝ => ENNReal.ofReal x ^ s) := by fun_prop
  have hcoord (i : Fin n) :
      (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (x i) ^ s
          ∂(Measure.pi fun _ => unitIntervalMeasure)) =
        ENNReal.ofReal (coefficient s) := by
    rw [(measurePreserving_eval (fun _ : Fin n => unitIntervalMeasure) i).lintegral_comp h]
    exact lintegral_interval_pow s
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _
      (iIndepFun_pi (fun _ : Fin n => h.aemeasurable))
      (fun i => h.comp (measurable_pi_apply i))]
  simp only [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.ofReal_pow (coefficient_nonneg s)]

private noncomputable def term {n m : ℕ} (k : Fin m → ℕ) (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ j, coefficient (k j)) *
    ∏ i, ENNReal.ofReal (x i) ^ (∑ j, k j)

private lemma integrand_series {n m : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Set.Ioo 0 1) :
    ENNReal.ofReal ((-Real.log (1 - ∏ i, x i) / (∏ i, x i)) ^ m) =
      ∑' k : Fin m → ℕ, term k x := by
  have ht : 0 < ∏ i, x i := Finset.prod_pos fun i _ => (hx i).1
  have ht' : ∏ i, x i < 1 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simpa using Finset.prod_lt_prod_of_nonempty (s := (Finset.univ : Finset (Fin n)))
      (f := x) (g := fun _ => (1 : ℝ))
      (fun i _ => (hx i).1) (fun i _ => (hx i).2) Finset.univ_nonempty
  have hlog : 0 ≤ -Real.log (1 - ∏ i, x i) / (∏ i, x i) := by
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (sub_nonneg.mpr ht'.le)
      (sub_le_self _ ht.le))) ht.le
  rw [ENNReal.ofReal_pow hlog, log_series ht ht', tsum_pow]
  apply tsum_congr
  intro k
  rw [term, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ENNReal.ofReal_prod_of_nonneg (fun j _ => coefficient_nonneg (k j)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => (hx i).1.le), Finset.prod_pow]

-- adapted from `spouseVectorLaw_eq_restrict_volume` in proofs/LennonPittel.lennon_pittel_conjecture.R2.H2.R1.H1.lean
private lemma cube_measure (n : ℕ) :
    (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi fun _ => Set.Ioo 0 1) =
      Measure.pi fun _ => unitIntervalMeasure := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

end OMA.S_mo_262053

open OMA.S_mo_262053 in
theorem OMA.solution : type_of% @OMA.S_mo_262053.main := by
  intro n m hn
  have hm (k : Fin m → ℕ) :
      Measurable (term (n := n) k) := by
    unfold term
    refine measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
    exact ((measurable_pi_apply i).ennreal_ofReal).pow_const _
  unfold K
  calc
    _ = ∫⁻ x : Fin n → ℝ in Set.univ.pi (fun _ => Set.Ioo 0 1),
        ∑' k : Fin m → ℕ, term k x := by
      apply setLIntegral_congr_fun (MeasurableSet.pi Set.countable_univ
        (fun _ _ => measurableSet_Ioo))
      intro x hx
      exact integrand_series hn (fun i => hx i (Set.mem_univ i))
    _ = ∑' k : Fin m → ℕ, ∫⁻ x : Fin n → ℝ, term k x
          ∂(Measure.pi fun _ => unitIntervalMeasure) := by
      rw [cube_measure, lintegral_tsum (fun k => (hm k).aemeasurable)]
    _ = _ := by
      apply tsum_congr
      intro k
      unfold term
      rw [lintegral_const_mul _ (Finset.measurable_prod _ fun i _ =>
        ((measurable_pi_apply i).ennreal_ofReal).pow_const _), lintegral_cube_pow,
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => coefficient_nonneg (k j))]
      simp only [coefficient, Nat.cast_sum, one_div_pow, ← div_eq_mul_one_div]
