import OMAStatements.S_mo_262053

namespace OMA.S_mo_262053.Proof

open MeasureTheory
open scoped BigOperators ENNReal

private lemma ennreal_pow_tsum (f : ℕ → ℝ≥0∞) :
    ∀ m : ℕ, (∑' k : ℕ, f k) ^ m = ∑' k : Fin m → ℕ, ∏ j, f (k j)
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ', ennreal_pow_tsum f m, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← ENNReal.tsum_prod]
    simpa [Fin.prod_univ_succ, Fin.consEquiv] using
      (Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)).tsum_eq
        (fun k : Fin (m + 1) → ℕ => ∏ j, f (k j))

private lemma ennreal_ofReal_neg_log_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ENNReal.ofReal (-Real.log (1 - p) / p) =
      ∑' k : ℕ, ENNReal.ofReal (p ^ k / ((k : ℝ) + 1)) := by
  have habs : |p| < 1 := abs_lt.mpr ⟨by linarith, hp1⟩
  have hsum := (Real.hasSum_pow_div_log_of_abs_lt_one habs).div_const p
  have hterm : (fun k : ℕ => p ^ (k + 1) / (↑k + 1) / p) =
      (fun k : ℕ => p ^ k / ((k : ℝ) + 1)) := by
    ext k
    rw [pow_succ]
    field_simp [hp0.ne']
  rw [hterm] at hsum
  rw [← hsum.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum.summable

private lemma ennreal_ofReal_pow_neg_log_div {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (m : ℕ) :
    ENNReal.ofReal ((-Real.log (1 - p) / p) ^ m) =
      ∑' k : Fin m → ℕ, ENNReal.ofReal ((∏ j, (1 / ((k j : ℝ) + 1))) * p ^ (∑ j, k j)) := by
  have hnonneg : 0 ≤ -Real.log (1 - p) / p := by
    have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    exact div_nonneg (neg_nonneg.mpr hlog) hp0.le
  rw [ENNReal.ofReal_pow hnonneg, ennreal_ofReal_neg_log_div hp0 hp1, ennreal_pow_tsum]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)]
  congr 1
  simp only [div_eq_mul_inv, one_mul, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  exact mul_comm _ _

private lemma lintegral_pi_prod (μ : Measure ℝ) [SigmaFinite μ] (g : ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    ∀ n : ℕ, ∫⁻ x : Fin n → ℝ, (∏ i, g (x i)) ∂(Measure.pi fun _ => μ) = (∫⁻ t, g t ∂μ) ^ n
  | 0 => by simp
  | n + 1 => by
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hmeas : Measurable (fun x : Fin (n + 1) → ℝ => ∏ i, g (x i)) :=
      Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
    rw [← hmp.lintegral_comp hmeas]
    have hfn : (fun p : ℝ × (Fin n → ℝ) => ∏ i, g ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm p i)) =
        (fun p : ℝ × (Fin n → ℝ) => g p.1 * ∏ i, g (p.2 i)) := by
      ext p
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero', Fin.prod_univ_succ]
    have htail : Measurable (fun x : Fin n → ℝ => ∏ i, g (x i)) :=
      Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)
    rw [hfn, lintegral_prod_mul hg.aemeasurable htail.aemeasurable]
    rw [lintegral_pi_prod μ g hg n, pow_succ']

private lemma lintegral_Ioo_ofReal_pow (s : ℕ) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (1 / ((s : ℝ) + 1)) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ s) volume 0 1 :=
    intervalIntegral.intervalIntegrable_pow s
  have hintIoc : IntegrableOn (fun t : ℝ => t ^ s) (Set.Ioc 0 1) := by
    simpa only [Set.uIoc_of_le zero_le_one] using hi.1
  have hint : IntegrableOn (fun t : ℝ => t ^ s) (Set.Ioo 0 1) :=
    hintIoc.congr_set_ae Ioo_ae_eq_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] (fun t : ℝ => t ^ s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact pow_nonneg ht.1.le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow]
  simp

private lemma prod_Ioo_lt_one {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : x ∈ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1)) :
    ∏ i, x i < 1 := by
  have h0 : Finset.Nonempty (Finset.univ : Finset (Fin n)) := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∏ i, x i < ∏ _i : Fin n, (1 : ℝ) :=
    Finset.prod_lt_prod_of_nonempty (fun i _ => (hx i trivial).1)
      (fun i _ => (hx i trivial).2) h0
  simpa using hlt

private lemma lintegral_cube_pow (n s : ℕ) :
    ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
      ENNReal.ofReal ((∏ i, x i) ^ s) = ENNReal.ofReal (1 / ((s : ℝ) + 1) ^ n) := by
  have hpi : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hcongr : ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
      ENNReal.ofReal ((∏ i, x i) ^ s) =
      ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
        ∏ i, ENNReal.ofReal (x i ^ s) := by
    refine setLIntegral_congr_fun hpi fun x hx => ?_
    rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (hx i trivial).1.le s]
  rw [hcongr]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  rw [lintegral_pi_prod _ (fun t : ℝ => ENNReal.ofReal (t ^ s))
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const s)) n]
  rw [lintegral_Ioo_ofReal_pow s, ← ENNReal.ofReal_pow (by positivity), one_div_pow]

private lemma main_proof : ∀ (n m : ℕ), 0 < n →
    OMA.S_mo_262053.K n m = ∑' k : Fin m → ℕ,
      ENNReal.ofReal ((∏ j, (1 / ((k j : ℝ) + 1))) /
        ((∑ j, (k j : ℝ)) + 1) ^ n) := by
  intro n m hn
  unfold OMA.S_mo_262053.K
  have hpi : MeasurableSet (Set.pi Set.univ (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hcongr : ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
      ENNReal.ofReal ((-Real.log (1 - ∏ i, x i) / (∏ i, x i)) ^ m) =
      ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
        ∑' k : Fin m → ℕ, ENNReal.ofReal ((∏ j, (1 / ((k j : ℝ) + 1))) * (∏ i, x i) ^ (∑ j, k j)) := by
    refine setLIntegral_congr_fun hpi fun x hx => ?_
    have hp0 : 0 < ∏ i, x i := Finset.prod_pos fun i _ => (hx i trivial).1
    have hp1 : ∏ i, x i < 1 := prod_Ioo_lt_one hn hx
    exact ennreal_ofReal_pow_neg_log_div hp0 hp1 m
  have hprod : Measurable (fun x : Fin n → ℝ => ∏ i, x i) :=
    Finset.measurable_prod _ fun i _ => measurable_pi_apply i
  rw [hcongr, lintegral_tsum]
  · refine tsum_congr fun k => ?_
    have hcoeff : 0 ≤ ∏ j : Fin m, (1 / ((k j : ℝ) + 1)) :=
      Finset.prod_nonneg fun j _ => by positivity
    have hmul : ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
        ENNReal.ofReal ((∏ j, (1 / ((k j : ℝ) + 1))) * (∏ i, x i) ^ (∑ j, k j)) =
        ∫⁻ x : Fin n → ℝ in Set.pi Set.univ (fun _ => Set.Ioo 0 1),
          ENNReal.ofReal (∏ j, (1 / ((k j : ℝ) + 1))) * ENNReal.ofReal ((∏ i, x i) ^ (∑ j, k j)) := by
      refine lintegral_congr fun x => ENNReal.ofReal_mul hcoeff
    have hpow : Measurable (fun x : Fin n → ℝ =>
        ENNReal.ofReal ((∏ i, x i) ^ (∑ j, k j))) :=
      ENNReal.measurable_ofReal.comp (hprod.pow_const _)
    rw [hmul, lintegral_const_mul _ hpow]
    rw [lintegral_cube_pow n (∑ j, k j), ← ENNReal.ofReal_mul hcoeff]
    simp [Nat.cast_sum, div_eq_mul_inv]
  · intro k
    refine (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    exact measurable_const.mul (hprod.pow_const _)

end OMA.S_mo_262053.Proof

theorem OMA.solution : type_of% @OMA.S_mo_262053.main :=
  OMA.S_mo_262053.Proof.main_proof
