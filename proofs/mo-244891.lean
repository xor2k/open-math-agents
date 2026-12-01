import OMAStatements.S_mo_244891

open MeasureTheory ProbabilityTheory Matrix
open OMA.S_mo_244891

private noncomputable def sampleMean {Ω : Type*} {n : ℕ}
    (f : Ω → ℝ) (x : Fin n → Ω) : ℝ :=
  (∑ i, f (x i)) / (n : ℝ)

private noncomputable abbrev sampleLaw {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) (n : ℕ) : Measure (Fin n → Ω) :=
  Measure.pi (fun _ : Fin n ↦ ν)

section
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {n : ℕ} {f : Ω → ℝ}

private lemma integrable_sampleMean (hf : Integrable f ν) :
    Integrable (sampleMean (n := n) f) (sampleLaw ν n) := by
  exact (integrable_finsetSum Finset.univ
    (fun i _ ↦ integrable_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hf)).div_const (n : ℝ)

private lemma integral_sampleMean (hn : 0 < n) (hf : Integrable f ν) :
    ∫ x, sampleMean (n := n) f x ∂(sampleLaw ν n) = ∫ x, f x ∂ν := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  unfold sampleMean
  rw [integral_div, integral_finsetSum _ (fun i _ ↦ integrable_comp_eval hf)]
  have hcoord (i : Fin n) : (∫ x : Fin n → Ω, f (x i) ∂(sampleLaw ν n)) = ∫ x, f x ∂ν :=
    integral_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i) hf.aestronglyMeasurable
  simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn'

-- adapted from `core` in mo-302955.lean
private lemma bounded_sampleMean_tail (hn : 0 < n) {R t : ℝ} (ht : 0 < t)
    (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc 0 R) :
    (sampleLaw ν n).real {x | t / 2 ≤ |sampleMean f x - ∫ y, f y ∂ν|} ≤ R ^ 2 / ((n : ℝ) * t ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf₂ : MemLp f 2 ν := memLp_of_bounded (ae_of_all _ hb) hf.aestronglyMeasurable 2
  let S : (Fin n → Ω) → ℝ := ∑ i : Fin n, fun x ↦ f (x i)
  have hS₂ : MemLp S 2 (sampleLaw ν n) :=
    memLp_finsetSum' _ fun i _ ↦ hf₂.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ ν) i)
  have hmean : sampleMean (n := n) f = fun x ↦ (n : ℝ)⁻¹ * S x := by
    funext x
    simp [sampleMean, S, div_eq_mul_inv, mul_comm]
  have havg₂ : MemLp (sampleMean (n := n) f) 2 (sampleLaw ν n) := by
    rw [hmean]
    exact hS₂.const_mul _
  have hvar : variance (sampleMean (n := n) f) (sampleLaw ν n) ≤ (R / 2) ^ 2 / n := by
    rw [hmean, variance_const_mul, show variance S (sampleLaw ν n) = ∑ _i : Fin n, variance f ν
      from variance_sum_pi (μ := fun _ : Fin n ↦ ν) (X := fun _ ↦ f) (fun _ ↦ hf₂)]
    have hfvar : variance f ν ≤ (R / 2) ^ 2 := by
      simpa using variance_le_sq_of_bounded (ae_of_all _ hb) hf.aemeasurable
    calc
      _ ≤ (n : ℝ)⁻¹ ^ 2 * ∑ _i : Fin n, (R / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ hfvar) (sq_nonneg _)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
  have hcheb := meas_ge_le_variance_div_sq havg₂ (half_pos ht)
  rw [integral_sampleMean hn (hf₂.integrable one_le_two)] at hcheb
  calc
    _ ≤ variance (sampleMean (n := n) f) (sampleLaw ν n) / (t / 2) ^ 2 := by
      simpa only [measureReal_def, ENNReal.toReal_ofReal
        (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    _ ≤ ((R / 2) ^ 2 / n) / (t / 2) ^ 2 :=
      div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ = _ := by ring

private lemma excess_sampleMean_tail (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (hf : Integrable f ν) (hf₀ : ∀ x, 0 ≤ f x) :
    (sampleLaw ν n).real {x | t / 2 ≤ sampleMean f x + ∫ y, f y ∂ν} ≤ 4 * (∫ y, f y ∂ν) / t := by
  have hnonneg : ∀ x : Fin n → Ω, 0 ≤ sampleMean f x + ∫ y, f y ∂ν :=
    fun x ↦ add_nonneg (div_nonneg (Finset.sum_nonneg fun i _ ↦ hf₀ (x i)) (Nat.cast_nonneg n))
      (integral_nonneg hf₀)
  have hInt : Integrable (fun x ↦ sampleMean f x + ∫ y, f y ∂ν) (sampleLaw ν n) :=
    (integrable_sampleMean hf).add (integrable_const _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all (sampleLaw ν n) hnonneg) hInt (t / 2)
  rw [integral_add (integrable_sampleMean hf) (integrable_const _),
    integral_sampleMean hn hf, integral_const, probReal_univ, one_smul] at hmarkov
  apply (le_div_iff₀ ht).2
  linarith

private lemma truncation_bound (hn : 0 < n) {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (hf : Measurable f) (hfint : Integrable f ν) (hf₀ : ∀ x, 0 ≤ f x) :
    (sampleLaw ν n).real {x | t ≤ |sampleMean f x - ∫ y, f y ∂ν|} ≤
      R ^ 2 / ((n : ℝ) * t ^ 2) + 4 * (∫ y, max (f y - R) 0 ∂ν) / t := by
  let g := fun x ↦ min (f x) R
  let h := fun x ↦ max (f x - R) 0
  have hg : Measurable g := hf.min measurable_const
  have hg_range : ∀ x, g x ∈ Set.Icc 0 R :=
    fun x ↦ ⟨le_min (hf₀ x) hR.le, min_le_right _ _⟩
  have hgint : Integrable g ν :=
    (memLp_of_bounded (ae_of_all _ hg_range) hg.aestronglyMeasurable 2).integrable one_le_two
  have hh₀ : ∀ x, 0 ≤ h x := fun _ ↦ le_max_right _ _
  have hsplit : ∀ x, f x = g x + h x := by
    intro x
    dsimp [g, h]
    rcases le_total (f x) R with hx | hx
    · rw [min_eq_left hx, max_eq_right (sub_nonpos.mpr hx), add_zero]
    · rw [min_eq_right hx, max_eq_left (sub_nonneg.mpr hx)]
      ring
  have hhint : Integrable h ν := by
    have heq : h = fun x ↦ f x - g x := by
      funext x
      linarith [hsplit x]
    rw [heq]
    exact hfint.sub hgint
  have hmean : (∫ y, f y ∂ν) = (∫ y, g y ∂ν) + ∫ y, h y ∂ν := by
    rw [← integral_add hgint hhint]
    exact integral_congr_ae (ae_of_all _ hsplit)
  have hsample (x : Fin n → Ω) : sampleMean f x = sampleMean g x + sampleMean h x := by
    unfold sampleMean
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (fun v : ℝ ↦ v / (n : ℝ)) (Finset.sum_congr rfl fun i _ ↦ hsplit (x i))
  let A : Set (Fin n → Ω) := {x | t / 2 ≤ |sampleMean g x - ∫ y, g y ∂ν|}
  let B : Set (Fin n → Ω) := {x | t / 2 ≤ sampleMean h x + ∫ y, h y ∂ν}
  have hsubset : {x | t ≤ |sampleMean f x - ∫ y, f y ∂ν|} ⊆ A ∪ B := by
    intro x hx
    by_contra hx'
    have ha : |sampleMean g x - ∫ y, g y ∂ν| < t / 2 :=
      lt_of_not_ge fun hxA ↦ hx' (Or.inl hxA)
    have hb : sampleMean h x + ∫ y, h y ∂ν < t / 2 :=
      lt_of_not_ge fun hxB ↦ hx' (Or.inr hxB)
    have htail : |sampleMean h x - ∫ y, h y ∂ν| ≤ sampleMean h x + ∫ y, h y ∂ν := by
      rw [sub_eq_add_neg]
      calc
        _ ≤ |sampleMean h x| + |-(∫ y, h y ∂ν)| := abs_add_le _ _
        _ = _ := by
          have hnonneg : 0 ≤ sampleMean h x :=
            div_nonneg (Finset.sum_nonneg fun i _ ↦ hh₀ (x i)) (Nat.cast_nonneg n)
          rw [abs_neg, abs_of_nonneg (integral_nonneg hh₀), abs_of_nonneg hnonneg]
    change t ≤ |sampleMean f x - ∫ y, f y ∂ν| at hx
    rw [hsample x, hmean, add_sub_add_comm] at hx
    linarith [abs_add_le (sampleMean g x - ∫ y, g y ∂ν) (sampleMean h x - ∫ y, h y ∂ν)]
  calc
    _ ≤ (sampleLaw ν n).real (A ∪ B) := measureReal_mono hsubset
    _ ≤ (sampleLaw ν n).real A + (sampleLaw ν n).real B := measureReal_union_le _ _
    _ ≤ _ := add_le_add (bounded_sampleMean_tail hn ht hg hg_range)
      (excess_sampleMean_tail hn ht hhint hh₀)

end

theorem OMA.solution : type_of% @OMA.S_mo_244891.main := by
  intro d n P Q hP hQ hn ν μ m hmean R t hR ht
  have hw : Measurable (weight P Q) := by
    apply Continuous.measurable
    unfold weight Matrix.mulVec dotProduct
    dsimp only
    fun_prop
  have hm : 0 < m :=
    div_pos (Real.sqrt_pos.2 hP.det_pos) (Real.sqrt_pos.2 hQ.det_pos)
  have hwint : Integrable (weight P Q) ν := by
    by_contra h
    rw [integral_undef h] at hmean
    exact hm.ne' hmean.symm
  rw [← hmean]
  exact truncation_bound hn hR ht hw hwint (fun x ↦ (Real.exp_pos _).le)
