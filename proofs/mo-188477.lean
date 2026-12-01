import OMAStatements.S_mo_188477

open OMA.S_mo_188477
open scoped BigOperators
open Set Finset MeasureTheory

private theorem barycenter_apply {d n : ℕ} (p : Fin n → Space d) (w : Fin n → ℝ) :
    barycenter p w = ∑ i, w i • p i := by
  simp only [barycenter, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]

private theorem continuous_cost {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    Continuous (fun w : Fin n → ℝ => ∑ i, w i * f (p i)) := by
  fun_prop

private theorem interpolant_attains {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ)
    {x : Space d} (hx : x ∈ sampleHull p) :
    ∃ w ∈ stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x},
      (∑ i, w i * f (p i)) = interpolant p f x ∧
      ∀ v ∈ stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x},
        (∑ i, w i * f (p i)) ≤ ∑ i, v i * f (p i) := by
  have hcompact : IsCompact (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x}) :=
    (isCompact_stdSimplex ℝ _).inter_right
      (isClosed_singleton.preimage (barycenter p).continuous_of_finiteDimensional)
  obtain ⟨v, hv, hvx⟩ := hx
  obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn ⟨v, hv, hvx⟩
    (continuous_cost p f).continuousOn
  have hleast : IsLeast
      ((fun u : Fin n → ℝ => ∑ i, u i * f (p i)) ''
        (stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x})) (∑ i, w i * f (p i)) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact isMinOn_iff.mp hmin u hu
  exact ⟨w, hw, hleast.csInf_eq.symm, isMinOn_iff.mp hmin⟩

private theorem measurable_interpolant {d n : ℕ} (p : Fin n → Space d) (f : Space d → ℝ) :
    Measurable (interpolant p f) := by
  apply measurable_of_Iic
  intro t
  let S := stdSimplex ℝ (Fin n) ∩ (fun w : Fin n → ℝ => ∑ i, w i * f (p i)) ⁻¹' Iic t
  have hS : MeasurableSet (barycenter p '' S) :=
    (((isCompact_stdSimplex ℝ _).inter_right (isClosed_Iic.preimage (continuous_cost p f))).image
      (barycenter p).continuous_of_finiteDimensional).isClosed.measurableSet
  have hHull : MeasurableSet (sampleHull p) :=
    ((isCompact_stdSimplex ℝ _).image
      (barycenter p).continuous_of_finiteDimensional).isClosed.measurableSet
  have hsub : interpolant p f ⁻¹' Iic t =
      (barycenter p '' S) ∪ ((sampleHull p)ᶜ ∩ {x : Space d | 0 ≤ t}) := by
    ext x
    change interpolant p f x ≤ t ↔ x ∈ barycenter p '' S ∨ (x ∉ sampleHull p ∧ 0 ≤ t)
    by_cases hx : x ∈ sampleHull p
    · obtain ⟨w, hw, heq, hmin⟩ := interpolant_attains p f hx
      constructor
      · intro ht
        exact Or.inl ⟨w, ⟨hw.1, heq.trans_le ht⟩, hw.2⟩
      · rintro (⟨v, hv, hvx⟩ | ⟨hn, _⟩)
        · exact heq.symm.trans_le ((hmin v ⟨hv.1, hvx⟩).trans hv.2)
        · exact (hn hx).elim
    · have hEmpty : stdSimplex ℝ (Fin n) ∩ barycenter p ⁻¹' {x} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro w hw
        exact hx ⟨w, hw.1, hw.2⟩
      have hn : x ∉ barycenter p '' S := by
        rintro ⟨w, hw, hwx⟩
        exact hx ⟨w, hw.1, hwx⟩
      simp [interpolant, hEmpty, Real.sInf_empty, hx, hn]
  rw [hsub]
  exact hS.union (hHull.compl.inter (by
    by_cases ht : 0 ≤ t <;> simp [ht]))

private theorem interpolant_sub_le {d n : ℕ} (p : Fin n → Space d) (f g : Space d → ℝ)
    {B : ℝ} (hB : ∀ i, f (p i) - g (p i) ≤ B) {x : Space d} (hx : x ∈ sampleHull p) :
    interpolant p f x - interpolant p g x ≤ B := by
  obtain ⟨w, hw, hg, _⟩ := interpolant_attains p g hx
  obtain ⟨v, _, hf, hmin⟩ := interpolant_attains p f hx
  have hw₀ : ∀ i, 0 ≤ w i := hw.1.1
  have hw₁ : ∑ i, w i = 1 := hw.1.2
  calc
    interpolant p f x - interpolant p g x
        ≤ (∑ i, w i * f (p i)) - ∑ i, w i * g (p i) := by
          rw [← hf, ← hg]
          exact sub_le_sub_right (hmin w hw) _
    _ = ∑ i, w i * (f (p i) - g (p i)) := by simp only [mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ i, w i * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB i) (hw₀ i)
    _ = B := by rw [← Finset.sum_mul, hw₁, one_mul]

-- The simplex weights preserve the sample discrepancy bound on each fiber.
theorem OMA.solution : type_of% @OMA.S_mo_188477.main := by
  classical
  intro d n p f g c₁ c₂ B hn _ hp _ _ hdist hB hsample
  have hHull : IsCompact (sampleHull p) :=
    (isCompact_stdSimplex ℝ _).image (barycenter p).continuous_of_finiteDimensional
  have hconv : Convex ℝ (sampleHull p) := (convex_stdSimplex ℝ _).linear_image (barycenter p)
  have hcube : sampleHull p ⊆ Set.Icc 0 1 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [barycenter_apply]
    exact (convex_Icc (𝕜 := ℝ) (0 : Space d) 1).sum_mem
      (fun i _ => hw.1 i) hw.2 (fun i _ => hp i)
  have hpHull (i : Fin n) : p i ∈ sampleHull p := by
    refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
    rw [barycenter_apply]
    simp [Pi.single_apply, ite_smul]
  have hcount : sampleCount p (sampleHull p) = n := by
    unfold sampleCount
    rw [Finset.filter_eq_self.mpr fun i _ => hpHull i]
    simp
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hvol : volume.real (sampleHull p) ≤ c₂ := by
    have h := (hdist (sampleHull p) hconv hcube (hcount.symm ▸ hn)).2
    rw [hcount, mul_comm, mul_div_cancel_right₀ _ hnR] at h
    exact h
  have hbound (x : Space d) (hx : x ∈ sampleHull p) :
      (interpolant p f x - interpolant p g x)^2 ≤ B^2 := by
    rw [sq_le_sq, abs_of_nonneg hB, abs_sub_le_iff]
    exact ⟨interpolant_sub_le p f g (fun i => (abs_sub_le_iff.mp (hsample i)).1) hx,
      interpolant_sub_le p g f (fun i => (abs_sub_le_iff.mp (hsample i)).2) hx⟩
  have hae : ∀ᵐ x ∂volume.restrict (sampleHull p),
      (interpolant p f x - interpolant p g x)^2 ≤ B^2 :=
    (ae_restrict_mem hHull.isClosed.measurableSet).mono hbound
  have hconst : IntegrableOn (fun _ : Space d => B^2) (sampleHull p) :=
    integrableOn_const hHull.measure_lt_top.ne
  have hmeas : Measurable (fun x => (interpolant p f x - interpolant p g x)^2) :=
    ((measurable_interpolant p f).sub (measurable_interpolant p g)).pow_const _
  have hint : IntegrableOn (fun x => (interpolant p f x - interpolant p g x)^2) (sampleHull p) :=
    hconst.mono' hmeas.aestronglyMeasurable (hae.mono fun x hx => by
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)])
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ _ in sampleHull p, B^2 := integral_mono_ae hint hconst hae
    _ = volume.real (sampleHull p) * B^2 := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
    _ ≤ c₂ * B^2 := mul_le_mul_of_nonneg_right hvol (sq_nonneg B)
