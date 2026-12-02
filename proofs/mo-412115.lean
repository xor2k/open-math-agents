import OMAStatements.S_mo_412115

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_412115.main := by
  intro X _ μ R α A B w z p q G f D hR hA hB hα hbounds hsupport hw hG hF₀ hF₁
  let F₀ := fun x => (z x * q x + p x ^ 2) * ‖f x‖ ^ 2
  let F₁ := fun x => (p x : ℂ) * star (f x) * D x
  let t := α / R ^ 2
  have hR₂ : 0 < R ^ 2 := pow_pos hR 2
  have ht : 1 ≤ t := (le_div_iff₀ hR₂).2 <|
    (mul_le_mul_of_nonneg_right (le_max_left 1 (A ^ 2 + B)) hR₂.le).trans hα
  have hK : A ^ 2 + B ≤ t := (le_div_iff₀ hR₂).2 <|
    (mul_le_mul_of_nonneg_right (le_max_right 1 (A ^ 2 + B)) hR₂.le).trans hα
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have hα₀ : 0 ≤ α := by
    simpa using (le_div_iff₀ hR₂).1 ht₀
  have hscale₀ : 0 ≤ 2 * α := by positivity
  have hscale₁ : 0 ≤ 8 * α / R := by positivity
  have ht_sq : t ≤ t ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right ht ht₀
  have hcoeff : (A ^ 2 + B) + 2 * A ^ 2 ≤ 4 * t ^ 2 := by
    linarith only [hK, hB, ht_sq, sq_nonneg t]
  have hpoint : ∀ x, 2 * α * |F₀ x| + 8 * α / R * ‖F₁ x‖ ≤
      8 * α ^ 3 / R ^ 4 * (w x ^ 2 * ‖f x‖ ^ 2) + 4 * α / R ^ 2 * G x ^ 2 := by
    intro x
    obtain ⟨hz, hp, hq, hD⟩ := hbounds x
    let u := w x * ‖f x‖
    let v := G x / R
    have hterms : |F₀ x| ≤ (A ^ 2 + B) * u ^ 2 ∧ ‖F₁ x‖ ≤ A * u * G x := by
      by_cases hf : f x = 0
      · simp [F₀, F₁, u, hf]
      have hw₁ := hsupport x hf
      have hw₀ : 0 ≤ w x := zero_le_one.trans hw₁
      have hw_sq : w x ≤ w x ^ 2 := by
        simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hw₁ hw₀
      have hp_sq : p x ^ 2 ≤ A ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (p x)) hA).2 hp
      constructor
      · have hzq : |z x * q x| ≤ w x * B := by
          rw [abs_mul]
          exact mul_le_mul hz hq (abs_nonneg _) hw₀
        have hpot : |z x * q x + p x ^ 2| ≤ (A ^ 2 + B) * w x ^ 2 := calc
          _ ≤ |z x * q x| + |p x ^ 2| := abs_add_le _ _
          _ ≤ w x * B + A ^ 2 := by
            rw [abs_of_nonneg (sq_nonneg (p x))]
            exact add_le_add hzq hp_sq
          _ ≤ _ := by
            have hB' := mul_le_mul_of_nonneg_left hw_sq hB
            have hA' := mul_le_mul_of_nonneg_left (hw₁.trans hw_sq) (sq_nonneg A)
            nlinarith only [hB', hA']
        dsimp [F₀, u]
        rw [abs_mul, abs_of_nonneg (sq_nonneg ‖f x‖), mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hpot (sq_nonneg _)
      · have hnorm : ‖f x‖ ≤ u := by
          simpa only [u, one_mul] using mul_le_mul_of_nonneg_right hw₁ (norm_nonneg (f x))
        have hu : 0 ≤ u := (norm_nonneg _).trans hnorm
        simp only [F₁, norm_mul, Complex.norm_real, norm_star]
        exact mul_le_mul (mul_le_mul hp hnorm (norm_nonneg _) hA) hD
          (norm_nonneg _) (mul_nonneg hA hu)
    have hmix : ‖F₁ x‖ / R ≤ A * u * v := by
      change ‖F₁ x‖ / R ≤ A * u * (G x / R)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hterms.2 hR.le
    calc
      _ = 2 * α * (|F₀ x| + 4 * (‖F₁ x‖ / R)) := by ring
      _ ≤ 2 * α * ((A ^ 2 + B) * u ^ 2 + 4 * (A * u * v)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hterms.1 (mul_le_mul_of_nonneg_left hmix (by norm_num))) hscale₀
      _ ≤ 2 * α * (4 * t ^ 2 * u ^ 2 + 2 * v ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hscale₀
        nlinarith only [sq_nonneg (A * u - v),
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg u)]
      _ = _ := by
        dsimp [t, u, v]
        field_simp
        ring
  have hmass₀ : Integrable (fun x => |F₀ x|) μ := hF₀.abs
  have hmass₁ : Integrable (fun x => ‖F₁ x‖) μ := hF₁.norm
  have hreal : |∫ x, F₀ x ∂μ| ≤ ∫ x, |F₀ x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F₀
  have hcomplex := norm_integral_le_integral_norm (μ := μ) F₁
  have hintegral :
      (∫ x, 2 * α * |F₀ x| + 8 * α / R * ‖F₁ x‖ ∂μ) ≤
        ∫ x, 8 * α ^ 3 / R ^ 4 * (w x ^ 2 * ‖f x‖ ^ 2) +
          4 * α / R ^ 2 * G x ^ 2 ∂μ :=
    integral_mono ((hmass₀.const_mul _).add (hmass₁.const_mul _))
      ((hw.const_mul _).add (hG.const_mul _)) hpoint
  rw [integral_add (hmass₀.const_mul _) (hmass₁.const_mul _),
    integral_add (hw.const_mul _) (hG.const_mul _)] at hintegral
  simp only [integral_const_mul] at hintegral
  change |2 * α * (∫ x, F₀ x ∂μ)| + ‖(8 * α / R : ℝ) • (Complex.I *
    (∫ x, F₁ x ∂μ))‖ ≤ _
  rw [abs_mul, abs_of_nonneg hscale₀, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale₁,
    norm_mul, Complex.norm_I, one_mul]
  calc
    _ ≤ 2 * α * (∫ x, |F₀ x| ∂μ) + (8 * α / R) * (∫ x, ‖F₁ x‖ ∂μ) :=
      add_le_add (mul_le_mul_of_nonneg_left hreal hscale₀)
        (mul_le_mul_of_nonneg_left hcomplex hscale₁)
    _ ≤ _ := by
      convert hintegral using 1
      ring
