import OMAStatements.S_mo_101867

open MeasureTheory

private lemma sq_integral_le_integral_sq {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  set m := ∫ x, f x ∂μ
  have hconst : Integrable (fun _ : X => m) μ := integrable_const m
  have hsub : Integrable (fun x => f x ^ 2 - 2 * m * f x + m ^ 2) μ :=
    (hf2.sub (hf.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hnonneg : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg (f x - m))
  have heq : (fun x => (f x - m) ^ 2) = (fun x => f x ^ 2 - 2 * m * f x + m ^ 2) := by
    ext x; ring
  rw [heq] at hnonneg
  have hint : ∫ x, (f x ^ 2 - 2 * m * f x + m ^ 2) ∂μ =
      (∫ x, f x ^ 2 ∂μ) - 2 * m * (∫ x, f x ∂μ) + m ^ 2 := by
    have h1 := integral_add (hf2.sub (hf.const_mul (2 * m))) (integrable_const (m ^ 2))
    have h2 := integral_sub hf2 (hf.const_mul (2 * m))
    have h3 : ∫ x, 2 * m * f x ∂μ = 2 * m * ∫ x, f x ∂μ := integral_const_mul (2 * m) f
    have h4 : ∫ _ : X, m ^ 2 ∂μ = m ^ 2 := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    dsimp only [Pi.sub_apply] at h1 h2
    linarith
  rw [hint] at hnonneg
  change (∫ x, f x ^ 2 ∂μ) - 2 * m * m + m ^ 2 ≥ 0 at hnonneg
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hL hL2 hnonneg hex hconst a
  have hm_nonneg : ∀ b, 0 ≤ ∫ x, L b x ∂μ := fun b => integral_nonneg_of_ae (hnonneg b)
  have hmin_sq : ∀ b, (∀ c, (∫ x, L b x ∂μ) ≤ ∫ x, L c x ∂μ) →
      ∫ x, L b x ^ 2 ∂μ = (∫ x, L b x ∂μ) ^ 2 := by
    intro b hb
    rcases hconst b hb with ⟨c, hc⟩
    have hc2 : (fun x => L b x ^ 2) =ᵐ[μ] fun _ => c ^ 2 := hc.mono (fun x hx => by simp [hx])
    rw [integral_congr_ae hc, integral_congr_ae hc2, integral_const, integral_const,
      probReal_univ, smul_eq_mul, one_mul, smul_eq_mul, one_mul]
  constructor
  · intro ha b
    rw [hmin_sq a ha]
    have h1 : (∫ x, L a x ∂μ) ^ 2 ≤ (∫ x, L b x ∂μ) ^ 2 := by
      nlinarith [ha b, hm_nonneg a, hm_nonneg b]
    exact h1.trans (sq_integral_le_integral_sq μ (L b) (hL b) (hL2 b))
  · intro ha b
    rcases hex with ⟨a₀, ha₀⟩
    have h1 : (∫ x, L a x ∂μ) ^ 2 ≤ ∫ x, L a x ^ 2 ∂μ :=
      sq_integral_le_integral_sq μ (L a) (hL a) (hL2 a)
    have h2 : ∫ x, L a x ^ 2 ∂μ ≤ ∫ x, L a₀ x ^ 2 ∂μ := ha a₀
    have h3 : ∫ x, L a₀ x ^ 2 ∂μ = (∫ x, L a₀ x ∂μ) ^ 2 := hmin_sq a₀ ha₀
    have h4 : (∫ x, L a₀ x ∂μ) ≤ ∫ x, L a x ∂μ := ha₀ a
    have h_eq : ∫ x, L a x ∂μ = ∫ x, L a₀ x ∂μ := by
      nlinarith [hm_nonneg a, hm_nonneg a₀]
    rw [h_eq]
    exact ha₀ b
