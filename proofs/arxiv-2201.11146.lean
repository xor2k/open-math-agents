import OMAStatements.S_arxiv_2201_11146

open OMA.S_arxiv_2201_11146
open MeasureTheory

lemma OMA.arxiv220111146_spatial_moment
    (f : ℝ → ℝ) (a s : ℝ)
    (h₀ : Integrable f)
    (h₁ : Integrable (fun x => f x * (x - a)))
    (h₂ : Integrable (fun x => f x * (x - a) ^ 2)) :
    (∫ x, (f (x + s) - f x) * (x - a) ^ 2) =
      -(2 * (∫ x, f x * (x - a))) * s + (∫ x, f x) * s ^ 2 := by
  let g : ℝ → ℝ := fun x =>
    f x * (x - a) ^ 2 - (2 * s) * (f x * (x - a)) + s ^ 2 * f x
  have hg : Integrable g :=
    (h₂.sub (h₁.const_mul (2 * s))).add (h₀.const_mul (s ^ 2))
  have hg_apply (x : ℝ) : g (x + s) = f (x + s) * (x - a) ^ 2 := by
    dsimp only [g]
    ring
  have hpres := measurePreserving_add_right (volume : Measure ℝ) s
  have hshift : Integrable (fun x => f (x + s) * (x - a) ^ 2) := by
    have hcomp : Integrable (fun x => g (x + s)) :=
      (hpres.integrable_comp hg.aestronglyMeasurable).2 hg
    simpa only [hg_apply] using hcomp
  have hchange : (∫ x, f (x + s) * (x - a) ^ 2) = ∫ x, g x := by
    simpa only [hg_apply] using
      hpres.integral_comp (MeasurableEquiv.addRight s).measurableEmbedding g
  have hsum :
      (∫ x, g x) =
        (∫ x, f x * (x - a) ^ 2 - (2 * s) * (f x * (x - a))) +
          (∫ x, s ^ 2 * f x) :=
    integral_add (h₂.sub (h₁.const_mul (2 * s))) (h₀.const_mul (s ^ 2))
  have hdifference :
      (∫ x, f x * (x - a) ^ 2 - (2 * s) * (f x * (x - a))) =
        (∫ x, f x * (x - a) ^ 2) - (∫ x, (2 * s) * (f x * (x - a))) :=
    integral_sub h₂ (h₁.const_mul (2 * s))
  calc
    _ = ∫ x, f (x + s) * (x - a) ^ 2 - f x * (x - a) ^ 2 := by
      simp only [sub_mul]
    _ = (∫ x, f (x + s) * (x - a) ^ 2) - (∫ x, f x * (x - a) ^ 2) :=
      integral_sub hshift h₂
    _ = _ := by
      rw [hchange, hsum, hdifference]
      simp only [integral_const_mul]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_11146.main := by
  intro c ω t δ mass x₀ ν q hmass hne h₀ h₁ h₂ hω₁ hω₂ hprod hzero hderiv
  let F : ℝ × ℝ → ℝ := fun p => interaction (c t) ω p.1 p.2 * q p.1 ^ 2
  have hF : Integrable F ((volume : Measure ℝ).prod ν) := hprod
  let A : ℝ := -(2 * (∫ x, c t x * q x))
  have hslice (ξ : ℝ) :
      (∫ x, F (x, ξ)) = A * (ω ξ * ξ) + mass * (ω ξ * ξ ^ 2) := by
    calc
      _ = ∫ x, ((c t (x + ξ) - c t x) * q x ^ 2) * ω ξ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change ((c t (x + ξ) - c t x) * ω ξ) * q x ^ 2 =
            ((c t (x + ξ) - c t x) * q x ^ 2) * ω ξ
          ring
      _ = (∫ x, (c t (x + ξ) - c t x) * (x - x₀) ^ 2) * ω ξ :=
        integral_mul_const _ _
      _ = _ := by
        rw [OMA.arxiv220111146_spatial_moment (c t) x₀ ξ h₀ h₁ h₂, hmass]
        dsimp only [A, q]
        ring
  have hweighted :
      (∫ x, (∫ ξ, interaction (c t) ω x ξ ∂ν) * q x ^ 2) =
        mass * (∫ ξ, ω ξ * ξ ^ 2 ∂ν) := by
    calc
      _ = ∫ x, (∫ ξ, F (x, ξ) ∂ν) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          (integral_mul_const (q x ^ 2) (fun ξ => interaction (c t) ω x ξ)).symm
      _ = ∫ p, F p ∂((volume : Measure ℝ).prod ν) :=
        (integral_prod F hF).symm
      _ = ∫ ξ, (∫ x, F (x, ξ)) ∂ν :=
        integral_prod_symm F hF
      _ = ∫ ξ, (A * (ω ξ * ξ) + mass * (ω ξ * ξ ^ 2)) ∂ν :=
        integral_congr_ae (Filter.Eventually.of_forall hslice)
      _ = _ := by
        rw [integral_add (hω₁.const_mul A) (hω₂.const_mul mass)]
        simp only [integral_const_mul, hzero, mul_zero, zero_add]
  have hdiv : (mass * (∫ ξ, ω ξ * ξ ^ 2 ∂ν)) / mass = ∫ ξ, ω ξ * ξ ^ 2 ∂ν :=
    (div_eq_iff hne).2 (mul_comm _ _)
  rw [hweighted, hdiv] at hderiv
  exact hderiv
