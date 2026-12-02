import OMAStatements.S_mo_135927
import Mathlib

namespace MO135927
open Real

noncomputable def g (y : ℝ) : ℝ := (cos (2 * π * y) + cos (2 * π * (√2 * y))) / 2

theorem near (ε : ℝ) (hε : 0 < ε) : ∃ y, g y < -1 + ε := by
  have hc : ContinuousAt (fun e : ℝ => cos (π * e)) 0 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousAt
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hc ε hε
  have hdense : Dense (AddSubgroup.closure {(2 * √2 : ℝ), 2} : Set ℝ) := by
    rw [dense_addSubgroupClosure_pair_iff]
    have : (2 * √2) / 2 = √2 := by ring
    rw [this]; exact irrational_sqrt_two
  obtain ⟨z, hz, hz1, hz2⟩ := hdense.exists_between (show (1 - √2 - δ) < 1 - √2 + δ by linarith)
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hz
  obtain ⟨k, m, rfl⟩ := hz
  refine ⟨((2 * k + 1 : ℝ)) / 2, ?_⟩
  set e : ℝ := (k • (2 * √2) + m • (2:ℝ)) - (1 - √2) with he
  have hel : |e - 0| < δ := by
    rw [sub_zero, abs_lt]; constructor <;> linarith
  have h1 := hδ' (x := e) (by simpa [Real.dist_eq] using hel)
  have h0 : cos (π * 0) = 1 := by simp
  rw [Real.dist_eq, h0] at h1
  have hk : cos (2 * π * ((2 * k + 1 : ℝ) / 2)) = -1 := by
    have : 2 * π * ((2 * k + 1 : ℝ) / 2) = π + k * (2 * π) := by ring
    rw [this, cos_add_int_mul_two_pi]; simp
  have hm : cos (2 * π * (√2 * ((2 * k + 1 : ℝ) / 2))) = -cos (π * e) := by
    have : 2 * π * (√2 * ((2 * k + 1 : ℝ) / 2)) = (π * e + π) + ((-m : ℤ) : ℝ) * (2 * π) := by
      simp only [he, zsmul_eq_mul]; push_cast; ring
    rw [this, cos_add_int_mul_two_pi, cos_add_pi]
  unfold g
  rw [hk, hm]
  have := (abs_lt.1 h1).1
  linarith [(abs_lt.1 h1).2, cos_le_one (π * e)]

theorem notattained : ¬ ∃ x : ℝ, ∀ y, g x ≤ g y := by
  rintro ⟨x, hx⟩
  have hge : ∀ y, -1 ≤ g y := fun y => by
    unfold g; linarith [neg_one_le_cos (2 * π * y), neg_one_le_cos (2 * π * (√2 * y))]
  rcases (hge x).lt_or_eq with h | h
  · obtain ⟨y, hy⟩ := near ((g x + 1) / 2) (by linarith)
    linarith [hx y]
  · unfold g at h
    have c1 : cos (2 * π * x) = -1 := by linarith [neg_one_le_cos (2 * π * x), neg_one_le_cos (2 * π * (√2 * x))]
    have c2 : cos (2 * π * (√2 * x)) = -1 := by linarith [neg_one_le_cos (2 * π * x), neg_one_le_cos (2 * π * (√2 * x))]
    obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 c1
    obtain ⟨m, hm⟩ := Real.cos_eq_neg_one_iff.1 c2
    have hx' : x = (2 * k + 1) / 2 := by
      have := Real.pi_pos
      field_simp at hk ⊢; nlinarith
    have hy' : √2 * x = (2 * m + 1) / 2 := by
      have := Real.pi_pos
      field_simp at hm ⊢; nlinarith
    rw [hx'] at hy'
    have hk0 : (2 * k + 1 : ℝ) ≠ 0 := by
      have : (2 * k + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    exact irrational_sqrt_two ⟨(2 * m + 1) / (2 * k + 1), by
      push_cast; rw [div_eq_iff hk0]; linarith⟩
end MO135927

namespace OMA.S_mo_135927
open MeasureTheory

noncomputable def u : Space 1 := EuclideanSpace.single 0 1

noncomputable def μ0 : Measure (Space 1) :=
  (4 : ENNReal)⁻¹ • (Measure.dirac u + Measure.dirac (-u) + Measure.dirac ((√2 : ℝ) • u) + Measure.dirac (-((√2 : ℝ) • u)))

theorem inner_u (ξ : Space 1) (t : ℝ) : inner ℝ ξ (t • u) = t * ξ 0 := by
  simp [u, inner_smul_right, EuclideanSpace.inner_single_right]


theorem T_eq (ξ : Space 1) : transform μ0 ξ = MO135927.g (ξ 0) := by
  have hint : ∀ a : Space 1, Integrable (fun x : Space 1 => Real.cos (2 * Real.pi * inner ℝ ξ x)) (Measure.dirac a) := by
    intro a
    exact integrable_dirac enorm_lt_top
  have hu : inner ℝ ξ u = ξ 0 := by simpa using inner_u ξ 1
  unfold transform μ0
  rw [integral_smul_measure, integral_add_measure ((hint _).add_measure (hint _) |>.add_measure (hint _)) (hint _),
    integral_add_measure ((hint _).add_measure (hint _)) (hint _), integral_add_measure (hint _) (hint _),
    integral_dirac, integral_dirac, integral_dirac, integral_dirac]
  simp only [inner_neg_right, inner_smul_right, hu, Real.cos_neg]
  have h4 : ((4 : ENNReal)⁻¹).toReal = 1 / 4 := by
    rw [ENNReal.toReal_inv]; norm_num
  rw [h4, smul_eq_mul]
  unfold MO135927.g
  simp only [mul_neg, Real.cos_neg, smul_eq_mul]
  ring_nf

theorem norm_u : ‖u‖ = 1 := by simp [u]

theorem mem_ball (t : ℝ) (ht : |t| ≤ 2) : t • u ∈ Metric.closedBall (0 : Space 1) 2 := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_u]; simpa using ht

theorem two_le : √2 ≤ 2 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem μ_supp : μ0 (Metric.closedBall (0 : Space 1) 2)ᶜ = 0 := by
  have hm : MeasurableSet (Metric.closedBall (0 : Space 1) 2)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have h1 : u ∈ Metric.closedBall (0 : Space 1) 2 := by simpa using mem_ball 1 (by norm_num)
  have h2 : -u ∈ Metric.closedBall (0 : Space 1) 2 := by simpa using mem_ball (-1) (by norm_num)
  have h3 : (√2 : ℝ) • u ∈ Metric.closedBall (0 : Space 1) 2 := mem_ball _ (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact two_le)
  have h4 : -((√2 : ℝ) • u) ∈ Metric.closedBall (0 : Space 1) 2 := by
    simpa using mem_ball (-√2) (by rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]; exact two_le)
  unfold μ0
  simp [Measure.dirac_apply' _ hm, h1, h2, h3, h4]

theorem μ_refl : Measure.map (fun x : Space 1 => -x) μ0 = μ0 := by
  unfold μ0
  rw [Measure.map_smul, Measure.map_add _ _ measurable_neg, Measure.map_add _ _ measurable_neg,
    Measure.map_add _ _ measurable_neg]
  have hd : ∀ a : Space 1, Measure.map (Neg.neg : Space 1 → Space 1) (Measure.dirac a) = Measure.dirac (-a) :=
    fun a => Measure.map_dirac (f := Neg.neg) a
  rw [hd, hd, hd, hd, neg_neg, neg_neg]
  congr 1
  abel

theorem μ_prob : IsProbabilityMeasure μ0 := by
  constructor
  unfold μ0
  simp
  have : (4 : ENNReal)⁻¹ + 4⁻¹ + 4⁻¹ + 4⁻¹ = 4⁻¹ * 4 := by ring
  rw [this]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem disproof_aux : ¬ (∀ (d : ℕ) (P : Set (Space d))
    (hcompact : IsCompact P) (hconvex : Convex ℝ P)
    (hinterior : (interior P).Nonempty) (hsymm : ∀ x, x ∈ P ↔ -x ∈ P)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hsupport : μ Pᶜ = 0)
    (hreflect : Measure.map (fun x : Space d => -x) μ = μ),
    ∃ ξ : Space d, ∀ η : Space d, transform μ ξ ≤ transform μ η) := by
  intro H
  have := μ_prob
  obtain ⟨ξ, hξ⟩ := H 1 (Metric.closedBall 0 2) (isCompact_closedBall _ _) (convex_closedBall _ _)
    ⟨0, by rw [interior_closedBall _ (by norm_num)]; simp⟩ (by intro x; simp) μ0 μ_supp μ_refl
  refine MO135927.notattained ⟨ξ 0, fun y => ?_⟩
  have := hξ (EuclideanSpace.single 0 y)
  rw [T_eq, T_eq] at this
  simpa [PiLp.single_apply] using this


end OMA.S_mo_135927

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135927.main) := OMA.S_mo_135927.disproof_aux
