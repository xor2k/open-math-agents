import OMAStatements.S_mo_269433
import Mathlib

/-!
Disproof.  Take `n = 1`, `lam = 1`, `Lam = 3` and the single coefficient `a(x) = 2 + sin (x ^ 2)`,
which is smooth with `1 ≤ a ≤ 3`.  For `x > 0` the distance to the origin is `x`, so
`div(A ∇ρ)(x) = a'(x) = 2 x cos (x ^ 2)`.  At `x = m * sqrt (2 π)` (`m` a positive integer) this is
`2 x ≥ 2 m`, which exceeds `K₁ / x + K₂` once `m` is large.  The same `A` defeats every pair
`K₁, K₂`, so the estimate fails even with constants allowed to depend on `A`.
-/

namespace OMA.P_mo_269433

open Filter Topology

/-- the one-dimensional Euclidean space -/
abbrev E : Type := EuclideanSpace ℝ (Fin 1)

/-- the coordinate functional -/
noncomputable abbrev pr : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)

/-- the coefficient field `a(x) = 2 + sin (x ^ 2)` as a `1 × 1` matrix -/
noncomputable def A (x : E) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 2 + Real.sin ((x 0) ^ 2)

lemma norm_eq (z : E) : ‖z‖ = |z 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

lemma fderiv_norm_pos (y : E) (hy : 0 < y 0) :
    fderiv ℝ (fun z : E => ‖z‖) y = pr := by
  have h : (fun z : E => ‖z‖) =ᶠ[𝓝 y] (fun z => pr z) := by
    have h0 : ∀ᶠ z in 𝓝 y, 0 < pr z := pr.continuous.continuousAt.eventually (lt_mem_nhds hy)
    filter_upwards [h0] with z hz
    have hz' : 0 < z 0 := hz
    rw [norm_eq, abs_of_pos hz']
    rfl
  rw [h.fderiv_eq]
  exact ContinuousLinearMap.fderiv _

lemma key (x : E) (hx : 0 < x 0) :
    OMA.S_mo_269433.divAGradDist 1 A x = 2 * x 0 * Real.cos ((x 0) ^ 2) := by
  unfold OMA.S_mo_269433.divAGradDist
  simp only [Fin.sum_univ_one]
  have h : (fun y : E => A y 0 0 *
      fderiv ℝ (fun z : E => ‖z‖) y (EuclideanSpace.single 0 1)) =ᶠ[𝓝 x]
      (fun y : E => 2 + Real.sin ((pr y) ^ 2)) := by
    have h0 : ∀ᶠ z in 𝓝 x, 0 < pr z := pr.continuous.continuousAt.eventually (lt_mem_nhds hx)
    filter_upwards [h0] with y hy
    rw [fderiv_norm_pos y hy]
    simp [A]
  rw [h.fderiv_eq]
  have h1 : HasDerivAt (fun t : ℝ => 2 + Real.sin (t ^ 2)) (2 * x 0 * Real.cos ((x 0) ^ 2)) (x 0) := by
    have h2 := ((hasDerivAt_pow 2 (x 0)).sin).const_add 2
    refine h2.congr_deriv ?_
    simp
    ring
  have hd : HasFDerivAt (fun y : E => 2 + Real.sin ((pr y) ^ 2))
      ((2 * x 0 * Real.cos ((x 0) ^ 2)) • pr) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => 2 + Real.sin (t ^ 2)) (f := fun y : E => pr y)
      x h1 pr.hasFDerivAt
  rw [hd.fderiv]
  simp

end OMA.P_mo_269433

open OMA.P_mo_269433 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269433.main) := by
  intro hmain
  obtain ⟨K₁, K₂, hK⟩ := hmain 1 1 3 le_rfl one_pos (by norm_num)
  have hsin : ∀ t : ℝ, 1 ≤ 2 + Real.sin t ∧ 2 + Real.sin t ≤ 3 := fun t =>
    ⟨by linarith [Real.neg_one_le_sin t], by linarith [Real.sin_le_one t]⟩
  have hA := hK A
    (by
      intro i j
      have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E => 2 + Real.sin ((pr x) ^ 2)) :=
        contDiff_const.add (Real.contDiff_sin.comp (pr.contDiff.pow 2))
      exact this)
    (by
      intro x
      ext i j
      rfl)
    (by
      intro x v w
      simp only [Fin.sum_univ_one, norm_eq, A]
      obtain ⟨h1, h2⟩ := hsin ((x 0) ^ 2)
      set a := 2 + Real.sin ((x 0) ^ 2)
      have e : v 0 * a * w 0 = a * (v 0 * w 0) := by ring
      have h3 : v 0 * w 0 ≤ |v 0| * |w 0| := by
        rw [← abs_mul]
        exact le_abs_self _
      have h4 : 0 ≤ |v 0| * |w 0| := by positivity
      rw [e]
      nlinarith)
    (by
      intro x v
      simp only [Fin.sum_univ_one, norm_eq, A, sq_abs]
      obtain ⟨h1, h2⟩ := hsin ((x 0) ^ 2)
      nlinarith [sq_nonneg (v 0)])
  obtain ⟨m, hm⟩ := exists_nat_gt (|K₁| + |K₂| + 1)
  have hm1 : (1 : ℝ) ≤ m := by linarith [abs_nonneg K₁, abs_nonneg K₂]
  have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  set t : ℝ := m * Real.sqrt (2 * Real.pi) with ht
  have htm : (m : ℝ) ≤ t := by
    rw [ht]
    nlinarith
  have ht1 : (1 : ℝ) ≤ t := le_trans hm1 htm
  have htsq : t ^ 2 = ((m ^ 2 : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [ht, mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hcos : Real.cos (t ^ 2) = 1 := by
    rw [htsq]
    exact Real.cos_nat_mul_two_pi _
  let x : E := EuclideanSpace.single 0 t
  have hx0 : x 0 = t := by simp [x]
  have hxpos : 0 < x 0 := by
    rw [hx0]
    linarith
  have hxne : x ≠ 0 := by
    intro h
    rw [h] at hxpos
    simp at hxpos
  have hfin := hA x hxne
  rw [key x hxpos, norm_eq, hx0, hcos, abs_of_pos (by linarith : (0 : ℝ) < t)] at hfin
  have hdiv : K₁ / t ≤ |K₁| := by
    rw [div_le_iff₀ (by linarith)]
    have := le_abs_self K₁
    nlinarith [abs_nonneg K₁]
  have := le_abs_self K₂
  nlinarith [abs_nonneg K₁, abs_nonneg K₂]
