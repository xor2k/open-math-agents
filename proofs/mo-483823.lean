import OMAStatements.S_mo_483823
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

open OMA.S_mo_483823

namespace OMA.Mo483823

variable {d : ℕ}

private lemma sphere_norm_eq_one (ω : Sphere d) :
    ‖(ω : EuclideanSpace ℝ (Fin d))‖ = 1 := by
  simp

private lemma sphere_ne_zero (ω : Sphere d) :
    (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
  apply norm_ne_zero_iff.mp
  rw [sphere_norm_eq_one]
  exact one_ne_zero

private lemma unitDir_ray (ω : Sphere d) {r : ℝ} (hr : 0 < r) :
    ‖r • (ω : EuclideanSpace ℝ (Fin d))‖⁻¹ • (r • (ω : EuclideanSpace ℝ (Fin d))) =
      (ω : EuclideanSpace ℝ (Fin d)) := by
  rw [norm_smul, sphere_norm_eq_one, mul_one, Real.norm_of_nonneg hr.le, smul_smul,
    inv_mul_cancel₀ hr.ne', one_smul]

private lemma norm_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖) ({0}ᶜ) :=
  ContDiffOn.norm ℝ contDiffOn_id (fun _ hx => hx)

private lemma unitDir_contDiffOn :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖⁻¹ • x) ({0}ᶜ) :=
  (norm_contDiffOn.inv (fun _ hx => norm_ne_zero_iff.mpr hx)).smul contDiffOn_id

private lemma eventuallyEq_iteratedDeriv {f g : ℝ → ℝ} {x : ℝ} (h : f =ᶠ[nhds x] g) (m : ℕ) :
    iteratedDeriv m f x = iteratedDeriv m g x := by
  rw [← iteratedDerivWithin_univ, ← iteratedDerivWithin_univ]
  exact Filter.EventuallyEq.iteratedDerivWithin_eq (h.filter_mono nhdsWithin_le_nhds) h.eq_of_nhds

private noncomputable def radialDerivStep (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderivWithin ℝ ψ ({0}ᶜ) y (‖y‖⁻¹ • y)

private lemma radialDerivStep_contDiffOn {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ ({0}ᶜ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (radialDerivStep ψ) ({0}ᶜ) :=
  (hψ.fderivWithin isOpen_compl_singleton.uniqueDiffOn
    (by rw [ENat.coe_top_add_one])).clm_apply unitDir_contDiffOn

private lemma radialDerivOnSphere_succ (m : ℕ) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiffOn ℝ (⊤ : ℕ∞) ψ ({0}ᶜ)) :
    radialDerivOnSphere (m + 1) ψ = radialDerivOnSphere m (radialDerivStep ψ) := by
  funext ω
  simp only [radialDerivOnSphere, iteratedDeriv_succ']
  apply eventuallyEq_iteratedDeriv
  filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)] with r hr
  have hr0 : (0 : ℝ) < r := hr
  have hmem : r • (ω : EuclideanSpace ℝ (Fin d)) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) :=
    smul_ne_zero hr0.ne' (sphere_ne_zero ω)
  have hdiff : DifferentiableAt ℝ ψ (r • (ω : EuclideanSpace ℝ (Fin d))) :=
    (hψ.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hmem)
  have hline : HasDerivAt (fun t : ℝ => t • (ω : EuclideanSpace ℝ (Fin d)))
      (ω : EuclideanSpace ℝ (Fin d)) r := by
    simpa using (hasDerivAt_id r).smul_const (ω : EuclideanSpace ℝ (Fin d))
  have hderiv : HasDerivAt (fun t : ℝ => ψ (t • (ω : EuclideanSpace ℝ (Fin d))))
      (fderiv ℝ ψ (r • (ω : EuclideanSpace ℝ (Fin d))) (ω : EuclideanSpace ℝ (Fin d))) r :=
    hdiff.hasFDerivAt.comp_hasDerivAt r hline
  rw [hderiv.deriv, radialDerivStep, unitDir_ray ω hr0,
    fderivWithin_of_isOpen isOpen_compl_singleton hmem]

private lemma smooth_radialDeriv :
    ∀ (m : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) ψ ({0}ᶜ) →
      IsSmoothOnSphere (radialDerivOnSphere m ψ)
  | 0, ψ, hψ => by
    have hcomp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) => ψ (‖x‖⁻¹ • x)) ({0}ᶜ) :=
      hψ.comp unitDir_contDiffOn (fun _ hx =>
        smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hx)) hx)
    refine hcomp.congr (fun x hx => ?_)
    have hx0 : x ≠ 0 := hx
    simp [radialExt, hx0, radialDerivOnSphere]
  | m + 1, ψ, hψ => by
    rw [radialDerivOnSphere_succ m hψ]
    exact smooth_radialDeriv m (radialDerivStep ψ) (radialDerivStep_contDiffOn hψ)

private lemma iteratedDeriv_sub_one_pow (m j : ℕ) :
    iteratedDeriv j (fun r : ℝ => (r - 1) ^ m) 1 =
      if j = m then (m.factorial : ℝ) else 0 := by
  rw [iteratedDeriv_comp_sub_const j (fun r : ℝ => r ^ m) 1]
  simp only [sub_self, iteratedDeriv_pow]
  rcases lt_trichotomy j m with hlt | rfl | hgt
  · have hnz : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simp [hlt.ne, zero_pow hnz]
  · simp [Nat.descFactorial_self]
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, hgt.ne']

end OMA.Mo483823

open OMA.Mo483823

theorem OMA.solution : type_of% @OMA.S_mo_483823.main := by
  intro d n U
  constructor
  · intro h k hk g hg
    let φ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x => ((‖x‖ - 1) ^ (k.1 - 1) * (‖x‖ + 1)⁻¹) * radialExt g x
    have hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ ({0}ᶜ) := by
      have h1 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x : EuclideanSpace ℝ (Fin d) => (‖x‖ - 1) ^ (k.1 - 1)) ({0}ᶜ) :=
        (norm_contDiffOn.sub contDiffOn_const).pow (k.1 - 1)
      have h2 : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x : EuclideanSpace ℝ (Fin d) => (‖x‖ + 1)⁻¹) ({0}ᶜ) :=
        (norm_contDiffOn.add contDiffOn_const).inv (fun x _ => by positivity)
      exact (h1.mul h2).mul hg
    have hsum := h φ hφ
    have hterm : ∀ j : Fin (n + 1),
        radialDerivOnSphere j.1 (fun x => (‖x‖ ^ 2 - 1) * φ x) =
          if j = k then (k.1.factorial : ℝ) • g else 0 := by
      intro j
      funext ω
      have hev : (fun r : ℝ => (‖r • (ω : EuclideanSpace ℝ (Fin d))‖ ^ 2 - 1) *
            φ (r • (ω : EuclideanSpace ℝ (Fin d)))) =ᶠ[nhds (1 : ℝ)]
          (fun r : ℝ => (r - 1) ^ k.1 * g ω) := by
        filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)] with r hr
        have hr0 : (0 : ℝ) < r := hr
        have hnorm : ‖r • (ω : EuclideanSpace ℝ (Fin d))‖ = r := by
          rw [norm_smul, sphere_norm_eq_one, mul_one, Real.norm_of_nonneg hr0.le]
        have hne : r • (ω : EuclideanSpace ℝ (Fin d)) ≠ 0 :=
          smul_ne_zero hr0.ne' (sphere_ne_zero ω)
        have hrad : radialExt g (r • (ω : EuclideanSpace ℝ (Fin d))) = g ω := by
          simp only [radialExt, hne, ↓reduceDIte]
          congr 1
          exact Subtype.ext (unitDir_ray ω hr0)
        dsimp only [φ]
        rw [hnorm, hrad]
        have hr1 : r + 1 ≠ 0 := by linarith
        have hpow : (r - 1) * (r - 1) ^ (k.1 - 1) = (r - 1) ^ k.1 := by
          conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
        calc
          (r ^ 2 - 1) * (((r - 1) ^ (k.1 - 1) * (r + 1)⁻¹) * g ω)
              = ((r - 1) * (r - 1) ^ (k.1 - 1)) * ((r + 1) * (r + 1)⁻¹) * g ω := by ring
          _ = (r - 1) ^ k.1 * g ω := by rw [hpow, mul_inv_cancel₀ hr1, mul_one]
      rw [radialDerivOnSphere, eventuallyEq_iteratedDeriv hev,
        iteratedDeriv_mul_const_field, iteratedDeriv_sub_one_pow]
      by_cases hjk : j = k
      · subst j
        simp
      · have hj1 : j.1 ≠ k.1 := fun hval => hjk (Fin.ext hval)
        simp [hjk, hj1]
    simp_rw [hterm] at hsum
    rw [Finset.sum_eq_single k] at hsum
    · have hfac : (k.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simpa [hfac] using hsum
    · intro j _ hjk
      simp [hjk]
    · simp
  · intro h φ hφ
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : 0 < k.1
    · have hψ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun x : EuclideanSpace ℝ (Fin d) => (‖x‖ ^ 2 - 1) * φ x) ({0}ᶜ) :=
        ((norm_contDiffOn.pow 2).sub contDiffOn_const).mul hφ
      exact h k hk _ (smooth_radialDeriv k.1 _ hψ)
    · have hk0 : k.1 = 0 := Nat.eq_zero_of_not_pos hk
      have hzero : radialDerivOnSphere k.1 (fun x => (‖x‖ ^ 2 - 1) * φ x) = 0 := by
        funext ω
        rw [hk0, radialDerivOnSphere, iteratedDeriv_zero]
        simp
      rw [hzero, map_zero]
