import OMAStatements.S_mo_354045
import Mathlib

open scoped ContDiff

namespace OMA.S_mo_354045.Aux

lemma param_iteratedDeriv (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => iteratedDeriv j (fun y => F (q.1, y)) q.2) := by
  induction j with
  | zero => simpa using hF
  | succ j ih =>
    have e : (fun q : ℝ × ℝ => iteratedDeriv (j+1) (fun y => F (q.1, y)) q.2)
        = fun q => fderiv ℝ (fun q : ℝ × ℝ => iteratedDeriv j (fun y => F (q.1, y)) q.2) q (0, 1) := by
      funext q
      rw [iteratedDeriv_succ]
      have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => iteratedDeriv j (fun y => F (q.1, y)) q.2) q :=
        (ih.differentiable (by simp)) q
      have h1 : HasDerivAt (fun y : ℝ => (q.1, y)) ((0:ℝ), (1:ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have h2 := hd.hasFDerivAt.comp_hasDerivAt q.2 (by simpa using h1)
      exact h2.deriv
    rw [e]
    exact (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma close_shift (g ρ : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hρ : ContDiff ℝ ∞ ρ) (p : ℕ) (ε : ℝ)
    (hε : 0 < ε) : ∃ s : ℝ, 0 < s ∧ s ≤ 1/2 ∧ ∀ j ≤ p, ∀ x ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv j (fun x => g (x - s * ρ x)) x - iteratedDeriv j g x| < ε := by
  set F : ℝ × ℝ → ℝ := fun q => g (q.2 - q.1 * ρ q.2) with hFdef
  have hF : ContDiff ℝ ∞ F := hg.comp (contDiff_snd.sub (contDiff_fst.mul (hρ.comp contDiff_snd)))
  have hH := fun j => param_iteratedDeriv F hF j
  have h0 : ∀ y, F (0, y) = g y := by intro y; simp [hFdef]
  have hev : ∀ j : ℕ, ∀ᶠ s in nhds (0:ℝ), ∀ x ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv j (fun y => F (s, y)) x - iteratedDeriv j g x| < ε := by
    intro j
    have hc := (hH j).continuous
    have : ∀ y ∈ Set.Icc (-2 : ℝ) 2, ∀ᶠ z in nhds ((0:ℝ), y),
        |iteratedDeriv j (fun y => F (z.1, y)) z.2 - iteratedDeriv j g z.2| < ε := by
      intro y _
      have hc2 : Continuous (fun z : ℝ × ℝ => |iteratedDeriv j (fun y => F (z.1, y)) z.2 - iteratedDeriv j g z.2|) :=
        (hc.sub ((hg.continuous_iteratedDeriv j (mod_cast le_top)).comp continuous_snd)).abs
      have hv : |iteratedDeriv j (fun y => F ((0:ℝ), y)) y - iteratedDeriv j g y| = 0 := by
        have : (fun y => F ((0:ℝ), y)) = g := funext h0
        rw [this]; simp
      exact hc2.continuousAt.eventually (gt_mem_nhds (by simpa [hv] using hε))
    have := isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := (0:ℝ))
      (P := fun s y => |iteratedDeriv j (fun y => F (s, y)) y - iteratedDeriv j g y| < ε) this
    filter_upwards [this] with s hs x hx
    have h := hs x hx
    simpa using h
  have hall : ∀ᶠ s in nhds (0:ℝ), ∀ j ∈ Finset.range (p+1), ∀ x ∈ Set.Icc (-2 : ℝ) 2,
      |iteratedDeriv j (fun y => F (s, y)) x - iteratedDeriv j g x| < ε :=
    (Filter.eventually_all_finset _).2 fun j _ => hev j
  have hI : ∀ᶠ s in nhdsWithin (0:ℝ) (Set.Ioi 0), s ≤ 1/2 ∧ 0 < s := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with s hs using ⟨hs.2.le, hs.1⟩
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (hI.and (hall.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s, hs2, hs1, fun j hj x hx => hs3 j (Finset.mem_range.2 (by omega)) x hx⟩

end OMA.S_mo_354045.Aux

open OMA.S_mo_354045 OMA.S_mo_354045.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_354045.main) := by
  intro h
  have hg : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  let f : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hρ : ContDiff ℝ ∞ (f : ℝ → ℝ) := f.contDiff
  obtain ⟨p, ε, hε, H⟩ := h expNegInvGlue hg
  obtain ⟨s, hs0, hs1, hs3⟩ := close_shift expNegInvGlue f hg hρ p ε hε
  have hb : ContDiff ℝ ∞ (fun x => expNegInvGlue (x - s * f x)) :=
    hg.comp (contDiff_id.sub (contDiff_const.mul hρ))
  have heq : Set.EqOn (fun x => expNegInvGlue (x - s * f x)) expNegInvGlue (Set.Icc (-2 : ℝ) 2)ᶜ := by
    intro x hx
    have : f x = 0 := by
      apply f.zero_of_le_dist
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
      rw [Real.dist_eq, sub_zero]
      show (2:ℝ) ≤ |x|
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    simp [this]
  have hsub : sectionKernel expNegInvGlue ⊆ sectionKernel (fun x => expNegInvGlue (x - s * f x)) := by
    rintro u ⟨hu, hu0⟩
    refine ⟨hu, fun x => ?_⟩
    by_cases h0 : expNegInvGlue (x - s * f x) = 0
    · simp [h0]
    · have h1 : 0 < x - s * f x := by
        by_contra hneg
        exact h0 (expNegInvGlue.zero_of_nonpos (not_lt.mp hneg))
      have h2 : 0 < x := by nlinarith [f.nonneg (x := x)]
      have hp := expNegInvGlue.pos_of_pos h2
      have hx0 : u x = 0 := by
        rcases mul_eq_zero.1 (hu0 x) with h | h
        · exact absurd h hp.ne'
        · exact h
      rw [hx0, mul_zero]
  have hne := H _ hb heq hs3 hsub
  let f2 : ContDiffBump (s/2) := ⟨s/8, s/4, by positivity, by linarith⟩
  have hu2 : (sectionKernel (fun x => expNegInvGlue (x - s * f x))) (f2 : ℝ → ℝ) := by
    refine ⟨f2.contDiff, fun x => ?_⟩
    by_cases h0 : f2 x = 0
    · rw [h0, mul_zero]
    · have hx : x ∈ Metric.ball (s/2) (s/4) := by
        rw [← f2.support_eq]; exact h0
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hf1 : f x = 1 := by
        apply f.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        constructor <;> linarith
      have : expNegInvGlue (x - s * f x) = 0 := by
        apply expNegInvGlue.zero_of_nonpos
        rw [hf1]; linarith
      show expNegInvGlue (x - s * f x) * f2 x = 0
      rw [this, zero_mul]
  rw [← hne] at hu2
  have h3 := hu2.2 (s/2)
  have h4 : f2 (s/2) = 1 := f2.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  rw [h4, mul_one] at h3
  exact (expNegInvGlue.pos_of_pos (by positivity : 0 < s/2)).ne' h3
