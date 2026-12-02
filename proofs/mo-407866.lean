import OMAStatements.S_mo_407866
import Mathlib

open scoped ContDiff
open OMA.S_mo_407866

namespace OMA.S_mo_407866.Aux

lemma per_deriv {f : ℝ → ℝ} (h : Function.Periodic f period) : Function.Periodic (deriv f) period := by
  intro x
  have : deriv (fun y => f (y + period)) x = deriv f x := by
    have : (fun y => f (y + period)) = f := funext h
    rw [this]
  rw [← this, deriv_comp_add_const]

lemma ibp {u v : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ∫ x in (0:ℝ)..period, u x * deriv v x =
      u period * v period - u 0 * v 0 - ∫ x in (0:ℝ)..period, deriv u x * v x := by
  obtain ⟨hu1, hu2⟩ := contDiff_infty_iff_deriv.1 hu
  obtain ⟨hv1, hv2⟩ := contDiff_infty_iff_deriv.1 hv
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul
  · intro x _; exact (hu1 x).hasDerivAt
  · intro x _; exact (hv1 x).hasDerivAt
  · exact (hu2.continuous.intervalIntegrable _ _)
  · exact (hv2.continuous.intervalIntegrable _ _)

lemma part1 (f g : ℝ → ℝ) (hf : sectionOnCircle f) (hg : sectionOnCircle g) :
    pairing (P f) g = pairing f (P g) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf1).2
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg1).2
  have e1 := ibp hg1 hf'
  have e2 := ibp hf1 hg'
  have p1 : f period = f 0 := by simpa using hf2 0
  have p2 : g period = g 0 := by simpa using hg2 0
  have p3 : deriv f period = deriv f 0 := by simpa using per_deriv hf2 0
  have p4 : deriv g period = deriv g 0 := by simpa using per_deriv hg2 0
  unfold pairing P
  have c1 : ∫ x in (0:ℝ)..period, deriv (deriv f) x * g x = ∫ x in (0:ℝ)..period, g x * deriv (deriv f) x := by
    congr 1; ext x; ring
  have c2 : ∫ x in (0:ℝ)..period, deriv f x * deriv g x = ∫ x in (0:ℝ)..period, deriv g x * deriv f x := by
    congr 1; ext x; ring
  rw [c1, e1, ← c2 ]
  rw [e2] 
  rw [p1, p2, p3, p4]
  ring

lemma cosN_sec (n : ℕ) : sectionOnCircle (fun x => Real.cos ((n:ℝ) * x)) := by
  refine ⟨by fun_prop, ?_⟩
  intro x
  show Real.cos ((n:ℝ) * (x + 2 * Real.pi)) = Real.cos ((n:ℝ) * x)
  rw [mul_add, mul_comm (n:ℝ) (2 * Real.pi), mul_comm (2 * Real.pi) (n:ℝ), Real.cos_add_nat_mul_two_pi]

lemma cosN_P (n : ℕ) (x : ℝ) : P (fun x => Real.cos ((n:ℝ) * x)) x = -((n:ℝ)^2) * Real.cos ((n:ℝ) * x) := by
  have h1 : deriv (fun x => Real.cos ((n:ℝ) * x)) = fun x => -((n:ℝ) * Real.sin ((n:ℝ) * x)) := by
    ext y
    have : HasDerivAt (fun x => Real.cos ((n:ℝ) * x)) (-Real.sin ((n:ℝ) * y) * (n:ℝ)) y := by
      simpa using ((hasDerivAt_id y).const_mul (n:ℝ)).cos
    rw [this.deriv]; ring
  unfold P
  rw [h1]
  have : HasDerivAt (fun x => -((n:ℝ) * Real.sin ((n:ℝ) * x))) (-((n:ℝ) * (Real.cos ((n:ℝ) * x) * (n:ℝ)))) x := by
    have := (((hasDerivAt_id x).const_mul (n:ℝ)).sin.const_mul (n:ℝ)).neg
    exact this.congr_deriv (by simp)
  rw [this.deriv]; ring

lemma cos_int (n : ℕ) (hn : 1 ≤ n) : ∫ x in (0:ℝ)..period, Real.cos ((n:ℝ) * x) ^ 2 = Real.pi := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have := intervalIntegral.integral_comp_mul_left (a := 0) (b := period) (fun x => Real.cos x ^ 2) hn'
  rw [show (fun x : ℝ => Real.cos ((n:ℝ) * x) ^ 2) = fun x => (fun x => Real.cos x ^ 2) ((n:ℝ) * x) from rfl, this, integral_cos_sq]
  have h1 : Real.sin ((n:ℝ) * period) = 0 := by
    unfold period
    rw [mul_comm]
    have := Real.sin_nat_mul_pi (2 * n)
    rw [show (2 * n : ℕ) = (2:ℝ) * n by push_cast; ring] at this
    · convert this using 2; ring
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, h1]
  unfold period
  simp only [smul_eq_mul]
  field_simp
  ring

lemma part2 : ¬ (∃ k : ℝ, 0 < k ∧ ∀ f, sectionOnCircle f →
      0 ≤ pairing (fun x => P f x + k * f x) f) := by
  rintro ⟨k, hk, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt k
  have hn1 : 1 ≤ n := by
    have : (0:ℝ) < n := hk.trans hn
    exact_mod_cast this
  have := h _ (cosN_sec n)
  have e : pairing (fun x => P (fun x => Real.cos ((n:ℝ) * x)) x + k * Real.cos ((n:ℝ) * x)) (fun x => Real.cos ((n:ℝ) * x))
      = (k - (n:ℝ)^2) * Real.pi := by
    unfold pairing
    rw [← cos_int n hn1, ← intervalIntegral.integral_const_mul]
    congr 1; ext x
    show (P (fun x => Real.cos ((n:ℝ) * x)) x + k * Real.cos ((n:ℝ) * x)) * Real.cos ((n:ℝ) * x) = _
    rw [cosN_P]; ring
  rw [e] at this
  have h1 : (n:ℝ) ≤ (n:ℝ)^2 := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith
  have := Real.pi_pos
  nlinarith

theorem sol : (∀ f g, sectionOnCircle f → sectionOnCircle g → pairing (P f) g = pairing f (P g)) ∧
    ¬ (∃ k : ℝ, 0 < k ∧ ∀ f, sectionOnCircle f →
      0 ≤ pairing (fun x => P f x + k * f x) f) := ⟨part1, part2⟩

end OMA.S_mo_407866.Aux

theorem OMA.solution : type_of% @OMA.S_mo_407866.main := OMA.S_mo_407866.Aux.sol
