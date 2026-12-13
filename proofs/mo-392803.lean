import OMAStatements.S_mo_392803
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

namespace FokkerPlanck

private lemma parts {a b : ℝ} {u v : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (ha : u a = 0) (hb : u b = 0) :
    (∫ x in a..b, deriv u x * v x) = -(∫ x in a..b, u x * deriv v x) := by
  have du := hu.continuous_deriv_one
  have dv := hv.continuous_deriv_one
  have h := intervalIntegral.integral_deriv_mul_eq_sub
    (fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => (hv.differentiable one_ne_zero x).hasDerivAt)
    (du.intervalIntegrable a b) (dv.intervalIntegrable a b)
  erw [intervalIntegral.integral_add ((du.mul hv.continuous).intervalIntegrable a b)
    ((hu.continuous.mul dv).intervalIntegrable a b), ha, hb, zero_mul, zero_mul, sub_self] at h
  exact eq_neg_of_add_eq_zero_left h

end FokkerPlanck

open FokkerPlanck

theorem OMA.solution : type_of% @OMA.S_mo_392803.main := by
  intro a b μ D p φ hμ hD hp hφ ha hb hda hdb
  let f := fun x => μ x * p x
  let g := fun x => D x * p x
  have hf : ContDiff ℝ 1 f := (hμ.mul hp).of_le (by norm_num)
  have hg : ContDiff ℝ 2 g := hD.mul hp
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have dg : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have dφ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have c := hφ.continuous
  have cf := hf.continuous_deriv_one
  have cg := dg.continuous_deriv_one
  have adj : (∫ x in a..b, (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
      ∫ x in a..b, φ x * (-deriv f x + deriv (deriv g) x) := by
    have e : (fun x => (μ x * deriv φ x + D x * deriv (deriv φ) x) * p x) =
        fun x => deriv φ x * f x + deriv (deriv φ) x * g x := by
      funext x
      dsimp [f, g]
      ring
    erw [e, intervalIntegral.integral_add
      ((dφ.continuous.mul hf.continuous).intervalIntegrable a b)
      ((dφ.continuous_deriv_one.mul hg.continuous).intervalIntegrable a b),
      parts hφ₁ hf ha hb, parts dφ hg₁ hda hdb]
    erw [parts hφ₁ dg ha hb, neg_neg]
    simp only [mul_add, mul_neg]
    erw [intervalIntegral.integral_add ((c.mul cf).neg.intervalIntegrable a b)
      ((c.mul cg).intervalIntegrable a b), intervalIntegral.integral_neg]
    rfl
  refine ⟨adj, ?_⟩
  intro pt ht he
  rw [adj] at he
  have e : (fun x => φ x * (pt x + deriv f x - deriv (deriv g) x)) =
      fun x => φ x * pt x - φ x * (-deriv f x + deriv (deriv g) x) := by
    funext x
    ring
  change (∫ x in a..b, φ x * (pt x + deriv f x - deriv (deriv g) x)) = 0
  erw [e, intervalIntegral.integral_sub ((c.mul ht).intervalIntegrable a b)
    ((c.mul (cf.neg.add cg)).intervalIntegrable a b), he, sub_self]
