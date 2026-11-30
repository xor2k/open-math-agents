import OMAStatements.S_mo_309522
import Mathlib

namespace OMA.P_mo_309522
open OMA.S_mo_309522
open scoped ContDiff

/-- Product rule for the directional derivative `D k`. -/
lemma D_mul {d : ℕ} (k : Fin d) (g h : Space d → ℂ) (x : Space d)
    (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    D k (g * h) x = g x * D k h x + h x * D k g x := by
  unfold D
  have := (hg.hasFDerivAt.mul hh.hasFDerivAt).fderiv
  rw [this]
  simp [smul_eq_mul]

/-- The commutator with a first order symmetric operator is multiplication by `-2 b (D k a)`. -/
lemma comm_eq {d : ℕ} (k : Fin d) (b a f : Space d → ℂ) (x : Space d)
    (hb : DifferentiableAt ℝ b x) (ha : DifferentiableAt ℝ a x)
    (hf : DifferentiableAt ℝ f x) :
    OMA.S_mo_309522.comm k b a f x = -2 * b x * D k a x * f x := by
  unfold OMA.S_mo_309522.comm L
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
  rw [D_mul k b f x hb hf, D_mul k b (a * f) x hb (ha.mul hf), D_mul k a f x ha hf]
  simp only [Pi.mul_apply]
  ring

lemma w_contDiff {d : ℕ} (W : Space d → ℝ) (hW : ContDiff ℝ 2 W) :
    ContDiff ℝ 2 (fun x => (W x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hW

lemma D_differentiable {d : ℕ} (i : Fin d) (g : Space d → ℂ) (hg : ContDiff ℝ 2 g) :
    Differentiable ℝ (D i g) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fun x => fderiv ℝ g x (Pi.single i 1)) :=
    h1.clm_apply contDiff_const
  exact h2.differentiable (by norm_num)

end OMA.P_mo_309522

open OMA.S_mo_309522 OMA.P_mo_309522 in
theorem OMA.solution : type_of% @OMA.S_mo_309522.main := by
  intro d k W f hW hf _ w S V x
  have hw : ∀ i, ContDiff ℝ 2 (w i) := fun i => w_contDiff (W i) (hW i)
  have hwd : ∀ i, Differentiable ℝ (w i) := fun i => (hw i).differentiable (by norm_num)
  have hfd : DifferentiableAt ℝ f x := (hf.differentiable (by simp)).differentiableAt
  have hS : DifferentiableAt ℝ S x := by
    apply DifferentiableAt.fun_sum
    intro i _
    exact ((hwd i) x).pow 2
  have hVi : ∀ i, DifferentiableAt ℝ (D i (w i)) x := fun i => D_differentiable i (w i) (hw i) x
  have hV : DifferentiableAt ℝ V x := by
    apply DifferentiableAt.fun_sum
    intro i _
    exact hVi i
  have hDV : D k V x = ∑ i, D k (D i (w i)) x := by
    unfold D
    have : fderiv ℝ V x = ∑ i, fderiv ℝ (D i (w i)) x := by
      apply fderiv_fun_sum
      intro i _
      exact hVi i
    rw [this, ContinuousLinearMap.sum_apply]
    rfl
  rw [comm_eq k (w k) S f x (hwd k x) hS hfd, comm_eq k (w k) V f x (hwd k x) hV hfd, hDV]
  ring
