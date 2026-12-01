import OMAStatements.S_mo_411911
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open Set
open scoped ContDiff Laplacian

private theorem laplacian_cos_mul (a x : ℝ) :
    (Δ (fun y : ℝ => Real.cos (a * y))) x = -(a ^ 2) * Real.cos (a * x) := by
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real,
    iteratedDeriv_comp_const_mul Real.contDiff_cos,
    show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_cos]
  simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_411911.main) := by
  intro claim
  let a := Real.pi / 4
  let Ω := Ioo (-a) a
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hinterval : -a < a := by linarith
  have hfrontier : frontier Ω = {-a, a} := frontier_Ioo hinterval
  have hφ : ContDiff ℝ ∞ (fun x : ℝ => Real.cos (2 * x)) := by
    fun_prop
  have hφpos : ∀ x ∈ Ω, 0 < Real.cos (2 * x) := by
    intro x hx
    change -(Real.pi / 4) < x ∧ x < Real.pi / 4 at hx
    apply Real.cos_pos_of_mem_Ioo
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hφzero : ∀ x ∈ frontier Ω, Real.cos (2 * x) = 0 := by
    rw [hfrontier]
    have hangle : 2 * a = Real.pi / 2 := by
      dsimp [a]
      ring
    intro x hx
    rcases (mem_insert_iff.mp hx) with hx | hx
    · rw [hx, mul_neg, Real.cos_neg, hangle, Real.cos_pi_div_two]
    · rw [mem_singleton_iff.mp hx, hangle, Real.cos_pi_div_two]
  have hφeq : ∀ x ∈ Ω, -(Δ (fun y : ℝ => Real.cos (2 * y))) x -
      1 * Real.cos (2 * x) = 3 * Real.cos (2 * x) := by
    intro x _
    rw [laplacian_cos_mul]
    ring
  have hψeq : ∀ x ∈ Ω, -(Δ Real.cos) x - 1 * Real.cos x = 0 := by
    intro x _
    simp
  have heq := claim ℝ Ω (fun _ => 1) (fun x => Real.cos (2 * x)) Real.cos 3
    isOpen_Ioo (isConnected_Ioo hinterval) (Metric.isBounded_Ioo _ _)
    contDiffOn_const (fun _ _ => zero_lt_one) hφ.contDiffOn hφ.continuous.continuousOn
    hφpos hφzero (by norm_num) hφeq Real.contDiff_cos.contDiffOn
    Real.continuous_cos.continuousOn hψeq
  have hinterior : sSup ((fun x => |Real.cos x|) '' Ω) = 1 := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨0, ⟨neg_lt_zero.mpr ha, ha⟩, by simp⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact Real.abs_cos_le_one x
  have hboundary : sSup ((fun x => |Real.cos x|) '' frontier Ω) = |Real.cos a| := by
    simp only [hfrontier, image_insert_eq, image_singleton, Real.cos_neg,
      pair_eq_singleton, csSup_singleton]
  have hhalf : a < Real.pi / 2 := by
    dsimp [a]
    linarith [Real.pi_pos]
  have hcospos : 0 < Real.cos a :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, hhalf⟩
  have hcoslt : Real.cos a < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl hhalf.le ha
  rw [hinterior, hboundary, abs_of_pos hcospos] at heq
  exact hcoslt.ne heq.symm
