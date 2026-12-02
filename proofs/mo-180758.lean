import OMAStatements.S_mo_180758
import Mathlib

namespace OMA.Aux180758
open OMA.S_mo_180758

lemma form_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (x : Fin n → ℂ) :
    Form M (c • x) = Complex.normSq c * Form M x := by
  unfold Form
  have : star (c • x) ⬝ᵥ M.mulVec (c • x) = (star c * c) • (star x ⬝ᵥ M.mulVec x) := by
    simp [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, mul_comm]
    ring
  rw [this, smul_eq_mul, Complex.mul_re]
  have h1 : (star c * c).re = Complex.normSq c := by
    simp [Complex.normSq_apply]
  have h2 : (star c * c).im = 0 := by simp [mul_comm]
  rw [h1, h2]; ring

lemma closure_aux (g : ℂ → ℝ) (hg : Continuous g) (h : ∀ z, z ≠ 0 → 0 ≤ g z) : ∀ z, 0 ≤ g z := by
  have hc : IsClosed {z | 0 ≤ g z} := isClosed_le continuous_const hg
  have hs : ({0}ᶜ : Set ℂ) ⊆ {z | 0 ≤ g z} := fun z hz => h z hz
  have := hc.closure_subset_iff.2 hs
  rw [(dense_compl_singleton (0:ℂ)).closure_eq] at this
  exact fun z => this (Set.mem_univ z)

lemma part1 (M : Matrix (Fin 2) (Fin 2) ℂ) (h : CurvePos M) : AllPos M := by
  have hA : ∀ z : ℂ, 0 ≤ Form M ![1, z] := by
    apply closure_aux
    · unfold Form
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      fun_prop
    · intro z hz
      have h1 := h z
      have : (fun i : Fin 2 => z ^ ((i : ℕ) + 1)) = z • ![1, z] := by
        funext i; fin_cases i <;> simp [pow_two]
      rw [this, form_smul] at h1
      have : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
      exact nonneg_of_mul_nonneg_right h1 this
  have hB : ∀ w : ℂ, 0 ≤ Form M ![w, 1] := by
    apply closure_aux
    · unfold Form
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      fun_prop
    · intro w hw
      have h1 := hA w⁻¹
      have : (![w, 1] : Fin 2 → ℂ) = w • ![1, w⁻¹] := by
        funext i; fin_cases i <;> simp [hw]
      rw [this, form_smul]
      exact mul_nonneg (Complex.normSq_nonneg _) (hA _)
  intro x
  by_cases hx1 : x 1 = 0
  · have : x = x 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [hx1]
    rw [this, form_smul]
    exact mul_nonneg (Complex.normSq_nonneg _) (hA 0)
  · have : x = x 1 • ![x 0 / x 1, 1] := by
      funext i; fin_cases i <;> simp <;> field_simp
    rw [this, form_smul]
    exact mul_nonneg (Complex.normSq_nonneg _) (hB _)

lemma part2 : ∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.IsHermitian ∧ CurvePos M ∧ ¬ AllPos M := by
  refine ⟨!![0,0,-1;0,2,0;-1,0,0], ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro z
    unfold Form
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, pow_succ, Complex.mul_re, Complex.mul_im]
    nlinarith [sq_nonneg (z.im * z.re), sq_nonneg (z.im * z.im), sq_nonneg z.im, mul_nonneg (sq_nonneg z.im) (add_nonneg (sq_nonneg z.re) (sq_nonneg z.im))]
  · intro h
    have := h ![1, 0, 1]
    unfold Form at this
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at this
    linarith

theorem main' :
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian → (CurvePos M ↔ AllPos M)) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.IsHermitian ∧ CurvePos M ∧ ¬ AllPos M) := by
  refine ⟨fun M _ => ⟨part1 M, fun h z => h _⟩, part2⟩


end OMA.Aux180758

theorem OMA.solution : type_of% @OMA.S_mo_180758.main := OMA.Aux180758.main'
