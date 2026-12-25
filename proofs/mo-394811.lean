import OMAStatements.S_mo_394811
import Mathlib

namespace OMA_Helpers

lemma step {f g g' : ℝ → ℝ} {n : ℕ} (h : ∀ x : ℝ, 0 < x → iteratedDeriv n f x = g x)
    (hg : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x) :
    ∀ x : ℝ, 0 < x → iteratedDeriv (n + 1) f x = g' x := by
  intro x hx
  rw [iteratedDeriv_succ]
  have he : iteratedDeriv n f =ᶠ[nhds x] g := by
    filter_upwards [lt_mem_nhds hx] with y hy using h y hy
  rw [he.deriv_eq]
  exact (hg x hx).deriv

lemma dpow (c : ℝ) (k : ℤ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => c * y ^ k) (c * (k * x ^ (k - 1))) x :=
  (hasDerivAt_zpow k x (Or.inl hx.ne')).const_mul c

lemma dlog (c : ℝ) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => c * Real.log y) (c * x ^ (-1 : ℤ)) x := by
  simpa using (Real.hasDerivAt_log hx.ne').const_mul c

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_394811.main := by
  have a1 : ∀ x : ℝ, 0 < x → iteratedDeriv 1 OMA.S_mo_394811.F0 x = x * Real.log x - x := by
    refine step (n := 0) (g := OMA.S_mo_394811.F0) (fun x _ => by simp) ?_
    intro x hx
    have h := ((((hasDerivAt_id x).pow 2).div_const 2).mul (Real.hasDerivAt_log hx.ne')).sub
      ((((hasDerivAt_id x).pow 2).const_mul 3).div_const 4)
    refine HasDerivAt.congr_deriv (f := OMA.S_mo_394811.F0) h ?_
    simp
    field_simp
    ring
  have a2 : ∀ x : ℝ, 0 < x → iteratedDeriv 2 OMA.S_mo_394811.F0 x = 1 * Real.log x := by
    refine step a1 ?_
    intro x hx
    have h := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id x)
    refine HasDerivAt.congr_deriv (f := fun x => x * Real.log x - x) h ?_
    simp
    field_simp
    ring
  have a3 := step a2 (dlog 1)
  have a4 := step a3 (dpow _ _)
  have a5 := step (g := fun x : ℝ => (-1) * x ^ (-2 : ℤ)) (fun x hx => by rw [a4 x hx]; norm_num)
    (dpow _ _)
  have a6 := step (g := fun x : ℝ => 2 * x ^ (-3 : ℤ)) (fun x hx => by rw [a5 x hx]; norm_num)
    (dpow _ _)
  have b0 : ∀ x : ℝ, 0 < x → iteratedDeriv 0 OMA.S_mo_394811.F1 x = -(1 / 12) * Real.log x :=
    fun x _ => by simp [OMA.S_mo_394811.F1]
  have b1 := step b0 (dlog _)
  have b2 := step b1 (dpow _ _)
  have b3 := step (g := fun x : ℝ => (1 / 12) * x ^ (-2 : ℤ))
    (fun x hx => by rw [b2 x hx]; norm_num) (dpow _ _)
  have b4 := step (g := fun x : ℝ => (-1 / 6) * x ^ (-3 : ℤ))
    (fun x hx => by rw [b3 x hx]; norm_num; ring) (dpow _ _)
  have c0 : ∀ x : ℝ, 0 < x →
      iteratedDeriv 0 OMA.S_mo_394811.F2 x = -(1 / 240) * x ^ (-2 : ℤ) :=
    fun x _ => by simp [OMA.S_mo_394811.F2]
  have c1 := step c0 (dpow _ _)
  have c2 := step (g := fun x : ℝ => (1 / 120) * x ^ (-3 : ℤ))
    (fun x hx => by rw [c1 x hx]; norm_num; ring) (dpow _ _)
  intro x hx
  have e2 := a2 x hx
  have e4 := a4 x hx
  have e6 := a6 x hx
  have f2 := b2 x hx
  have f4 := b4 x hx
  have g2 := c2 x hx
  norm_num at e2 e4 e6 f2 f4 g2
  refine ⟨e2, ?_, ?_⟩
  · rw [f2, e4]; ring
  · rw [g2, f4, e6]; ring
