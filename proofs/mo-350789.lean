import OMAStatements.S_mo_350789
import Mathlib

open UpperHalfPlane Complex

theorem OMA.solution : type_of% @OMA.S_mo_350789.main := by
  intro Γ _ k hk F _ _ f R hR r
  have key : ∀ n : ℕ, OMA.S_mo_350789.moment f (k / 2) R n
      = (2 * Real.pi * Complex.I / n.factorial) •
          iteratedDeriv n (ModularForm.Λ hk f) (k / 2) := by
    intro n
    unfold OMA.S_mo_350789.moment
    rw [← CuspForm.Λ_eq_mellin hk f]
    exact DiffContOnCl.circleIntegral_one_div_sub_center_pow_smul hR n
      (CuspForm.differentiable_Λ hk f).diffContOnCl
  have hne : ∀ n : ℕ, (2 * (Real.pi : ℂ) * Complex.I / n.factorial) ≠ 0 := by
    intro n
    have := Real.pi_pos
    have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp_all [Real.pi_ne_zero]
  constructor
  · intro h n hn
    rw [key, h n hn, smul_zero]
  · intro h n hn
    have := h n hn
    rw [key, smul_eq_zero] at this
    exact this.resolve_left (hne n)
