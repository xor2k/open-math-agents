import OMAStatements.S_mo_435883
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_435883.main := by
  constructor
  · intro n φ u x j hφ hu
    constructor
    · rw [norm_mul, Complex.norm_exp]
      simp
    · have hd := ((hφ.hasDerivAt.ofReal_comp.const_mul I).cexp.mul hu.hasDerivAt).deriv
      erw [hd, hφ.hasDerivAt.ofReal_comp.deriv]
      simp only [Function.update_eq_self, neg_mul, Complex.exp_neg]
      rw [inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)]
      ring_nf
      simp [Complex.I_sq]
      <;> ring
  · intro H _ _ U M G h
    let A := M.comp (U.toLinearIsometry.toContinuousLinearMap.comp
      (G.comp U.symm.toLinearIsometry.toContinuousLinearMap))
    let B := M.comp G
    have hv (v : H) : ‖A (U v)‖ = ‖B v‖ := by
      change ‖M (U (G (U.symm (U v))))‖ = ‖M (G v)‖
      have hc : M (U (G v)) = U (M (G v)) := DFunLike.congr_fun h (G v)
      rw [U.symm_apply_apply, hc, U.norm_map]
    refine ⟨le_antisymm ?_ ?_, hv⟩
    · apply A.opNorm_le_bound (norm_nonneg B)
      intro w
      obtain ⟨v, rfl⟩ := U.surjective w
      rw [hv, U.norm_map]
      exact B.le_opNorm v
    · apply B.opNorm_le_bound (norm_nonneg A)
      intro v
      rw [← hv]
      exact (A.le_opNorm (U v)).trans_eq (by rw [U.norm_map])
