import OMAStatements.S_mo_129351
import Mathlib

open InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_129351.main := by
  intro H _ _ _ v hv n
  have hv0 : ‖v 0‖ = 1 := hv.1 0
  refine ⟨fun i => rankOne ℂ (v i) (v 0), fun i => rankOne ℂ (v 0) (v i), ?_, ?_⟩
  · intro X Y hX hY
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    have e : (∑ i : Fin (n+1), rankOne ℂ (v i) (v 0) * X * rankOne ℂ (v 0) (v i) * Y) z
        = inner ℂ (v 0) (X (v 0)) • ∑ i : Fin (n+1), inner ℂ (v i) (Y z) • v i := by
      simp [Finset.smul_sum, smul_smul, mul_comm]
    rw [e, norm_smul]
    have h1 : ‖inner ℂ (v 0) (X (v 0))‖ ≤ 1 := by
      calc _ ≤ ‖v 0‖ * ‖X (v 0)‖ := norm_inner_le_norm _ _
        _ ≤ 1 * (‖X‖ * ‖v 0‖) := by have := X.le_opNorm (v 0); rw [hv0] at *; linarith
        _ ≤ 1 := by rw [hv0]; nlinarith [norm_nonneg X]
    have h2 : ‖∑ i : Fin (n+1), inner ℂ (v i) (Y z) • v i‖ ≤ ‖Y z‖ := by
      have hs : ‖∑ i : Fin (n+1), inner ℂ (v i) (Y z) • v i‖ ^ 2 = ∑ i : Fin (n+1), ‖inner ℂ (v i) (Y z)‖ ^ 2 := by
        have := (hv.comp _ (Fin.val_injective (n := n+1))).inner_sum (fun i => inner ℂ (v i) (Y z)) (fun i => inner ℂ (v i) (Y z)) Finset.univ
        rw [← @inner_self_eq_norm_sq ℂ]
        simp only [Function.comp] at this
        rw [this, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [RCLike.conj_mul]
        norm_cast
      have hb := (hv.comp _ (Fin.val_injective (n := n+1))).sum_inner_products_le (x := Y z) (s := Finset.univ)
      simp only [Function.comp] at hb
      have : ‖∑ i : Fin (n+1), inner ℂ (v i) (Y z) • v i‖ ^ 2 ≤ ‖Y z‖ ^ 2 := hs ▸ hb
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    calc _ ≤ 1 * ‖Y z‖ := by gcongr
      _ ≤ 1 * (1 * ‖z‖) := by gcongr; exact (Y.le_opNorm z).trans (by gcongr)
      _ = 1 * ‖z‖ := by ring
  · have e : (∑ i : Fin (n+1), rankOne ℂ (v 0) (v i) * rankOne ℂ (v i) (v 0)) (v 0) = ((n:ℂ)+1) • v 0 := by
      simp [hv.1, inner_self_eq_norm_sq_to_K]
      rw [← Nat.cast_smul_eq_nsmul ℂ]; norm_num
    have := (∑ i : Fin (n+1), rankOne ℂ (v 0) (v i) * rankOne ℂ (v i) (v 0)).le_opNorm (v 0)
    rw [e, hv0, norm_smul, hv0] at this
    have hn : ‖((n:ℂ)+1)‖ = (n:ℝ)+1 := by exact_mod_cast Complex.norm_natCast (n+1)
    rw [hn] at this
    simpa using this
