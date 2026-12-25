import OMAStatements.S_mo_361635
import Mathlib

namespace OMA.P_mo_361635

open OMA.S_mo_361635

lemma trA4_zero {n : ℕ} (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ) : trA4 A = 0 := by
  let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3
  have hc_sign : Equiv.Perm.sign c = -1 := by decide
  have hc0 : c 0 = 1 := by decide
  have hc1 : c 1 = 2 := by decide
  have hc2 : c 2 = 3 := by decide
  have hc3 : c 3 = 0 := by decide
  have hneg : trA4 A = -trA4 A := by
    conv_lhs => unfold trA4
    conv_rhs => unfold trA4
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulRight c) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hc_sign, mul_neg, mul_one,
      Units.val_neg, Int.cast_neg, neg_mul, neg_neg, hc0, hc1, hc2, hc3]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (A (σ 0))]
    simp only [Matrix.mul_assoc]
  have h2 : (2 : ℂ) * trA4 A = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

lemma dCS_eq_trF2 {n : ℕ} (A : Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (DA : Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (DDA : Fin 4 → Fin 4 → Fin 4 → Matrix (Fin n) (Fin n) ℂ)
    (hschwarz : ∀ k i j, DDA k i j = DDA i k j) : dCS A DA DDA = trF2 A DA := by
  -- 1. Second-derivative term vanishes by Schwarz symmetry + swap 0 2
  have hDD : ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (A (σ 1) * DDA (σ 0) (σ 2) (σ 3)).trace = 0 := by
    let sw : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    have hsw : Equiv.Perm.sign sw = -1 := by decide
    have hneg : (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (A (σ 1) * DDA (σ 0) (σ 2) (σ 3)).trace) =
        -(∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (A (σ 1) * DDA (σ 0) (σ 2) (σ 3)).trace) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun σ => ?_
      simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hsw, mul_neg, mul_one,
        Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
      rw [show sw 0 = 2 by decide, show sw 1 = 1 by decide,
          show sw 2 = 0 by decide, show sw 3 = 3 by decide, hschwarz]
    linear_combination hneg / 2
  -- 2. Reindex cross terms to S := ∑ sgn(σ) tr(DA(σ 0, σ 1) * A(σ 2) * A(σ 3))
  let S : ℂ := ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    (DA (σ 0) (σ 1) * A (σ 2) * A (σ 3)).trace
  have hT2 : ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (A (σ 1) * DA (σ 0) (σ 2) * A (σ 3)).trace = S := by
    let p : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3
    have hp : Equiv.Perm.sign p = 1 := by decide
    refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hp, mul_one]
    rw [show p 0 = 0 by decide, show p 1 = 2 by decide,
        show p 2 = 3 by decide, show p 3 = 1 by decide]
    congr 1
    calc (A (σ 1) * DA (σ 0) (σ 2) * A (σ 3)).trace
        = (A (σ 1) * (DA (σ 0) (σ 2) * A (σ 3))).trace := by rw [Matrix.mul_assoc]
      _ = (DA (σ 0) (σ 2) * A (σ 3) * A (σ 1)).trace := Matrix.trace_mul_comm _ _
  have hT3 : ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (A (σ 1) * A (σ 2) * DA (σ 0) (σ 3)).trace = S := by
    let p : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 3 2
    have hp : Equiv.Perm.sign p = 1 := by decide
    refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hp, mul_one]
    rw [show p 0 = 0 by decide, show p 1 = 3 by decide,
        show p 2 = 1 by decide, show p 3 = 2 by decide]
    congr 1
    rw [Matrix.trace_mul_comm (A (σ 1) * A (σ 2)), Matrix.mul_assoc]
  have hR2 : ∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      (A (σ 0) * A (σ 1) * DA (σ 2) (σ 3)).trace = S := by
    let p : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hp : Equiv.Perm.sign p = 1 := by decide
    refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun σ => ?_
    simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hp, mul_one]
    rw [show p 0 = 2 by decide, show p 1 = 3 by decide,
        show p 2 = 0 by decide, show p 3 = 1 by decide]
    congr 1
    rw [Matrix.trace_mul_comm (A (σ 0) * A (σ 1)), Matrix.mul_assoc]
  have hdCS_exp : dCS A DA DDA =
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (DA (σ 0) (σ 1) * DA (σ 2) (σ 3)).trace) +
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (A (σ 1) * DDA (σ 0) (σ 2) (σ 3)).trace) +
      (2 / 3 : ℂ) * (S +
        (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (A (σ 1) * DA (σ 0) (σ 2) * A (σ 3)).trace) +
        (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (A (σ 1) * A (σ 2) * DA (σ 0) (σ 3)).trace)) := by
    simp only [dCS, S, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum, add_assoc]
    simp_rw [mul_left_comm _ (2 / 3 : ℂ)]
  have htrF2_exp : trF2 A DA =
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (DA (σ 0) (σ 1) * DA (σ 2) (σ 3)).trace) +
      S +
      (∑ σ : Equiv.Perm (Fin 4), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (A (σ 0) * A (σ 1) * DA (σ 2) (σ 3)).trace) +
      trA4 A := by
    simp only [trF2, S, trA4, add_mul, mul_add, Matrix.trace_add, mul_add,
      Finset.sum_add_distrib, Matrix.mul_assoc]
    ring
  rw [hdCS_exp, htrF2_exp, hDD, hT2, hT3, hR2, trA4_zero]
  ring

lemma cs3_pure_gauge {n : ℕ} (θ : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (Dθ : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (hmc : ∀ i j, Dθ i j - Dθ j i = -(θ i * θ j - θ j * θ i)) :
    cs3 θ Dθ = -(1 / 3 : ℂ) * wzw3 θ := by
  have hD : ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
      (θ (τ 0) * Dθ (τ 1) (τ 2)).trace = -wzw3 θ := by
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    have hsw : Equiv.Perm.sign sw = -1 := by decide
    have hskew : ∀ (F : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ),
        2 * ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (θ (τ 0) * F (τ 1) (τ 2)).trace =
        ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (θ (τ 0) * (F (τ 1) (τ 2) - F (τ 2) (τ 1))).trace := fun F => by
      have hswap : ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (θ (τ 0) * F (τ 2) (τ 1)).trace =
          -(∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (θ (τ 0) * F (τ 1) (τ 2)).trace) := by
        rw [← Finset.sum_neg_distrib]
        refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun τ => ?_
        simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, map_mul, hsw, mul_neg, mul_one,
          Units.val_neg, Int.cast_neg, neg_mul, neg_neg]
        rw [show sw 0 = 0 by decide, show sw 1 = 2 by decide, show sw 2 = 1 by decide]
      simp only [mul_sub, Matrix.trace_sub, mul_sub, Finset.sum_sub_distrib, hswap]
      ring
    have h1 := hskew Dθ
    have h2 := hskew (fun i j => -(θ i * θ j))
    have hmc' : ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (θ (τ 0) * (Dθ (τ 1) (τ 2) - Dθ (τ 2) (τ 1))).trace =
        ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (θ (τ 0) * (-(θ (τ 1) * θ (τ 2)) - -(θ (τ 2) * θ (τ 1)))).trace := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [hmc (τ 1) (τ 2)]; congr 3; abel
    have hrhs : ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (θ (τ 0) * -(θ (τ 1) * θ (τ 2))).trace = -wzw3 θ := by
      simp only [wzw3, mul_neg, Matrix.trace_neg, mul_neg, Finset.sum_neg_distrib,
        Matrix.mul_assoc]
    have hsum : 2 * (∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (θ (τ 0) * Dθ (τ 1) (τ 2)).trace) = 2 * (-wzw3 θ) := by
      rw [h1, hmc', ← h2, hrhs]
    linear_combination hsum / 2
  have hexp : cs3 θ Dθ =
      (∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (θ (τ 0) * Dθ (τ 1) (τ 2)).trace) + (2 / 3 : ℂ) * wzw3 θ := by
    simp only [cs3, wzw3, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun τ _ => by ring
  rw [hexp, hD]; ring

lemma su2_wzw_eq :
    (∀ a : Fin 3, (su2Basis a).conjTranspose = -su2Basis a ∧ (su2Basis a).trace = 0) ∧
    su2Basis 0 * su2Basis 1 = -su2Basis 2 ∧
    wzw3 su2Basis = 12 := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; constructor
    · apply Matrix.ext; intro i j
      fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [su2Basis, Matrix.conjTranspose_apply]
    · rw [Matrix.trace, Fin.sum_univ_two]
      fin_cases a <;> simp [su2Basis, Matrix.diag]
  · apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [su2Basis, Matrix.mul_apply, Fin.sum_univ_two]
  · have hmul : ∀ a b c : Fin 3,
        (su2Basis a * su2Basis b * su2Basis c).trace =
          if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 2
          else if (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 2) then -2
          else 0 := fun a b c => by
      rw [Matrix.trace, Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        (simp [su2Basis, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diag, Complex.I_mul_I]; try norm_num)
    unfold wzw3
    simp_rw [hmul]
    have hnat : ∑ τ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign τ : ℤ)) *
        (if (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) ∨ (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∨ (τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1) then (2 : ℤ)
         else if (τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 1) ∨ (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0) ∨ (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2) then -2
         else 0) = 12 := by decide
    have := congrArg (Int.cast : ℤ → ℂ) hnat
    simpa [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ)] using this

end OMA.P_mo_361635

open OMA.P_mo_361635 OMA.S_mo_361635 in
theorem OMA.solution : type_of% @OMA.S_mo_361635.main := by
  intro n A DA DDA θ Dθ g α
  refine ⟨trA4_zero A, fun h => dCS_eq_trF2 A DA DDA h, fun h => cs3_pure_gauge θ Dθ h,
    ?_, ?_, ?_⟩
  · unfold trF2
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    set F1 := DA (σ 0) (σ 1) + A (σ 0) * A (σ 1)
    set F2 := DA (σ 2) (σ 3) + A (σ 2) * A (σ 3)
    have hcancel : g.1 * g⁻¹.1 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have heq : (g⁻¹.1 * F1 * g.1) * (g⁻¹.1 * F2 * g.1) = g⁻¹.1 * (F1 * F2 * g.1) := by
      calc (g⁻¹.1 * F1 * g.1) * (g⁻¹.1 * F2 * g.1)
          = g⁻¹.1 * F1 * (g.1 * g⁻¹.1) * F2 * g.1 := by simp only [Matrix.mul_assoc]
        _ = g⁻¹.1 * F1 * 1 * F2 * g.1 := by rw [hcancel]
        _ = g⁻¹.1 * (F1 * F2 * g.1) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [heq, Matrix.trace_mul_comm, Matrix.mul_assoc, hcancel, Matrix.mul_one]
  · refine ⟨su2_wzw_eq.1, su2_wzw_eq.2.1, su2_wzw_eq.2.2, ?_⟩
    rw [su2_wzw_eq.2.2]; ring
  · constructor
    · intro h
      have h1 := h 1
      simp only [Int.cast_one, mul_one] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hC : (α : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ)
            = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
          _ = 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) := by ring
      exact ⟨k, by exact_mod_cast hC⟩
    · rintro ⟨k, rfl⟩ m
      rw [Complex.exp_eq_one_iff]
      refine ⟨k * m, ?_⟩
      push_cast; ring
