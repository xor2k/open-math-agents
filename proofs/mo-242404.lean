import OMAStatements.S_mo_242404
import Mathlib

namespace OMA.P_mo_242404
open OMA.S_mo_242404

theorem fac (w0 w1 : ℂ) (p r s : ℤ) (D : ℝ) (h1 : (p:ℝ) + r ≤ D) (h2 : |(s:ℝ)| ≤ D)
    (hp : 0 ≤ p) (hr : 0 ≤ r) :
    max ‖w0 * p + w1 * r‖ ‖w1 * s‖ ≤ D * max ‖w0‖ ‖w1‖ := by
  have m0 : ‖w0‖ ≤ max ‖w0‖ ‖w1‖ := le_max_left _ _
  have m1 : ‖w1‖ ≤ max ‖w0‖ ‖w1‖ := le_max_right _ _
  have n0 := norm_nonneg w0
  have n1 := norm_nonneg w1
  have hp' : (0:ℝ) ≤ p := by exact_mod_cast hp
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  apply max_le
  · calc ‖w0 * p + w1 * r‖ ≤ ‖w0 * p‖ + ‖w1 * r‖ := norm_add_le _ _
      _ = ‖w0‖ * p + ‖w1‖ * r := by
        rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast, abs_of_nonneg hp',
          abs_of_nonneg hr']
      _ ≤ max ‖w0‖ ‖w1‖ * p + max ‖w0‖ ‖w1‖ * r := by gcongr
      _ = (p + r) * max ‖w0‖ ‖w1‖ := by ring
      _ ≤ D * max ‖w0‖ ‖w1‖ := by gcongr
  · rw [norm_mul, Complex.norm_intCast, mul_comm]
    exact mul_le_mul h2 m1 n1 ((abs_nonneg _).trans h2)

theorem hnf (M : Mat) (hM : M.det ≠ 0) : ∃ U : Mat, U.det = 1 ∧ (M * U) 0 1 = 0 ∧
    0 < (M * U) 0 0 ∧ 0 ≤ (M * U) 1 0 ∧ (M * U) 1 0 < |(M * U) 1 1| := by
  set m00 := M 0 0
  set m01 := M 0 1
  set m10 := M 1 0
  set m11 := M 1 1
  have hdet : M.det = m00 * m11 - m01 * m10 := Matrix.det_fin_two M
  set g : ℤ := (Int.gcd m00 m01 : ℤ) with hg
  have hgab : g = m00 * Int.gcdA m00 m01 + m01 * Int.gcdB m00 m01 := Int.gcd_eq_gcd_ab m00 m01
  set α := Int.gcdA m00 m01
  set β := Int.gcdB m00 m01
  obtain ⟨a', ha'⟩ : g ∣ m00 := Int.gcd_dvd_left _ _
  obtain ⟨b', hb'⟩ : g ∣ m01 := Int.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := by
    intro h0
    apply hM
    rw [hdet, ha', hb', h0]; ring
  have hgpos : 0 < g := lt_of_le_of_ne (by positivity) (Ne.symm hg0)
  have hab : α * a' + β * b' = 1 := by
    have : g * (α * a' + β * b') = g * 1 := by linear_combination -hgab - α * ha' - β * hb'
    exact mul_left_cancel₀ hg0 this
  set r' := m10 * α + m11 * β
  set s' := m11 * a' - m10 * b'
  have hs' : s' ≠ 0 := by
    intro h0
    apply hM
    rw [hdet, ha', hb']
    have : g * s' = 0 := by rw [h0, mul_zero]
    linear_combination this
  set t := r' / s'
  refine ⟨!![α + b' * t, -b'; β - a' * t, a'], ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]; linear_combination hab
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [show M 0 0 = m00 from rfl, show M 0 1 = m01 from rfl, ha', hb']; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [show M 0 0 = m00 from rfl, show M 0 1 = m01 from rfl]
    have : m00 * (α + b' * t) + m01 * (β - a' * t) = g := by
      rw [hgab]; rw [ha', hb']; ring
    rw [this]; exact hgpos
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [show M 1 0 = m10 from rfl, show M 1 1 = m11 from rfl]
    have : m10 * (α + b' * t) + m11 * (β - a' * t) = r' % s' := by
      rw [Int.emod_def]; ring
    rw [this]; exact Int.emod_nonneg _ hs'
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [show M 1 0 = m10 from rfl, show M 1 1 = m11 from rfl]
    have : m10 * (α + b' * t) + m11 * (β - a' * t) = r' % s' := by
      rw [Int.emod_def]; ring
    have h2 : m10 * -b' + m11 * a' = s' := by ring
    rw [this, h2]; have := Int.emod_lt r' hs'; rwa [Int.natCast_natAbs] at this

end OMA.P_mo_242404

open OMA.S_mo_242404 OMA.P_mo_242404 in
theorem OMA.solution : type_of% @OMA.S_mo_242404.main := by
  intro d _ a _ z _ B hB
  set D : ℤ := |B.det| with hDdef
  have hD0 : (0:ℝ) ≤ (D:ℝ) := by positivity
  unfold reduced
  rw [Real.mul_iInf_of_nonneg (pow_nonneg hD0 d)]
  have hbdd : ∀ C : Mat, BddBelow (Set.range fun U : Unimod => OMA.S_mo_242404.measure a z (C * (U:Mat))) := by
    intro C; refine ⟨0, ?_⟩; rintro _ ⟨U, rfl⟩; unfold OMA.S_mo_242404.measure; positivity
  apply le_ciInf
  intro V
  set M : Mat := (↑V⁻¹ : Mat) * B with hMdef
  have hVi : |(↑V⁻¹ : Mat).det| = 1 :=
    Int.isUnit_iff_abs_eq.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _))
  have hMdet : |M.det| = D := by
    rw [hMdef, Matrix.det_mul, abs_mul, hVi, one_mul]
  have hM0 : M.det ≠ 0 := by
    intro h; rw [h] at hMdet; simp at hMdet; omega
  obtain ⟨U, hUdet, h01, h00, h10, h11⟩ := hnf M hM0
  have hUu : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).mpr (by rw [hUdet]; exact isUnit_one)
  set K := M * U with hK
  have hKdet : K 0 0 * |K 1 1| = D := by
    have e : K.det = M.det := by rw [hK, Matrix.det_mul, hUdet, mul_one]
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at e
    rw [← hMdet, ← e, abs_mul, abs_of_pos h00]
  have hB' : B * (hUu.unit : Mat) = V * K := by
    rw [IsUnit.unit_spec, hK, hMdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
      Matrix.one_mul]
  calc ⨅ U : Unimod, OMA.S_mo_242404.measure a z (B * (U : Mat)) ≤ OMA.S_mo_242404.measure a z (B * (hUu.unit : Mat)) :=
        ciInf_le (hbdd B) _
    _ = OMA.S_mo_242404.measure a z (V * K) := by rw [hB']
    _ ≤ (D:ℝ) ^ d * OMA.S_mo_242404.measure a z (1 * (V : Mat)) := by
      rw [Matrix.one_mul]
      unfold OMA.S_mo_242404.measure
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg a)
      have : (D:ℝ) ^ d = ∏ _i : Fin d, (D:ℝ) := by simp
      rw [this, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro i _; positivity
      intro i _
      have e1 : (((V * K) 0 0 : ℤ) : ℂ) - z i * (((V * K) 1 0 : ℤ) : ℂ)
          = ((V 0 0 : ℂ) - z i * (V 1 0 : ℂ)) * (K 0 0 : ℂ)
            + ((V 0 1 : ℂ) - z i * (V 1 1 : ℂ)) * (K 1 0 : ℂ) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      have e2 : (((V * K) 0 1 : ℤ) : ℂ) - z i * (((V * K) 1 1 : ℤ) : ℂ)
          = ((V 0 1 : ℂ) - z i * (V 1 1 : ℂ)) * (K 1 1 : ℂ) := by
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h01]; push_cast; ring
      rw [e1, e2]
      have hk00 : (1:ℝ) ≤ K 0 0 := by exact_mod_cast h00
      have hk10 : ((K 1 0 : ℤ) : ℝ) + 1 ≤ |((K 1 1 : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast h11
      have hKD : ((K 0 0 : ℤ) : ℝ) * |((K 1 1 : ℤ) : ℝ)| = D := by
        rw [← Int.cast_abs]; exact_mod_cast hKdet
      apply fac _ _ _ _ _ _ _ _ h00.le h10
      · have h10' : (0:ℝ) ≤ K 1 0 := by exact_mod_cast h10
        nlinarith [mul_nonneg (sub_nonneg.mpr hk00) (show (0:ℝ) ≤ |((K 1 1 : ℤ) : ℝ)| - 1 by linarith)]
      · nlinarith [abs_nonneg ((K 1 1 : ℤ) : ℝ)]
