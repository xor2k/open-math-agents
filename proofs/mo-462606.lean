import OMAStatements.S_mo_462606
import Mathlib

namespace OMA.P_mo_462606

open OMA.S_mo_462606

lemma key (s : ℝ) (h0 : 0 ≤ s) (h2 : s ^ 2 ≤ 2) : (s * Real.log s) ^ 2 ≤ 1 := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  · have h1 := Real.log_le_sub_one_of_pos h
    have h3 := Real.one_sub_inv_le_log_of_pos h
    have h4 : s - 1 ≤ s * Real.log s := by
      have h5 := mul_le_mul_of_nonneg_left h3 h.le
      have e : s * (1 - s⁻¹) = s - 1 := by field_simp
      linarith
    have h5 : s * Real.log s ≤ s * (s - 1) := mul_le_mul_of_nonneg_left h1 h.le
    have h6 : s * Real.log s ≤ 1 := by
      by_cases hs : s ≤ 1
      · nlinarith
      · nlinarith
    have h7 : -1 ≤ s * Real.log s := by linarith
    rw [sq_le_one_iff_abs_le_one]
    exact abs_le.2 ⟨h7, h6⟩

/-- The identity operator satisfies the inequality on the two point space. -/
lemma base : satisfies (α := Bool)
    (fun f => (LinearMap.id : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ)) f) := by
  intro f
  simp only [LinearMap.id_coe, id]
  have hr2 : rms f ^ 2 = (f true ^ 2 + f false ^ 2) / 2 := by
    rw [rms, Real.sq_sqrt (by positivity)]
    simp [Fintype.sum_bool]
  have hr0 : 0 ≤ rms f := Real.sqrt_nonneg _
  generalize rms f = r at hr2 hr0
  have pt : ∀ x, f x ^ 2 * Real.log (|f x| / r) ^ 2 ≤ r ^ 2 := by
    intro x
    have hx : f x ^ 2 ≤ 2 * r ^ 2 := by
      cases x <;> nlinarith [sq_nonneg (f true), sq_nonneg (f false)]
    rcases hr0.eq_or_lt with h | h
    · subst h
      have h0 : f x = 0 := by
        have : f x ^ 2 ≤ 0 := by simpa using hx
        exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
      simp [h0]
    · have hs : (|f x| / r) ^ 2 ≤ 2 := by
        rw [div_pow, sq_abs, div_le_iff₀ (by positivity)]
        linarith
      have hk := key _ (by positivity) hs
      have e : f x ^ 2 * Real.log (|f x| / r) ^ 2 =
          r ^ 2 * ((|f x| / r) * Real.log (|f x| / r)) ^ 2 := by
        rw [mul_pow, div_pow, sq_abs]
        field_simp
      rw [e]
      nlinarith [sq_nonneg r]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have h1 := pt true
  have h2 := pt false
  nlinarith

end OMA.P_mo_462606

open OMA.S_mo_462606 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462606.main) := by
  intro h
  have H := h 16 (by norm_num) (fun _ => LinearMap.id) (fun _ => OMA.P_mo_462606.base)
  have H2 := H (fun x => if x = (fun _ => false) then 1 else 0)
  simp only [LinearMap.id_coe, id, Function.update_eq_self] at H2
  have hrms : rms (fun x : Fin 16 → Bool => if x = (fun _ => false) then (1 : ℝ) else 0)
      = 1 / 256 := by
    rw [rms]
    have e : (∑ x : Fin 16 → Bool, (if x = (fun _ => false) then (1 : ℝ) else 0) ^ 2) = 1 := by
      simp
    rw [e]
    have c : (Fintype.card (Fin 16 → Bool) : ℝ) = 256 ^ 2 := by
      simp; norm_num
    rw [c, show (1 : ℝ) / 256 ^ 2 = (1 / 256) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrms] at H2
  have hL : (∑ x : Fin 16 → Bool, (if x = (fun _ => false) then (1 : ℝ) else 0) ^ 2 *
      Real.log (|if x = (fun _ => false) then (1 : ℝ) else 0| / (1 / 256)) ^ 2)
      = Real.log 256 ^ 2 := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hR : (∑ x : Fin 16 → Bool, (∑ _i : Fin 16,
      (if x = (fun _ => false) then (1 : ℝ) else 0)) *
      (if x = (fun _ => false) then (1 : ℝ) else 0)) = 16 := by
    rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [hL, hR] at H2
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  rw [h256] at H2
  have := Real.log_two_gt_d9
  nlinarith
