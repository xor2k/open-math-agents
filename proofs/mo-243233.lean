import OMAStatements.S_mo_243233
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open OMA.S_mo_243233 Set Filter
open scoped Topology

private theorem F_u (x p : ℝ) : F (u x) p = |p| - Real.exp (-1 + |x|) := by
  have h : IsLeast ((fun b : ℝ => b * p) '' Icc (-1) 1) (-|p|) := by
    constructor
    · by_cases hp : 0 ≤ p
      · exact ⟨-1, by norm_num, by simp [abs_of_nonneg hp]⟩
      · exact ⟨1, by norm_num, by simp [abs_of_nonpos (le_of_not_ge hp)]⟩
    · rintro _ ⟨b, hb, rfl⟩
      have hb' : |b| ≤ 1 := abs_le.mpr hb
      calc
        -|p| ≤ -|b * p| := by
          rw [abs_mul, neg_le_neg_iff]
          simpa using mul_le_mul_of_nonneg_right hb' (abs_nonneg p)
        _ ≤ b * p := neg_abs_le _
  rw [F, h.csInf_eq, u]
  ring

private theorem right_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + y)) (-Real.exp (-1 + x)) x := by
  simpa using (((hasDerivAt_id x).const_add (-1)).exp.const_sub 1)

private theorem left_derivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + -y)) (Real.exp (-1 + -x)) x := by
  simpa using ((((hasDerivAt_id x).neg.const_add (-1)).exp).const_sub 1)

private theorem smooth_slope {x : ℝ} (hx : x ≠ 0) :
    ∃ p, HasDerivAt u p x ∧ |p| = Real.exp (-1 + |x|) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · refine ⟨_, (left_derivative x).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Iio_mem_nhds hneg] with y hy
      exact congrArg (fun z : ℝ => 1 - Real.exp (-1 + z)) (abs_of_neg hy)
    · rw [abs_of_pos (Real.exp_pos _), abs_of_neg hneg]
  · refine ⟨_, (right_derivative x).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Ioi_mem_nhds hpos] with y hy
      exact congrArg (fun z : ℝ => 1 - Real.exp (-1 + z)) (abs_of_pos hy)
    · rw [abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos hpos]

/-- At the origin, the two halves give opposite derivatives in the increasing direction. -/
private theorem origin_derivatives :
    HasDerivWithinAt u (-Real.exp (-1)) (Ici 0) 0 ∧
      HasDerivWithinAt u (Real.exp (-1)) (Iic 0) 0 := by
  constructor
  · have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + y)) (-Real.exp (-1)) 0 := by
      simpa only [add_zero] using right_derivative 0
    exact hd.hasDerivWithinAt.congr
      (fun y hy => by rw [u, abs_of_nonneg (mem_Ici.mp hy)]) (by simp [u])
  · have hd : HasDerivAt (fun y : ℝ => 1 - Real.exp (-1 + -y)) (Real.exp (-1)) 0 := by
      simpa only [neg_zero, add_zero] using left_derivative 0
    exact hd.hasDerivWithinAt.congr
      (fun y hy => by rw [u, abs_of_nonpos (mem_Iic.mp hy)]) (by simp [u])

private theorem origin_directions :
    (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 ∧ (-1 : ℝ) ∈ posTangentConeAt (Iic 0) 0 := by
  constructor
  · apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc zero_le_one]
    exact fun _ hy => hy.1
  · apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_symm, segment_eq_Icc (show (-1 : ℝ) ≤ 0 by norm_num)]
    exact fun _ hy => hy.2

theorem OMA.solution : type_of% @OMA.S_mo_243233.main := by
  have hu : Continuous u := by unfold u; fun_prop
  refine ⟨hu.continuousOn, by norm_num [u], by norm_num [u], ?_, ?_⟩
  · intro x _ φ hφ hmax
    rw [F_u, sub_nonpos]
    by_cases hx : x = 0
    · subst x
      obtain ⟨hr, hl⟩ := origin_derivatives
      obtain ⟨vr, vl⟩ := origin_directions
      have hright := (hmax.on _).hasFDerivWithinAt_nonpos
        (hr.sub hφ.hasDerivAt.hasDerivWithinAt).hasFDerivWithinAt vr
      have hleft := (hmax.on _).hasFDerivWithinAt_nonpos
        (hl.sub hφ.hasDerivAt.hasDerivWithinAt).hasFDerivWithinAt vl
      simpa using (abs_le.mpr ⟨by simpa using hright, by simpa using hleft⟩ :
        |deriv φ 0| ≤ Real.exp (-1))
    · obtain ⟨p, hp, habs⟩ := smooth_slope hx
      have h := hmax.hasDerivAt_eq_zero (hp.sub hφ.hasDerivAt)
      rw [← sub_eq_zero.mp h, habs]
  · intro x _ φ hφ hmin
    rw [F_u, sub_nonneg]
    by_cases hx : x = 0
    · subst x
      obtain ⟨hr, hl⟩ := origin_derivatives
      obtain ⟨vr, vl⟩ := origin_directions
      have hright : deriv φ 0 ≤ -Real.exp (-1) := by
        simpa using (hmin.on _).hasFDerivWithinAt_nonneg
          (hr.sub hφ.hasDerivAt.hasDerivWithinAt).hasFDerivWithinAt vr
      have hleft : Real.exp (-1) ≤ deriv φ 0 := by
        simpa using (hmin.on _).hasFDerivWithinAt_nonneg
          (hl.sub hφ.hasDerivAt.hasDerivWithinAt).hasFDerivWithinAt vl
      linarith [Real.exp_pos (-1)]
    · obtain ⟨p, hp, habs⟩ := smooth_slope hx
      have h := hmin.hasDerivAt_eq_zero (hp.sub hφ.hasDerivAt)
      rw [← sub_eq_zero.mp h, habs]
