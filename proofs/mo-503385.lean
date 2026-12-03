import OMAStatements.S_mo_503385

open OMA.S_mo_503385
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro 𝕜 h𝕜 E hE hspace x l hweak hnorm
  have hinner : Tendsto (fun n => RCLike.re (inner 𝕜 l (x n))) atTop
      (nhds (‖l‖ ^ 2)) := by
    have hre := RCLike.continuous_re.tendsto ((innerSL 𝕜 l) l)
    have h := hre.comp (hweak (innerSL 𝕜 l))
    change Tendsto (fun n => RCLike.re ((innerSL 𝕜 l) (x n))) atTop
      (nhds (RCLike.re ((innerSL 𝕜 l) l))) at h
    simpa only [innerSL_apply_apply, inner_self_eq_norm_sq] using h
  have hexpand (n : ℕ) :
      ‖x n - l‖ ^ 2 = ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 l (x n)) + ‖l‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := 𝕜), inner_re_symm (𝕜 := 𝕜) (x n) l]
  have htwo : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (nhds 2) :=
    tendsto_const_nhds
  have hconst : Tendsto (fun _ : ℕ => ‖l‖ ^ 2) atTop (nhds (‖l‖ ^ 2)) :=
    tendsto_const_nhds
  have hzero : ‖l‖ ^ 2 - 2 * ‖l‖ ^ 2 + ‖l‖ ^ 2 = 0 := by
    ring
  have hsquares : Tendsto (fun n => ‖x n - l‖ ^ 2) atTop (nhds 0) := by
    simpa only [hexpand, hzero] using
      (((hnorm.pow 2).sub (htwo.mul hinner)).add hconst)
  have hsqrt (n : ℕ) : Real.sqrt (‖x n - l‖ ^ 2) = ‖x n - l‖ :=
    Real.sqrt_sq (norm_nonneg _)
  simpa only [hsqrt, Real.sqrt_zero] using hsquares.sqrt
