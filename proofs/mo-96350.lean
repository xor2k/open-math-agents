import OMAStatements.S_mo_96350

open OMA.S_mo_96350
open Set

theorem OMA.solution : type_of% @OMA.S_mo_96350.main := by
  dsimp only
  let U : Set ℂ := {z | z.re < 1}
  let V : Set ℂ := {z | -1 < z.re}
  let f : ℂ → ℝ := fun z => Complex.normSq z - 1
  refine ⟨isCompact_sphere _ _, U, V, f, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt Complex.continuous_re continuous_const
  · exact isOpen_lt continuous_const Complex.continuous_re
  · intro z _
    rcases lt_or_ge z.re 1 with h | h
    · exact Or.inl h
    · exact Or.inr (show (-1 : ℝ) < z.re by linarith)
  · intro z _
    have hr : AnalyticAt ℝ (fun w : ℂ => w.re) z := Complex.reCLM.analyticAt z
    have hi : AnalyticAt ℝ (fun w : ℂ => w.im) z := Complex.imCLM.analyticAt z
    have h : f = (fun w : ℂ => w.re) * (fun w => w.re) +
        (fun w => w.im) * (fun w => w.im) - (fun _ => 1) := by
      funext w
      exact congrArg (fun x : ℝ => x - 1) (Complex.normSq_apply w)
    rw [h]
    exact ((hr.mul hr).add (hi.mul hi)).sub analyticAt_const
  · intro z _
    exact analyticAt_const
  · intro z hz
    have hn : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz.2
    change Complex.normSq z - 1 = 0
    rw [← Complex.sq_norm, hn]
    norm_num
  · intro z _
    rfl
  · rintro ⟨W, a, hW, hMW, hf, hg⟩
    have hI : Complex.I ∈ Metric.sphere (0 : ℂ) 1 := by
      simp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW Complex.I (hMW hI)
    let d : ℝ := ε / 2
    have hd : 0 < d := by dsimp [d]; linarith
    let z : ℂ := Complex.I + (d : ℂ) * Complex.I
    have hzW : z ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have he : z - Complex.I = (d : ℂ) * Complex.I := by dsimp [z]; abel
      rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
      dsimp [d]
      linarith
    have hre : z.re = 0 := by simp [z, Complex.add_re, Complex.mul_re]
    have him : z.im = 1 + d := by simp [z, Complex.add_im, Complex.mul_im]
    have hzU : z ∈ U := by change z.re < 1; rw [hre]; norm_num
    have hzV : z ∈ V := by change -1 < z.re; rw [hre]; norm_num
    have heq : f z = 0 := (hf ⟨hzW, hzU⟩).symm.trans (hg ⟨hzW, hzV⟩)
    change Complex.normSq z - 1 = 0 at heq
    rw [Complex.normSq_apply, hre, him] at heq
    nlinarith
