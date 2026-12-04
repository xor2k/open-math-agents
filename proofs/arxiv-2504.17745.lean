import OMAStatements.S_arxiv_2504_17745

open OMA.S_arxiv_2504_17745
open Set MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_17745.main := by
  intro low high c t hc ht hl hh hn hd hineq
  let w : ℝ → ℝ := fun s => Real.exp (c * (s - t))
  let f : ℝ → ℝ := fun s => c * (w s * low s)
  let F : ℝ → ℝ := fun x => ∫ s in 0..x, f s
  have hw : Continuous w := by
    dsimp [w]
    fun_prop
  have hwderiv (s : ℝ) : HasDerivAt w (c * w s) s := by
    have h := (hasDerivAt_id s).sub_const t
    simpa [w, mul_comm] using (h.const_mul c).exp
  have hf : ContinuousOn f (Icc 0 t) :=
    continuousOn_const.mul (hw.continuousOn.mul hl)
  have hfi : IntervalIntegrable f volume 0 t :=
    hf.intervalIntegrable_of_Icc ht.le
  have hFc : ContinuousOn F (Icc 0 t) := by
    have hi : IntegrableOn f (uIcc 0 t) := by
      rw [uIcc_of_le ht.le]
      exact hf.integrableOn_compact isCompact_Icc
    simpa [F, uIcc_of_le ht.le] using intervalIntegral.continuousOn_primitive_interval hi
  have hFd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt F (f s) s := by
    have hsub : uIcc 0 s ⊆ Icc 0 t := by
      rw [uIcc_of_le hs.1.le]
      exact Icc_subset_Icc le_rfl hs.2.le
    have hsint : IntervalIntegrable f volume 0 s :=
      (hf.mono hsub).intervalIntegrable
    have hnear : Icc (0 : ℝ) t ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
    have hcont : ContinuousAt f s :=
      (hf s (Ioo_subset_Icc_self hs)).continuousAt hnear
    refine intervalIntegral.integral_hasDerivAt_right hsint ?_ hcont
    exact ⟨Icc 0 t, hnear, (hf.integrableOn_compact isCompact_Icc).aestronglyMeasurable⟩
  have hanti : AntitoneOn (fun s => w s * (low s + high s) - F s) (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      ((hw.continuousOn.mul (hl.add hh)).sub hFc)
    · rw [interior_Icc]
      intro s hs
      exact (((hwderiv s).mul (hd s hs).hasDerivAt).sub (hFd s hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      have hD : HasDerivAt (fun u => w u * (low u + high u) - F u)
          (c * w s * (low s + high s) + w s * deriv (fun u => low u + high u) s - f s) s := by
        exact ((hwderiv s).mul (hd s hs).hasDerivAt).sub (hFd s hs)
      change deriv (fun u => w u * (low u + high u) - F u) s ≤ 0
      rw [hD.deriv]
      calc
        _ = w s * (deriv (fun u => low u + high u) s + c * high s) := by
          dsimp [f]
          ring
        _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hineq s hs])
  have hE := hanti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht.le
  have hF : F t = c * (∫ s in 0..t, w s * low s) := by
    exact intervalIntegral.integral_const_mul c (fun s => w s * low s)
  have htbound : high t ≤ (low 0 + high 0) * Real.exp (-(c * t)) + F t := by
    have hsum : low t + high t - F t ≤ Real.exp (-(c * t)) * (low 0 + high 0) := by
      simpa [F, w, mul_neg] using hE
    linarith only [hsum, hn t (right_mem_Icc.mpr ht.le)]
  constructor
  · simpa only [hF] using htbound
  · suffices hb : F t ≤ sSup (low '' Ioo 0 t) by
      simpa only [hF] using add_le_add (le_refl ((low 0 + high 0) * Real.exp (-(c * t)))) hb
    let M := sSup (low '' Ioo 0 t)
    have hbd : BddAbove (low '' Ioo 0 t) :=
      (isCompact_Icc.image_of_continuousOn hl).bddAbove.mono
        (image_mono Ioo_subset_Icc_self)
    have hM (s : ℝ) (hs : s ∈ Ioo 0 t) : low s ≤ M :=
      le_csSup hbd ⟨s, hs, rfl⟩
    have hm : 0 ≤ M := by
      have hs : t / 2 ∈ Ioo (0 : ℝ) t := ⟨by linarith, by linarith⟩
      exact (hn _ (Ioo_subset_Icc_self hs)).trans (hM _ hs)
    have hg : IntervalIntegrable (fun s => (c * w s) * M) volume 0 t :=
      ((continuous_const.mul hw).mul continuous_const).intervalIntegrable 0 t
    have hcomp : F t ≤ ∫ s in 0..t, (c * w s) * M := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo ht.le hfi hg
      intro s hs
      simpa only [f, mul_assoc] using
        mul_le_mul_of_nonneg_left (hM s hs) (mul_nonneg hc.le (Real.exp_pos (c * (s - t))).le)
    have hval : (∫ s in 0..t, (c * w s) * M) = (w t - w 0) * M := by
      rw [sub_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => (hwderiv s).mul_const M) hg
    calc
      F t ≤ (w t - w 0) * M := hcomp.trans_eq hval
      _ ≤ M := by
        have hwt : w t = 1 := by simp [w]
        have hw0 : 0 ≤ w 0 := (Real.exp_pos _).le
        rw [hwt]
        exact (mul_le_mul_of_nonneg_right (sub_le_self 1 hw0) hm).trans_eq (one_mul M)
