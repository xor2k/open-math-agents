import OMAStatements.S_mo_244449

open OMA.S_mo_244449
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_244449.main := by
  let F : Space → Space := fun p => (-p.2.1, p.1, -p.2.2.1, 0)
  let V : Space → ℝ := fun p => |p.2.2.1|
  let x : ℝ → Space := fun t => (Real.cos t, Real.sin t, Real.exp (-t), 0)
  let y : ℝ → Space := fun t => (Real.cos t, Real.sin t, 0, 0)
  let fixed : ℝ → Space := fun a => (0, 0, 0, a)
  refine ⟨F, V, x, y, fixed, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    change ((-(0 : ℝ), 0, -(0 : ℝ), 0) : Space) = (0, 0, 0, 0)
    simp only [neg_zero]
  · intro a ε hε
    refine ⟨a + ε / 2, ?_, ?_⟩
    · intro heq
      linarith
    · change dist ((0, 0, 0, a + ε / 2) : Space) (0, 0, 0, a) < ε
      rw [dist_prod_same_left, dist_prod_same_left, dist_prod_same_left, Real.dist_eq]
      rw [show a + ε / 2 - a = ε / 2 by ring, abs_of_pos (half_pos hε)]
      linarith
  · intro p
    exact abs_nonneg p.2.2.1
  · intro p h h₀ h₁
    let c : ℝ := p.2.2.1
    change |c + h • (-c)| ≤ |c|
    rw [smul_eq_mul]
    calc
      |c + h * (-c)| = |(1 - h) * c| := by
        rw [show c + h * (-c) = (1 - h) * c by ring]
      _ = (1 - h) * |c| := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁)]
      _ ≤ |c| := by
        rw [sub_mul, one_mul]
        exact sub_le_self _ (mul_nonneg h₀ (abs_nonneg c))
  · intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact (Real.hasDerivAt_cos t).prodMk
      ((Real.hasDerivAt_sin t).prodMk (hexp.prodMk (hasDerivAt_const t (0 : ℝ))))
  · intro t
    have hzero := hasDerivAt_const t (0 : ℝ)
    simpa [F, y] using
      (Real.hasDerivAt_cos t).prodMk
        ((Real.hasDerivAt_sin t).prodMk (hzero.prodMk hzero))
  · intro t
    change |(0 : ℝ)| = 0
    exact abs_zero
  · intro t
    change 0 < |Real.exp (-t)|
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_pos _
  · have hdist : (fun t : ℝ => dist (x t) (y t)) = fun t => Real.exp (-t) := by
      funext t
      simp only [x, y, dist_prod_same_left, dist_prod_same_right, Real.dist_eq,
        sub_zero, abs_of_pos (Real.exp_pos (-t))]
    rw [hdist]
    exact Real.tendsto_exp_neg_atTop_nhds_zero
  · rintro ⟨p, hp⟩
    have hfst : Tendsto (Prod.fst : Space → ℝ) (nhds p) (nhds p.1) :=
      continuous_fst.tendsto p
    have hcos : Tendsto Real.cos atTop (nhds p.1) := hfst.comp hp
    have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have htimes : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi)) atTop atTop :=
      hcast.atTop_mul_const (mul_pos (by norm_num) Real.pi_pos)
    have hshift : Tendsto (fun n : ℕ => (n : ℝ) * (2 * Real.pi) + Real.pi)
        atTop atTop :=
      tendsto_atTop_add_const_right atTop Real.pi htimes
    have hplus : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds p.1) := by
      simpa only [Function.comp_def, Real.cos_nat_mul_two_pi] using hcos.comp htimes
    have hminus : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (nhds p.1) := by
      simpa only [Function.comp_def, Real.cos_nat_mul_two_pi_add_pi] using hcos.comp hshift
    have h₁ : p.1 = 1 := tendsto_nhds_unique hplus tendsto_const_nhds
    have h₂ : p.1 = -1 := tendsto_nhds_unique hminus tendsto_const_nhds
    linarith only [h₁, h₂]
  · refine ⟨0, Real.pi, ?_⟩
    intro heq
    have h := congrArg (Prod.fst : Space → ℝ) heq
    change Real.cos 0 = Real.cos Real.pi at h
    norm_num [Real.cos_zero, Real.cos_pi] at h
