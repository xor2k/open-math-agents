import OMAStatements.S_mo_472626

open OMA.S_mo_472626

set_option maxHeartbeats 1500000 in
private lemma disk_bound (h : ℂ → ℂ) (hh : Differentiable ℂ h) (R B : ℝ)
    (hR : 0 < R) (hB : ∀ w : ℂ, ‖w‖ = R → ‖h w‖ ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ R) : ‖h z‖ ≤ B := by
  have hc : ContinuousOn h (Metric.closedBall (0 : ℂ) R) := hh.continuous.continuousOn
  have hd : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) R) := hh.differentiableOn
  have hz' : z ∈ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall, dist_zero_right]
  have hB' : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖h w‖ ≤ B := by
    simpa [Metric.mem_sphere, dist_zero_right] using hB
  have hdc : DiffContOnCl ℂ h (Metric.ball (0 : ℂ) R) := hh.diffContOnCl
  have hb : Bornology.IsBounded (Metric.ball (0 : ℂ) R) := Metric.isBounded_ball
  have hf : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖h w‖ ≤ B := by
    rwa [frontier_ball _ hR.ne']
  have hz'' : z ∈ closure (Metric.ball (0 : ℂ) R) := by
    rwa [closure_ball _ hR.ne']
  first
  | exact Complex.norm_le_of_forall_mem_frontier_norm_le hdc hb hf hz''
  | exact?
  | apply?

theorem OMA.solution : type_of% @OMA.S_mo_472626.main := by
  classical
  intro a γ ha hγ K hK
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hK.isBounded
  let R : ℝ := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hKR : ∀ z ∈ K, ‖z‖ < R := by
    intro z hz
    have hz' : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr hz
    exact hz'.trans_le (le_max_left r 1)
  let C := Real.exp (a * R ^ γ)
  have hC : 1 ≤ C := Real.one_le_exp (mul_nonneg ha.le (Real.rpow_nonneg hR.le _))
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro f g hf hg hfg hgg
  obtain ⟨cf, hcf, Hf⟩ := hfg
  obtain ⟨cg, hcg, Hg⟩ := hgg
  let h := f - g
  let k := restrictZero K f - restrictZero K g
  let E := fun z : ℂ => Real.exp (-(a * ‖z‖ ^ γ))
  let M := weightedNorm a γ k
  have hk (z : ℂ) : k z = if z ∈ K then 0 else h z := by
    by_cases hz : z ∈ K <;> simp [h, k, restrictZero, hz]
  have H (z : ℂ) : ‖h z‖ ≤ (cf + cg) * Real.exp (a * ‖z‖ ^ γ) := by
    calc
      ‖h z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
      _ ≤ cf * Real.exp (a * ‖z‖ ^ γ) + cg * Real.exp (a * ‖z‖ ^ γ) :=
        add_le_add (Hf z) (Hg z)
      _ = _ := (add_mul _ _ _).symm
  have Hk (z : ℂ) : ‖k z‖ ≤ (cf + cg) * Real.exp (a * ‖z‖ ^ γ) := by
    rw [hk]
    split_ifs
    · exact norm_zero.trans_le (mul_nonneg (add_nonneg hcf.le hcg.le) (Real.exp_pos _).le)
    · exact H z
  have hb : BddAbove (Set.range fun z => E z * ‖k z‖) := by
    refine ⟨cf + cg, ?_⟩
    rintro _ ⟨z, rfl⟩
    calc
      E z * ‖k z‖ ≤ E z * ((cf + cg) * Real.exp (a * ‖z‖ ^ γ)) :=
        mul_le_mul_of_nonneg_left (Hk z) (Real.exp_pos _).le
      _ = cf + cg := by
        dsimp [E]
        rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have hM (z : ℂ) : E z * ‖k z‖ ≤ M := le_ciSup hb z
  have hM0 : 0 ≤ M :=
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg (k 0))).trans (hM 0)
  have hs (w : ℂ) (hw : ‖w‖ = R) : ‖h w‖ ≤ C * M := by
    have hwK : w ∉ K := fun hwK => (hKR w hwK).ne hw
    have hwM := hM w
    rw [hk, if_neg hwK] at hwM
    have hCE : C * E w = 1 := by
      dsimp [C, E]
      rw [hw, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      ‖h w‖ = C * (E w * ‖h w‖) := by rw [← mul_assoc, hCE, one_mul]
      _ ≤ C * M := mul_le_mul_of_nonneg_left hwM (zero_lt_one.trans_le hC).le
  change (⨆ z : ℂ, E z * ‖h z‖) ≤ C * M
  apply ciSup_le
  intro z
  by_cases hz : z ∈ K
  · have hzB : ‖h z‖ ≤ C * M := disk_bound h (hf.sub hg) R (C * M) hR hs z (hKR z hz).le
    have hE : E z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg ha.le (Real.rpow_nonneg (norm_nonneg z) _)))
    calc
      E z * ‖h z‖ ≤ 1 * ‖h z‖ := mul_le_mul_of_nonneg_right hE (norm_nonneg _)
      _ ≤ C * M := by simpa only [one_mul] using hzB
  · have hzM := hM z
    rw [hk, if_neg hz] at hzM
    exact hzM.trans (le_mul_of_one_le_left hM0 hC)
