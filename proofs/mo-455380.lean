import OMAStatements.S_mo_455380

open OMA.S_mo_455380
open Filter
open scoped ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_455380.main := by
  let h : ℝ → ℝ := expNegInvGlue
  have hz (x : ℝ) (hx : x ≤ 0) : h x = 0 :=
    expNegInvGlue.zero_of_nonpos hx
  have hp (x : ℝ) (hx : 0 < x) : 0 < h x :=
    expNegInvGlue.pos_of_pos hx
  have hs : ContDiff ℝ ∞ h := expNegInvGlue.contDiff
  have ht : ContDiff ℝ ∞ (fun x : ℝ => h (-x)) :=
    hs.comp contDiff_id.neg
  let f : ℝ → ℂ := fun x => Complex.ofReal (h x + h (-x))
  let g : ℝ → ℂ := fun x => Complex.ofReal (h x - h (-x))
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp (hs.add ht)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp (hs.sub ht)
  refine ⟨f, g, hf, hg, ?_, ?_, ?_, ?_⟩
  · simp [f, hz 0 le_rfl]
  · simp [g, hz 0 le_rfl]
  · funext x
    apply Quotient.sound
    change f x = g x ∨ f x = -g x
    rcases le_total x 0 with hx | hx
    · right
      simp [f, g, hz x hx]
    · left
      simp [f, g, hz (-x) (neg_nonpos.mpr hx)]
  · rintro (he | he)
    · rcases Metric.eventually_nhds_iff.mp he with ⟨ε, hε, hd⟩
      have hx : -(ε / 2) < 0 := by linarith
      have heq := hd (y := -(ε / 2)) (by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
        linarith)
      change f (-(ε / 2)) = g (-(ε / 2)) at heq
      have hre := congrArg Complex.re heq
      have hpos := hp (ε / 2) (half_pos hε)
      simp [f, g, hz _ hx.le] at hre
      linarith
    · rcases Metric.eventually_nhds_iff.mp he with ⟨ε, hε, hd⟩
      have heq := hd (y := ε / 2) (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        linarith)
      change f (ε / 2) = -g (ε / 2) at heq
      have hre := congrArg Complex.re heq
      have hpos := hp (ε / 2) (half_pos hε)
      simp [f, g, hz _ (neg_nonpos.mpr (half_pos hε).le)] at hre
      linarith
