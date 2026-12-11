import OMAStatements.S_mo_455897

open Set Metric

namespace OMA.S_mo_455897

private theorem divisor_insert {D : ℂ → ℕ} (hD : Divisor D) {z : ℂ}
    (hz : z ∈ disk) : Divisor (insertPoint D z) := by
  classical
  constructor
  · intro x hx
    have hne : x ≠ z := fun h => hx (h.symm ▸ hz)
    simp [insertPoint, hD.1 x hx, hne]
  · intro r hr
    refine ((hD.2 r hr).union (finite_singleton z)).subset ?_
    intro x hx
    change ‖x‖ ≤ r ∧ insertPoint D z x ≠ 0 at hx
    by_cases h : x = z
    · exact Or.inr h
    · exact Or.inl ⟨hx.1, by simpa [insertPoint, h] using hx.2⟩

private theorem infinite_insert {D : ℂ → ℕ} (hD : {x | D x ≠ 0}.Infinite) (z : ℂ) :
    {x | insertPoint D z x ≠ 0}.Infinite := by
  refine hD.mono ?_
  intro x hx
  change D x ≠ 0 at hx
  change insertPoint D z x ≠ 0
  unfold insertPoint
  omega

end OMA.S_mo_455897

open OMA.S_mo_455897

theorem OMA.solution : type_of% @OMA.S_mo_455897.main := by
  intro D hD hI w hw hwD
  rintro ⟨F, hF, hs, hc⟩
  have hn : F D w ≠ 0 := fun h => ((hF D hD hI).2 w hw).mp h hwD
  have hp : 0 < ‖F D w‖ := norm_pos_iff.mpr hn
  obtain ⟨r, hr, hclose⟩ := hc (‖F D w‖ / 2) (by linarith)
  have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  let R : ℝ := (max r ‖w‖ + 1) / 2
  have hmax : max r ‖w‖ < 1 := max_lt hr hwn
  have hR : R < 1 := by dsimp [R]; linarith
  have hrR : r < R := by
    have := le_max_left r ‖w‖
    dsimp [R]
    linarith
  have hwR : ‖w‖ < R := by
    have := le_max_right r ‖w‖
    dsimp [R]
    linarith
  let g : ℂ → ℂ := fun z => F (insertPoint D z) w - F D w
  have hg : DifferentiableOn ℂ g disk := hs.sub (differentiableOn_const _)
  have hb : ∀ z ∈ frontier (ball (0 : ℂ) R), ‖g z‖ ≤ ‖F D w‖ / 2 := by
    intro z hz
    have hzR : ‖z‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
    have hzd : z ∈ disk := mem_ball_zero_iff.mpr (hzR ▸ hR)
    apply le_of_lt (hclose (insertPoint D z) (divisor_insert hD hzd) (infinite_insert hI z) ?_)
    intro x hx
    have hne : x ≠ z := by
      intro h
      rw [h, hzR] at hx
      exact (not_le_of_gt hrR) hx
    simp [insertPoint, hne]
  have hbound : ‖g w‖ ≤ ‖F D w‖ / 2 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (closedBall_subset_ball hR)) hb
      (subset_closure (mem_ball_zero_iff.mpr hwR))
  have hz : F (insertPoint D w) w = 0 := by
    apply ((hF _ (divisor_insert hD hw) (infinite_insert hI w)).2 w hw).mpr
    simp [insertPoint]
  have he : ‖g w‖ = ‖F D w‖ := by simp [g, hz]
  rw [he] at hbound
  linarith
