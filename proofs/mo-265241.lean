import OMAStatements.S_mo_265241
open OMA.S_mo_265241
open Set Filter
open scoped Topology

lemma oma_rotation_biholomorphism {n : ℕ} {G : Set (Space n)} {z : Space n}
    (hrot : ∀ a : ℂ, ‖a‖ = 1 → MapsTo (OMA.S_mo_265241.rotation z a) G G)
    {a : ℂ} (ha : ‖a‖ = 1) :
    IsBiholomorphism G (OMA.S_mo_265241.rotation z a) := by
  have ha0 : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hdiff (b : ℂ) : Differentiable ℂ (OMA.S_mo_265241.rotation z b) := by
    unfold OMA.S_mo_265241.rotation
    fun_prop
  refine ⟨hrot a ha, (hdiff a).differentiableOn, OMA.S_mo_265241.rotation z a⁻¹,
    hrot a⁻¹ (by simp [norm_inv, ha]), (hdiff a⁻¹).differentiableOn, ?_, ?_⟩
  · intro x _
    simp [OMA.S_mo_265241.rotation, smul_smul, ha0]
  · intro x _
    simp [OMA.S_mo_265241.rotation, smul_smul, ha0]

theorem OMA.solution : type_of% @OMA.S_mo_265241.main := by
  intro n G z hG hconn _ hz _ hrot f hf hinv
  have hfixed (a : ℂ) (ha : ‖a‖ = 1) (x : Space n) (hx : x ∈ G) :
      f (OMA.S_mo_265241.rotation z a x) = f x :=
    hinv _ (oma_rotation_biholomorphism hrot ha)
      (by simp [OMA.S_mo_265241.rotation]) x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG z hz
  have heq : f =ᶠ[𝓝 z] (fun _ => f z) := by
    filter_upwards [Metric.ball_mem_nhds z hr] with x hx
    have hxG : x ∈ G := hball hx
    let L : ℂ → Space n := fun t => z + t • (x - z)
    let g : ℂ → ℂ := fun t => f (L t) - f x
    have hL : Differentiable ℂ L := by
      dsimp [L]
      fun_prop
    have hmaps : MapsTo L (Metric.closedBall (0 : ℂ) 1) G := by
      intro t ht
      apply hball
      have ht' : ‖t‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using ht
      have hx' : ‖x - z‖ < r := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖z + t • (x - z) - z‖ < r
      rw [add_sub_cancel_left, norm_smul]
      exact lt_of_le_of_lt (by simpa using
        mul_le_mul_of_nonneg_right ht' (norm_nonneg (x - z))) hx'
    have hdiff : DifferentiableOn ℂ g (closure (Metric.ball (0 : ℂ) 1)) := by
      intro t ht
      have hft := (hf (L t) (hmaps (Metric.closure_ball_subset_closedBall ht))).differentiableAt
      exact ((hft.comp t (hL t)).sub (differentiableAt_const (f x))).differentiableWithinAt
    have hboundary (t : ℂ) (ht : t ∈ frontier (Metric.ball (0 : ℂ) 1)) :
        ‖g t‖ ≤ (0 : ℝ) := by
      have ht' : ‖t‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere ht
      change ‖f (OMA.S_mo_265241.rotation z t x) - f x‖ ≤ 0
      rw [hfixed t ht' x hxG, sub_self, norm_zero]
    have hzero : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) :=
      subset_closure (Metric.mem_ball_self zero_lt_one)
    have hnorm := Complex.norm_le_of_forall_mem_frontier_norm_le
      Metric.isBounded_ball hdiff.diffContOnCl hboundary hzero
    have hg : g 0 = 0 := norm_le_zero_iff.mp hnorm
    have hfx : f z - f x = 0 := by simpa [g, L] using hg
    exact (sub_eq_zero.mp hfx).symm
  exact hf.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) hconn hz heq
