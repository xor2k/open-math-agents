import OMAStatements.S_mo_453999

namespace OMA.Mo453999Counterexample

open S_mo_453999

private def q (x y : ℝ) : ℝ := 1 + (x ^ 2 + y ^ 2)

private theorem q_pos (x y : ℝ) : 0 < q x y := by
  unfold q
  positivity

private theorem q_comm (x y : ℝ) : q x y = q y x := by
  unfold q
  ring

noncomputable def u (p : Plane) : ℝ := 2 / q p.1 p.2 - 1

noncomputable def c (p : Plane) : ℝ := 8 / q p.1 p.2 ^ 2

private theorem q_deriv (t a : ℝ) :
    HasDerivAt (fun x => q x a) (2 * t) t := by
  have h : HasDerivAt (fun x => q x a) _ t :=
    (hasDerivAt_const t (1 : ℝ)).add
      (((hasDerivAt_id t).pow 2).add (hasDerivAt_const t (a ^ 2)))
  convert h using 1
  simp only [id_eq]
  ring

private theorem slice_deriv (a : ℝ) :
    deriv (fun x => 2 / q x a - 1) = fun t => -4 * t / q t a ^ 2 := by
  funext t
  have h : HasDerivAt (fun x => 2 / q x a - 1) _ t :=
    ((hasDerivAt_const t (2 : ℝ)).div (q_deriv t a)
      (q_pos t a).ne').sub (hasDerivAt_const t (1 : ℝ))
  rw [h.deriv]
  ring

private theorem slice_second (t a : ℝ) :
    deriv (deriv (fun x => 2 / q x a - 1)) t =
      (-4 * q t a + 16 * t ^ 2) / q t a ^ 3 := by
  rw [slice_deriv]
  have h : HasDerivAt (fun x => -4 * x / q x a ^ 2) _ t :=
    ((hasDerivAt_id t).const_mul (-4 : ℝ)).div
      ((q_deriv t a).pow 2) (pow_ne_zero 2 (q_pos t a).ne')
  rw [h.deriv]
  simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [(q_pos t a).ne']
  ring

private theorem equation (p : Plane) : lap u p + c p * u p = 0 := by
  rcases p with ⟨x, y⟩
  have hy : (fun t => u (x, t)) = fun t => 2 / q t x - 1 := by
    funext t
    change 2 / q x t - 1 = _
    rw [q_comm x t]
  unfold lap
  rw [hy, slice_second]
  change deriv (deriv (fun t => 2 / q t y - 1)) x +
    (-4 * q y x + 16 * y ^ 2) / q y x ^ 3 +
    8 / q x y ^ 2 * (2 / q x y - 1) = 0
  rw [slice_second, q_comm y x]
  field_simp [(q_pos x y).ne']
  unfold q
  ring

private theorem u_smooth : ContDiff ℝ 2 u := by
  unfold u
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.div contDiff_const
  · unfold q
    fun_prop
  · intro p
    exact (q_pos p.1 p.2).ne'

private theorem c_analytic : AnalyticOnNhd ℝ c Set.univ := by
  intro p _
  unfold c
  apply AnalyticAt.div analyticAt_const
  · apply AnalyticAt.pow
    have hx : AnalyticAt ℝ (fun z : Plane => z.1) p :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt p
    have hy : AnalyticAt ℝ (fun z : Plane => z.2) p :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt p
    exact analyticAt_const.add ((hx.pow 2).add (hy.pow 2))
  · exact pow_ne_zero 2 (q_pos p.1 p.2).ne'

theorem u_solves : Solves c (fun _ => 0) u := by
  refine ⟨u_smooth.continuous.continuousOn, u_smooth.contDiffOn,
    fun p _ => equation p, ?_⟩
  intro p hp
  change p.1 ^ 2 + p.2 ^ 2 = 1 at hp
  change 2 / q p.1 p.2 - 1 = 0
  norm_num [q, hp]

theorem zero_solves : Solves c (fun _ => 0) (fun _ => 0) := by
  refine ⟨continuous_const.continuousOn, contDiff_const.contDiffOn, ?_, fun _ _ => rfl⟩
  intro p _
  simp [lap]

theorem c_pos : ∀ p, 0 < c p :=
  fun p => div_pos (by norm_num) (pow_pos (q_pos p.1 p.2) 2)

theorem c_ana : AnalyticOnNhd ℝ c Set.univ := c_analytic

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_453999.main) := by
  intro h
  have hu := h c c_pos c_ana (fun _ => 0) continuous_const.continuousOn u (fun _ => 0)
    u_solves zero_solves
  have hp : ((0, 0) : Plane) ∈ disk := by norm_num [disk]
  have hzero := hu hp
  change 2 / q 0 0 - 1 = 0 at hzero
  norm_num [q] at hzero

end OMA.Mo453999Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453999.main) :=
  OMA.Mo453999Counterexample.disproof_aux
