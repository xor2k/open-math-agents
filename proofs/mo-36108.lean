import OMAStatements.S_mo_36108

open OMA.S_mo_36108

namespace Mo36108

noncomputable section

private def circle (t : ℝ) : Euc 1 := !₂[Real.cos t, Real.sin t]

private lemma circle_mem (t : ℝ) : circle t ∈ Metric.sphere (0 : Euc 1) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
  simp [circle, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

private lemma circle_smooth : ContDiff ℝ 1 circle := by
  apply (contDiff_piLp 2).2
  intro i
  fin_cases i
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

private def point (t : ℝ) : Sphere 1 := ⟨circle t, circle_mem t⟩

private lemma point_cont : Continuous point :=
  circle_smooth.continuous.subtype_mk _

private def a : Sphere 2 :=
  ⟨!₂[0, 1, 0], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_succ]⟩

private def b : Sphere 2 :=
  ⟨!₂[1, 0, 0], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_succ]⟩

private def coord : Euc 2 →L[ℝ] ℝ := EuclideanSpace.proj 0

private def f : SphereMap 2 1 := ContinuousMap.const _ (point 0)

private def g : SphereMap 2 1 :=
  ⟨fun x => point (coord x.val),
    point_cont.comp (coord.continuous.comp continuous_subtype_val)⟩

private lemma bound : SphereBound f 0 := by
  refine ⟨le_rfl, fun _ => circle 0, fun _ => rfl, contDiffOn_const, ?_⟩
  intro x
  exact ⟨0, (hasFDerivAt_const _ _).hasFDerivWithinAt, fun v _ => by simp⟩

private lemma multiple : IsMultiple 1 f g := by
  refine ⟨a, rfl, ?_⟩
  intro q _ _ hq
  refine Eq.trans ?_ (pow_one (M := HomotopyGroup.Pi 2 (Sphere 1) (f a))
    ⟦loopOf f q a hq⟧).symm
  apply Quotient.sound
  change ContinuousMap.HomotopicRel (g.comp q) (f.comp q) (Cube.boundary (Fin 2))
  refine ⟨{
    toFun := fun z => point ((1 - (z.1 : ℝ)) * coord (q z.2).val)
    continuous_toFun := point_cont.comp (by fun_prop)
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_
  }⟩
  · intro x
    change point ((1 - ((0 : unitInterval) : ℝ)) * coord (q x).val) = point (coord (q x).val)
    simp
  · intro x
    change point ((1 - ((1 : unitInterval) : ℝ)) * coord (q x).val) = point 0
    simp
  · intro t x hx
    change point ((1 - (t : ℝ)) * coord (q x).val) = point (coord (q x).val)
    rw [hq x hx]
    change point ((1 - (t : ℝ)) * 0) = point 0
    rw [mul_zero]

private lemma obstruction (H : Euc 2 → Euc 1) (he : IsDiskExtension g H)
    (hb : DiskBound H (1 * classStretch f)) : False := by
  have hs : classStretch f ≤ 0 := by
    apply csInf_le
    · exact ⟨0, fun _ ⟨_, _, h⟩ => h.1⟩
    · exact ⟨f, ContinuousMap.Homotopic.refl f, bound⟩
  have hz : ∀ x ∈ disk 2, fderivWithin ℝ H (disk 2) x = 0 := by
    intro x hx
    exact norm_le_zero_iff.mp ((hb x hx).trans (by simpa using hs))
  have hc : Convex ℝ (disk 2) := convex_closedBall _ _
  have eq := hc.is_const_of_fderivWithin_eq_zero (he.1.differentiableOn one_ne_zero) hz
    (Metric.sphere_subset_closedBall b.property) (Metric.sphere_subset_closedBall a.property)
  rw [he.2.2 b, he.2.2 a] at eq
  have e := congrArg (fun v : Euc 1 => v 1) eq
  change Real.sin 1 = Real.sin 0 at e
  rw [Real.sin_zero] at e
  exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num : (0 : ℝ) < 1)
    (by linarith [Real.two_le_pi])).ne' e

end

end Mo36108

open Mo36108

theorem OMA.solution : type_of% @OMA.S_mo_36108.main := by
  refine ⟨2, 1, 1, by decide, by decide, f, g, ⟨0, bound⟩, multiple, ?_, ?_⟩
  · exact ⟨circle ∘ coord, (circle_smooth.comp coord.contDiff).contDiffOn,
      fun x _ => circle_mem _, fun _ => rfl⟩
  · intro H he hb
    exact obstruction H he (by simpa using hb)
