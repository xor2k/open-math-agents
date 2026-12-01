import OMAStatements.S_mo_418206

open Filter OMA.S_mo_418206
open scoped InnerProductSpace Topology

namespace OMA_mo_418206

/-- The squared distance identity bounds the norm of the weak limit. -/
private theorem ballCondition {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    NetCondition (Metric.closedBall (0 : H) 1) (3 / 5) (1 / 5) := by
  intro I _ _ _ u x hu hweak hdist
  have hinner : Tendsto (fun i => ⟪x, u i⟫_ℝ) atTop (𝓝 (‖x‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using hweak (innerSL ℝ x)
  have hlim : Tendsto (fun i => 1 - 2 * ⟪x, u i⟫_ℝ + ‖x‖ ^ 2)
      atTop (𝓝 (1 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2)) :=
    (tendsto_const_nhds.sub (hinner.const_mul 2)).add_const (‖x‖ ^ 2)
  have hbound : (3 / 5 : ℝ) ^ 2 ≤ 1 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 := by
    refine ge_of_tendsto' hlim fun i => ?_
    have hdist_sq := (sq_le_sq₀ (by norm_num) (norm_nonneg _)).2 (hdist i)
    have hnorm : ‖u i‖ ≤ 1 := mem_closedBall_zero_iff.mp (hu i)
    have hnorm_sq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hnorm
    rw [norm_sub_sq_real, real_inner_comm x (u i)] at hdist_sq
    nlinarith only [hdist_sq, hnorm_sq]
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
  nlinarith only [hbound]

private abbrev SequenceSpace := lp (fun _ : ℕ => ℝ) 2

/-- Square summability forces the coordinates of a Riesz representative to tend to zero. -/
private theorem singleWeakNull (c : ℝ) (φ : SequenceSpace →L[ℝ] ℝ) :
    Tendsto (fun n : ℕ => φ (lp.single 2 (n + 1) c)) atTop (𝓝 0) := by
  let y := (InnerProductSpace.toDual ℝ SequenceSpace).symm φ
  have hs : Summable (fun n : ℕ => (y n) ^ 2) := by
    simpa only [Real.inner_apply, pow_two] using lp.summable_inner (𝕜 := ℝ) y y
  have hy : Tendsto (fun n : ℕ => y n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    change Tendsto (fun n : ℕ => |y n|) atTop (𝓝 0)
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt
  have h := (hy.comp (tendsto_add_atTop_nat 1)).mul_const c
  simpa only [Function.comp_def, zero_mul, ← Real.inner_apply, ← lp.inner_single_right,
    show ∀ z : SequenceSpace, ⟪y, z⟫_ℝ = φ z from
      fun _ => InnerProductSpace.toDual_symm_apply] using h

end OMA_mo_418206

open OMA_mo_418206 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_418206.main) := by
  rintro ⟨b, a, _, hb, ha, h⟩
  let B := Metric.closedBall (0 : SequenceSpace) 1
  have hB : closure (convexHull ℝ B) = B := by
    rw [convexHull_eq_self.mpr (convex_closedBall _ _), Metric.isClosed_closedBall.closure_eq]
  have hscaled : NetCondition B (b * (3 / 5)) (a * (1 / 5)) :=
    (h SequenceSpace B Set.Subset.rfl hB (3 / 5) (1 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp ballCondition
  let x : SequenceSpace := lp.single 2 0 (4 / 5)
  let v (n : ℕ) : SequenceSpace := lp.single 2 (n + 1) (3 / 5)
  let u (n : ℕ) := x + v n
  have hx : ‖x‖ = 4 / 5 := by
    dsimp [x]
    rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hv (n : ℕ) : ‖v n‖ = 3 / 5 := by
    dsimp [v]
    rw [lp.norm_single (by norm_num), Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hu (n : ℕ) : u n ∈ B := by
    have horth : ⟪x, v n⟫_ℝ = 0 := by
      change ⟪x, lp.single 2 (n + 1) (3 / 5)⟫_ℝ = 0
      rw [lp.inner_single_right, lp.single_apply_ne 2 0 _ (Nat.succ_ne_zero n), inner_zero_left]
    apply mem_closedBall_zero_iff.mpr
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).1
    change ‖x + v n‖ ^ 2 ≤ 1 ^ 2
    rw [norm_add_sq_real, horth, hx, hv]
    norm_num
  have hweak (φ : SequenceSpace →L[ℝ] ℝ) :
      Tendsto (fun n => φ (u n)) atTop (𝓝 (φ x)) := by
    simpa only [u, map_add, add_zero] using
      (tendsto_const_nhds.add (singleWeakNull (3 / 5) φ) :
        Tendsto (fun n => φ x + φ (v n)) atTop (𝓝 (φ x + 0)))
  have hdist (n : ℕ) : b * (3 / 5) ≤ ‖u n - x‖ := by
    rw [show u n - x = v n by exact add_sub_cancel_left x (v n), hv]
    linarith only [hb]
  have hlimit := hscaled ℕ u x hu hweak hdist
  rw [hx] at hlimit
  linarith only [ha, hlimit]
