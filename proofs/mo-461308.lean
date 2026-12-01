import OMAStatements.S_mo_461308

/-!
Uniform positive lower bound on the cosine of the angle between the projections onto a
rectangle-intersection and onto an affine subspace L: by compactness of the unit sphere,
a sequence with cosine tending to zero produces a limit unit vector in L.direction along
which stepping halfway from the closest point in the rectangle stays in the rectangle
and L while strictly decreasing distance to x.
-/

open scoped InnerProductSpace RealInnerProductSpace
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_461308.main := by
  intro n k hk1 hkn M L hdim hne
  by_contra h
  push Not at h
  have hstep : ∀ m : ℕ, ∃ x ∈ OMA.S_mo_461308.rectangle M, x ∉ L ∧
      ∃ y ∈ OMA.S_mo_461308.rectangle M, y ∈ L ∧
        (∀ z ∈ OMA.S_mo_461308.rectangle M, z ∈ L → dist x y ≤ dist x z) ∧
        ∃ p ∈ L, x - p ∈ L.directionᗮ ∧
          |Real.cos (InnerProductGeometry.angle (y - x) (p - x))| < 1 / ((m : ℝ) + 1) :=
    fun m => h (1 / ((m : ℝ) + 1)) (by positivity)
  choose x hxR hxL y hyR hyL hyMin p hpL hpOrth hcos using hstep
  have hxy_ne : ∀ m, x m - y m ≠ 0 := fun m heq =>
    hxL m ((sub_eq_zero.mp heq) ▸ hyL m)
  have hxp_ne : ∀ m, x m - p m ≠ 0 := fun m heq =>
    hxL m ((sub_eq_zero.mp heq) ▸ hpL m)
  have hratio : ∀ m : ℕ, ‖x m - p m‖ / ‖x m - y m‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have hyp_mem : y m - p m ∈ L.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hyL m) (hpL m)
    have hinner_orth : ⟪y m - p m, x m - p m⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp (hpOrth m) (y m - p m) hyp_mem
    have hinner : ⟪y m - x m, p m - x m⟫_ℝ = ‖p m - x m‖ ^ 2 := by
      have hdecomp : y m - x m = (y m - p m) + (p m - x m) := by abel
      rw [hdecomp, inner_add_left]
      have h0 : ⟪y m - p m, p m - x m⟫_ℝ = 0 := by
        rw [show p m - x m = -(x m - p m) by abel, inner_neg_right, hinner_orth, neg_zero]
      rw [h0, zero_add, real_inner_self_eq_norm_sq]
    have hcos_eq : Real.cos (InnerProductGeometry.angle (y m - x m) (p m - x m)) =
        ‖x m - p m‖ / ‖x m - y m‖ := by
      rw [InnerProductGeometry.cos_angle, hinner, norm_sub_rev (y m) (x m),
        norm_sub_rev (p m) (x m)]
      have hxp_pos : 0 < ‖x m - p m‖ := norm_pos_iff.mpr (hxp_ne m)
      field_simp
    have hnonneg : 0 ≤ ‖x m - p m‖ / ‖x m - y m‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hlt := hcos m
    rw [hcos_eq, abs_of_nonneg hnonneg] at hlt
    exact hlt
  let v : ℕ → EuclideanSpace ℝ (Fin n) := fun m => ‖x m - y m‖⁻¹ • (x m - y m)
  have hv_norm : ∀ m, ‖v m‖ = 1 := by
    intro m
    have hpos : 0 < ‖x m - y m‖ := norm_pos_iff.mpr (hxy_ne m)
    dsimp [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hv_sphere : ∀ m, v m ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := fun m => by
    simp [hv_norm m]
  obtain ⟨vstar, hvstar_cl, φ, hφ_mono, hv_tendsto⟩ :=
    tendsto_subseq_of_bounded Metric.isBounded_sphere hv_sphere
  rw [Metric.isClosed_sphere.closure_eq] at hvstar_cl
  have hvstar_norm : ‖vstar‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hvstar_cl
  let w : ℕ → EuclideanSpace ℝ (Fin n) := fun m => ‖x m - y m‖⁻¹ • (p m - y m)
  have hw_mem : ∀ m, w m ∈ L.direction := by
    intro m
    apply L.direction.smul_mem
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hpL m) (hyL m)
  have hdiff_tendsto : Tendsto (fun j => v (φ j) - w (φ j)) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hsub : v (φ j) - w (φ j) = ‖x (φ j) - y (φ j)‖⁻¹ • (x (φ j) - p (φ j)) := by
      dsimp [v, w]
      rw [← smul_sub]
      congr 1
      abel
    rw [hsub, norm_smul, norm_inv, norm_norm]
    have hle1 : ‖x (φ j) - y (φ j)‖⁻¹ * ‖x (φ j) - p (φ j)‖ ≤ 1 / ((φ j : ℝ) + 1) := by
      rw [inv_mul_eq_div]
      exact (hratio (φ j)).le
    have hjle : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ_mono.id_le j
    have hle2 : 1 / ((φ j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact hle1.trans hle2
  have hw_tendsto : Tendsto (fun j => w (φ j)) atTop (nhds vstar) := by
    have hsub : Tendsto (fun j => v (φ j) - (v (φ j) - w (φ j))) atTop (nhds (vstar - 0)) :=
      hv_tendsto.sub hdiff_tendsto
    simpa [sub_zero] using hsub
  have hvstar_mem : vstar ∈ L.direction :=
    (Submodule.closed_of_finiteDimensional L.direction).mem_of_tendsto hw_tendsto
      (Eventually.of_forall fun j => hw_mem (φ j))
  have hnorm_tendsto : Tendsto (fun j => ‖v (φ j) - (1 / 2 : ℝ) • vstar‖) atTop (nhds (1 / 2)) := by
    have ht : Tendsto (fun j => ‖v (φ j) - (1 / 2 : ℝ) • vstar‖) atTop
        (nhds ‖vstar - (1 / 2 : ℝ) • vstar‖) :=
      (hv_tendsto.sub tendsto_const_nhds).norm
    have heq : ‖vstar - (1 / 2 : ℝ) • vstar‖ = 1 / 2 := by
      rw [show vstar - (1 / 2 : ℝ) • vstar = (1 / 2 : ℝ) • vstar by module, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num), hvstar_norm, mul_one]
    rwa [heq] at ht
  have hEvNorm : ∀ᶠ j in atTop, ‖v (φ j) - (1 / 2 : ℝ) • vstar‖ < 1 :=
    hnorm_tendsto.eventually_lt_const (by norm_num)
  have hEvCoord : ∀ i : Fin n, ∀ᶠ j in atTop,
      (0 < vstar i → (1 / 2 : ℝ) * vstar i ≤ v (φ j) i) ∧
      (vstar i < 0 → v (φ j) i ≤ (1 / 2 : ℝ) * vstar i) := by
    intro i
    have hcoord : Tendsto (fun j => v (φ j) i) atTop (nhds (vstar i)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).tendsto vstar).comp hv_tendsto
    have h1 : ∀ᶠ j in atTop, 0 < vstar i → (1 / 2 : ℝ) * vstar i ≤ v (φ j) i := by
      by_cases hi : 0 < vstar i
      · exact Filter.Eventually.mono (hcoord (Ioi_mem_nhds (by linarith : (1 / 2 : ℝ) * vstar i < vstar i)))
          fun j hj _ => le_of_lt hj
      · exact Eventually.of_forall fun _ h => absurd h hi
    have h2 : ∀ᶠ j in atTop, vstar i < 0 → v (φ j) i ≤ (1 / 2 : ℝ) * vstar i := by
      by_cases hi : vstar i < 0
      · exact Filter.Eventually.mono (hcoord (Iio_mem_nhds (by linarith : vstar i < (1 / 2 : ℝ) * vstar i)))
          fun j hj _ => le_of_lt hj
      · exact Eventually.of_forall fun _ h => absurd h hi
    exact h1.and h2
  have hEvAll : ∀ᶠ j in atTop,
      ‖v (φ j) - (1 / 2 : ℝ) • vstar‖ < 1 ∧
      ∀ i : Fin n,
        (0 < vstar i → (1 / 2 : ℝ) * vstar i ≤ v (φ j) i) ∧
        (vstar i < 0 → v (φ j) i ≤ (1 / 2 : ℝ) * vstar i) :=
    hEvNorm.and (eventually_all.mpr hEvCoord)
  obtain ⟨j, hjNorm, hjCoord⟩ := hEvAll.exists
  let m : ℕ := φ j
  let d : ℝ := ‖x m - y m‖
  have hd_pos : 0 < d := norm_pos_iff.mpr (hxy_ne m)
  let z : EuclideanSpace ℝ (Fin n) := y m + ((1 / 2 : ℝ) * d) • vstar
  have hzL : z ∈ L := by
    have hsmul : ((1 / 2 : ℝ) * d) • vstar ∈ L.direction := L.direction.smul_mem _ hvstar_mem
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction hsmul (hyL m)
    simpa [vadd_eq_add, add_comm, z] using hvadd
  have hzR : z ∈ OMA.S_mo_461308.rectangle M := by
    intro i
    have hv_coord : x m i - y m i = d * v m i := by
      have hdv : d • v m = x m - y m := by
        dsimp [v, d]
        rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i) hdv
      simpa using hi.symm
    have hz_coord : z i = y m i + (1 / 2 : ℝ) * d * vstar i := by
      simp [z, mul_assoc]
    have hyM := abs_le.mp (hyR m i)
    have hxM := abs_le.mp (hxR m i)
    refine abs_le.mpr ?_
    rcases lt_trichotomy (vstar i) 0 with hneg | hzero | hpos
    · have hvm : v m i ≤ (1 / 2 : ℝ) * vstar i := (hjCoord i).2 hneg
      have hstep1 : x m i - y m i ≤ (1 / 2 : ℝ) * d * vstar i := by
        rw [hv_coord]
        nlinarith
      have hstep2 : (1 / 2 : ℝ) * d * vstar i ≤ 0 := by nlinarith
      rw [hz_coord]
      constructor <;> linarith
    · rw [hz_coord, hzero, mul_zero, add_zero]
      exact hyM
    · have hvm : (1 / 2 : ℝ) * vstar i ≤ v m i := (hjCoord i).1 hpos
      have hstep1 : (1 / 2 : ℝ) * d * vstar i ≤ x m i - y m i := by
        rw [hv_coord]
        nlinarith
      have hstep2 : 0 ≤ (1 / 2 : ℝ) * d * vstar i := by nlinarith
      rw [hz_coord]
      constructor <;> linarith
  have hdist : dist (x m) z < dist (x m) (y m) := by
    have hdiff : x m - z = d • (v m - (1 / 2 : ℝ) • vstar) := by
      have hdv : d • v m = x m - y m := by
        dsimp [v, d]
        rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
      rw [smul_sub, hdv, smul_smul]
      dsimp [z]
      rw [mul_comm d (1 / 2)]
      abel
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hd_pos]
    change d * ‖v (φ j) - (1 / 2 : ℝ) • vstar‖ < d
    nlinarith
  linarith [hyMin m z hzR hzL]
