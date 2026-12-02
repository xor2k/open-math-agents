import OMAStatements.S_mo_376349

open OMA.S_mo_376349
open scoped BigOperators InnerProductSpace

private theorem clip_spec {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : ℝ) (d : V) (hR : 0 ≤ R) :
    ‖clip R d‖ ≤ R ∧
      ∀ w : V, ‖w‖ ≤ R → ⟪(1 / 2 : ℝ) • (d - clip R d), w - clip R d⟫_ℝ ≤ 0 := by
  by_cases hd : ‖d‖ ≤ R
  · rw [clip, if_pos hd]
    exact ⟨hd, fun w _ => by simp⟩
  have hdpos : 0 < ‖d‖ := hR.trans_lt (lt_of_not_ge hd)
  let t := R / ‖d‖
  have ht0 : 0 ≤ t := div_nonneg hR hdpos.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hdpos).mpr (by simpa using (lt_of_not_ge hd).le)
  have ht_mul : t * ‖d‖ = R := div_mul_cancel₀ _ hdpos.ne'
  rw [clip, if_neg hd]
  change ‖t • d‖ ≤ R ∧ ∀ w, ‖w‖ ≤ R → ⟪(1 / 2 : ℝ) • (d - t • d), w - t • d⟫_ℝ ≤ 0
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ht_mul]
  · intro w hw
    have hinner : ⟪d, w⟫_ℝ ≤ ‖d‖ * R :=
      (real_inner_le_norm d w).trans (mul_le_mul_of_nonneg_left hw hdpos.le)
    have hclip_inner : ⟪d, t • d⟫_ℝ = ‖d‖ * R := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, ht_mul, mul_comm]
    have hsupport : ⟪d, w - t • d⟫_ℝ ≤ 0 := by
      rw [inner_sub_right, hclip_inner]
      exact sub_nonpos.mpr hinner
    have hresidual : d - t • d = (1 - t) • d := by rw [sub_smul, one_smul]
    rw [hresidual, smul_smul, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (by norm_num) (sub_nonneg.mpr ht1)) hsupport

private theorem pairSum_eq_sum_inner {I E V : Type} [DecidableEq I] [Fintype I] [Fintype E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (l r : E → I) (p : E → V) (z : I → V) :
    pairSum l r p z = ∑ i, ⟪adjoint l r p i, z i⟫_ℝ := by
  have sum_endpoint (j : I) (v : V) :
      (∑ i, ⟪(if j = i then v else 0), z i⟫_ℝ) = ⟪v, z j⟫_ℝ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  unfold pairSum adjoint
  simp_rw [sum_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [inner_sub_left]
  rw [inner_sub_right, Finset.sum_sub_distrib, sum_endpoint, sum_endpoint]

theorem OMA.solution : type_of% @OMA.S_mo_376349.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ _ R a b hR c p q
    have hc : (2 : ℝ) • c = a - b - clip R (a - b) := by
      dsimp only [c, correction]
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    have hpq : p - q = clip R (a - b) := by
      dsimp only [p, q]
      calc
        a - c - (b + c) = (a - b) - (2 : ℝ) • c := by rw [two_smul]; abel
        _ = _ := by rw [hc]; abel
    obtain ⟨hclip, hsupport⟩ := clip_spec R (a - b) hR
    refine ⟨by rwa [hpq], ?_⟩
    intro x y hxy
    have hx : x - a = (x - p) - c := by dsimp only [p]; abel
    have hy : y - b = (y - q) + c := by dsimp only [q]; abel
    have hp : p - a = -c := by dsimp only [p]; abel
    have hq : q - b = c := by dsimp only [q]; abel
    have hsub : (x - p) - (y - q) = (x - y) - (p - q) := by abel
    have hinner : ⟪c, (x - p) - (y - q)⟫_ℝ ≤ 0 := by
      rw [hsub, hpq]
      exact hsupport (x - y) hxy
    rw [inner_sub_right] at hinner
    rw [hx, hy, hp, hq, norm_neg, norm_sub_sq_real (x - p) c, norm_add_sq_real (y - q) c,
      real_inner_comm c (x - p), real_inner_comm c (y - q)]
    linarith only [hinner]
  · intro I E V _ _ _ _ _ l r R g p z
    let a := dualPoint l r g p
    have hpoint (i : I) :
        ‖z i - g i‖ ^ 2 / 2 + ⟪adjoint l r p i, z i⟫_ℝ =
          (‖a i - g i‖ ^ 2 / 2 + ⟪adjoint l r p i, a i⟫_ℝ) + ‖z i - a i‖ ^ 2 / 2 := by
      let d := adjoint l r p i
      have ha : a i = g i - d := rfl
      have hag : a i - g i = -d := by rw [ha]; abel
      have hzg : z i - g i = (z i - a i) - d := by rw [ha]; abel
      have hinner : ⟪d, z i⟫_ℝ - ⟪d, a i⟫_ℝ = ⟪d, z i - a i⟫_ℝ := (inner_sub_right ..).symm
      change ‖z i - g i‖ ^ 2 / 2 + ⟪d, z i⟫_ℝ =
        (‖a i - g i‖ ^ 2 / 2 + ⟪d, a i⟫_ℝ) + ‖z i - a i‖ ^ 2 / 2
      rw [hzg, hag, norm_sub_sq_real, norm_neg, real_inner_comm d (z i - a i), ← hinner]
      ring
    have hsum : loss g z + pairSum l r p z = loss g a + pairSum l r p a + loss a z := by
      rw [pairSum_eq_sum_inner, pairSum_eq_sum_inner]
      unfold loss
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hpoint i
    have hgap : loss g z - lowerBound l r R g p = loss a z +
        (∑ e, (R e * ‖p e‖ - ⟪p e, z (l e) - z (r e)⟫_ℝ)) := by
      rw [lowerBound, Finset.sum_sub_distrib]
      change loss g z - (loss g a + pairSum l r p a - _) = loss a z + (_ - pairSum l r p z)
      linarith only [hsum]
    refine ⟨hgap, ?_⟩
    intro hz
    have hnonneg : 0 ≤ ∑ e, (R e * ‖p e‖ - ⟪p e, z (l e) - z (r e)⟫_ℝ) := by
      apply Finset.sum_nonneg
      intro e _
      apply sub_nonneg.mpr ((real_inner_le_norm _ _).trans ?_)
      rw [mul_comm (R e) (‖p e‖)]
      exact mul_le_mul_of_nonneg_left (hz e) (norm_nonneg (p e))
    change lowerBound l r R g p + loss a z ≤ loss g z
    linarith only [hgap, hnonneg]
  · intro I E V _ _ _ _ _ l r R g p e hlr z yl yr c z'
    have hupdate (i : I) :
        adjoint l r (Function.update p e c) i - adjoint l r p i =
          ((if l e = i then c else 0) - (if r e = i then c else 0)) -
            ((if l e = i then p e else 0) - (if r e = i then p e else 0)) := by
      unfold adjoint
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single e]
      · simp
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp
    have hz' (i : I) : z' i = z i - (adjoint l r (Function.update p e c) i - adjoint l r p i) := by
      dsimp only [z', z, dualPoint]
      abel
    refine ⟨?_, ?_, ?_⟩
    · rw [hz', hupdate]
      simp [hlr.symm, yl, sub_sub_eq_add_sub]
    · rw [hz', hupdate]
      simp only [if_neg hlr, if_true, zero_sub, neg_sub_neg, yr, sub_sub_eq_add_sub,
        sub_add_eq_add_sub]
    · intro i hil hir
      rw [hz', hupdate]
      simp [Ne.symm hil, Ne.symm hir]
  · intro I E V _ _ _ l r R c rho err z hrho herr hR hz
    have hdenom : 0 < rho + err := add_pos_of_pos_of_nonneg hrho herr
    have hscale : 0 ≤ rho / (rho + err) := div_nonneg hrho.le hdenom.le
    constructor
    · intro e
      have hdiff : shrink c rho err z (l e) - shrink c rho err z (r e) =
          (rho / (rho + err)) • (z (l e) - z (r e)) := by
        simp only [shrink, add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale]
      calc
        _ ≤ (rho / (rho + err)) * (R e + err) := mul_le_mul_of_nonneg_left (hz e) hscale
        _ ≤ R e := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]
          nlinarith only [mul_nonneg (sub_nonneg.mpr (hR e)) herr]
    · have hfactor : rho / (rho + err) - 1 = -(err / (rho + err)) := by
        field_simp [hdenom.ne']
        ring
      have hdiff (i : I) : shrink c rho err z i - z i =
          -(err / (rho + err)) • (z i - c) := by
        rw [← hfactor, sub_smul, one_smul]
        unfold shrink
        abel
      unfold loss
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (div_nonneg herr hdenom.le)]
      ring
