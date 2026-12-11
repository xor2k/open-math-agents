import OMAStatements.S_mo_402062

namespace OMA.Mo402062Helper

open Filter Set
open scoped Topology

lemma nef_pow_push {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (intersection : E ≃L[ℂ] (E →L[ℂ] ℂ)) (effective : Set E)
    (push pull : E →L[ℂ] E)
    (adjoint : ∀ x y, intersection (push x) y = intersection x (pull y))
    (pull_effective : MapsTo pull effective effective) :
    ∀ n : ℕ, ∀ x, OMA.S_mo_402062.Nef intersection.toContinuousLinearMap effective x →
      OMA.S_mo_402062.Nef intersection.toContinuousLinearMap effective ((push ^ n) x) := by
  intro n
  induction n with
  | zero =>
    intro x hx
    simpa using hx
  | succ n ih =>
    intro x hx c hc
    rw [pow_succ']
    change (0 ≤ (intersection (push ((push ^ n) x)) c).re ∧
      (intersection (push ((push ^ n) x)) c).im = 0)
    rw [adjoint]
    exact ih x hx (pull c) (pull_effective hc)

lemma nef_closure_effective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (intersection : E ≃L[ℂ] (E →L[ℂ] ℂ)) (effective : Set E) {x : E}
    (hx : OMA.S_mo_402062.Nef intersection.toContinuousLinearMap effective x) :
    ∀ y ∈ closure effective, 0 ≤ (intersection x y).re ∧ (intersection x y).im = 0 := by
  have hclosed : IsClosed {y : E | 0 ≤ (intersection x y).re ∧ (intersection x y).im = 0} := by
    have hc1 : Continuous (fun y : E => (intersection x y).re) :=
      Complex.continuous_re.comp (intersection x).continuous
    have hc2 : Continuous (fun y : E => (intersection x y).im) :=
      Complex.continuous_im.comp (intersection x).continuous
    exact (isClosed_Ici.preimage hc1).inter (isClosed_singleton.preimage hc2)
  exact hclosed.closure_subset_iff.mpr (fun y hy => hx y hy)

lemma tendsto_norm_pow_one_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Nontrivial E] [CompleteSpace E] (push : E →L[ℂ] E) :
    Tendsto (fun n : ℕ => ‖push ^ n‖ ^ (1 / (n : ℝ))) atTop
      (𝓝 (spectralRadius ℂ push).toReal) := by
  have h1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius push
  have h2 : spectralRadius ℂ push ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm push)
  refine ((ENNReal.tendsto_toReal h2).comp h1).congr fun n => ?_
  simp [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

end OMA.Mo402062Helper

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_402062.main := by
  intro E ι _ _ _ _ _ basis intersection effective push pull D
    symmetric adjoint pull_effective nef_in_closure ample_nef ample_perturbations
  have h_nonneg : ∀ n : ℕ, 0 ≤ (intersection D ((push ^ n) D)).re := by
    intro n
    have hD_cl : D ∈ closure effective := nef_in_closure ample_nef
    have hpD_nef := OMA.Mo402062Helper.nef_pow_push intersection effective push pull
      adjoint pull_effective n D ample_nef
    have hpair := OMA.Mo402062Helper.nef_closure_effective intersection effective hpD_nef D hD_cl
    rw [symmetric] at hpair
    exact hpair.1
  have h_basis_bound : ∀ n : ℕ, ∀ i j : ι,
      ‖intersection ((push ^ n) (basis i)) (basis j)‖ ≤ (intersection D ((push ^ n) D)).re := by
    intro n i j
    have hD_cl : D ∈ closure effective := nef_in_closure ample_nef
    have hDp_cl : D + basis j ∈ closure effective := nef_in_closure (ample_perturbations j).1
    have hDm_cl : D - basis j ∈ closure effective := nef_in_closure (ample_perturbations j).2
    have hpD := OMA.Mo402062Helper.nef_pow_push intersection effective push pull
      adjoint pull_effective n D ample_nef
    have hpDp := OMA.Mo402062Helper.nef_pow_push intersection effective push pull
      adjoint pull_effective n (D + basis i) (ample_perturbations i).1
    have hpDm := OMA.Mo402062Helper.nef_pow_push intersection effective push pull
      adjoint pull_effective n (D - basis i) (ample_perturbations i).2
    have h1 := OMA.Mo402062Helper.nef_closure_effective intersection effective hpDp (D + basis j) hDp_cl
    have h2 := OMA.Mo402062Helper.nef_closure_effective intersection effective hpDm (D - basis j) hDm_cl
    have h3 := OMA.Mo402062Helper.nef_closure_effective intersection effective hpDp (D - basis j) hDm_cl
    have h4 := OMA.Mo402062Helper.nef_closure_effective intersection effective hpDm (D + basis j) hDp_cl
    have h5 := OMA.Mo402062Helper.nef_closure_effective intersection effective hpDp D hD_cl
    have h6 := OMA.Mo402062Helper.nef_closure_effective intersection effective hpD (D + basis j) hDp_cl
    have h7 := OMA.Mo402062Helper.nef_closure_effective intersection effective hpD D hD_cl
    have him : (intersection ((push ^ n) (basis i)) (basis j)).im = 0 := by
      have hid : intersection ((push ^ n) (basis i)) (basis j) =
          intersection ((push ^ n) (D + basis i)) (D + basis j) -
          intersection ((push ^ n) (D + basis i)) D -
          intersection ((push ^ n) D) (D + basis j) +
          intersection ((push ^ n) D) D := by
        simp only [map_add, add_apply]
        ring
      rw [hid]
      simp only [Complex.add_im, Complex.sub_im, h1.2, h5.2, h6.2, h7.2]
      ring
    have hnorm_eq : ‖intersection ((push ^ n) (basis i)) (basis j)‖ =
        |(intersection ((push ^ n) (basis i)) (basis j)).re| := by
      have hz : intersection ((push ^ n) (basis i)) (basis j) =
          ((intersection ((push ^ n) (basis i)) (basis j)).re : ℂ) :=
        Complex.ext rfl him
      conv_lhs => rw [hz, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm_eq, abs_le]
    have h1_re := h1.1
    have h2_re := h2.1
    have h3_re := h3.1
    have h4_re := h4.1
    simp only [map_add, map_sub, add_apply, sub_apply,
      Complex.add_re, Complex.sub_re] at h1_re h2_re h3_re h4_re
    have hsym : (intersection ((push ^ n) D) D).re = (intersection D ((push ^ n) D)).re := by
      rw [symmetric]
    constructor <;> linarith
  have : FiniteDimensional ℂ E := Module.Finite.of_basis basis
  let φ : E ≃L[ℂ] (ι → ℂ) := basis.equivFun.toContinuousLinearEquiv
  let M : ℝ := ‖(φ : E →L[ℂ] (ι → ℂ))‖
  have hM_pos : 0 < M := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun hzero => ?_)
    rw [norm_eq_zero] at hzero
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hfx : φ x = 0 := by
      have := ContinuousLinearMap.ext_iff.mp hzero x
      simpa using this
    exact hx (φ.injective (by simpa using hfx))
  have hcard_pos : (0 : ℝ) < Fintype.card ι := by
    rw [Nat.cast_pos, Fintype.card_pos_iff]
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have : IsEmpty ι := hempty
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    have hzero : x = 0 := by
      rw [← basis.sum_equivFun x]
      simp
    exact hx hzero
  let C_low : ℝ := ((Fintype.card ι : ℝ) * M) ^ 2 * ‖intersection.symm.toContinuousLinearMap‖
  have hIsym_pos : 0 < ‖intersection.symm.toContinuousLinearMap‖ := by
    refine lt_of_le_of_ne (norm_nonneg intersection.symm.toContinuousLinearMap) (Ne.symm fun hzero => ?_)
    obtain ⟨f, hf⟩ := exists_ne (0 : E →L[ℂ] ℂ)
    have hle : ‖intersection.symm f‖ ≤ 0 := by
      simpa [hzero] using intersection.symm.toContinuousLinearMap.le_opNorm f
    exact hf (intersection.symm.injective (by simpa using norm_le_zero_iff.mp hle))
  have hC_low_pos : 0 < C_low := by positivity
  have h_lower : ∀ n : ℕ, ‖push ^ n‖ ≤ C_low * (intersection D ((push ^ n) D)).re := by
    intro n
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_low_pos.le (h_nonneg n))
    intro z
    have hz : z = ∑ i, (φ z i) • basis i := (basis.sum_equivFun z).symm
    have hφ_bound : ∀ i : ι, ‖φ z i‖ ≤ M * ‖z‖ := fun i =>
      (norm_le_pi_norm (φ z) i).trans ((φ : E →L[ℂ] (ι → ℂ)).le_opNorm z)
    have hf_bound : ∀ i : ι, ‖intersection ((push ^ n) (basis i))‖ ≤
        (Fintype.card ι : ℝ) * M * (intersection D ((push ^ n) D)).re := by
      intro i
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM_pos.le) (h_nonneg n))
      intro w
      have hw : w = ∑ j, (φ w j) • basis j := (basis.sum_equivFun w).symm
      calc ‖intersection ((push ^ n) (basis i)) w‖
          = ‖∑ j, (φ w j) * intersection ((push ^ n) (basis i)) (basis j)‖ := by
            conv_lhs => rw [hw, map_sum]
            simp [smul_eq_mul]
        _ ≤ ∑ j, ‖φ w j‖ * ‖intersection ((push ^ n) (basis i)) (basis j)‖ := by
            refine (norm_sum_le Finset.univ _).trans_eq ?_
            simp
        _ ≤ ∑ j : ι, (M * ‖w‖) * (intersection D ((push ^ n) D)).re := by
            apply Finset.sum_le_sum
            intro j _
            exact mul_le_mul ((norm_le_pi_norm (φ w) j).trans ((φ : E →L[ℂ] (ι → ℂ)).le_opNorm w))
              (h_basis_bound n i j) (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg _))
        _ = (Fintype.card ι : ℝ) * M * (intersection D ((push ^ n) D)).re * ‖w‖ := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    have hp_bound : ∀ i : ι, ‖(push ^ n) (basis i)‖ ≤
        ‖intersection.symm.toContinuousLinearMap‖ *
          ((Fintype.card ι : ℝ) * M * (intersection D ((push ^ n) D)).re) := by
      intro i
      calc ‖(push ^ n) (basis i)‖
          = ‖intersection.symm (intersection ((push ^ n) (basis i)))‖ := by simp
        _ ≤ ‖intersection.symm.toContinuousLinearMap‖ * ‖intersection ((push ^ n) (basis i))‖ :=
            intersection.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ ‖intersection.symm.toContinuousLinearMap‖ *
              ((Fintype.card ι : ℝ) * M * (intersection D ((push ^ n) D)).re) :=
            mul_le_mul_of_nonneg_left (hf_bound i) hIsym_pos.le
    calc ‖(push ^ n) z‖
        = ‖∑ i, (φ z i) • (push ^ n) (basis i)‖ := by
          conv_lhs => rw [hz, map_sum]
          simp [map_smul]
      _ ≤ ∑ i, ‖φ z i‖ * ‖(push ^ n) (basis i)‖ := by
          refine (norm_sum_le Finset.univ _).trans_eq ?_
          simp [norm_smul]
      _ ≤ ∑ _i : ι, (M * ‖z‖) * (‖intersection.symm.toContinuousLinearMap‖ *
            ((Fintype.card ι : ℝ) * M * (intersection D ((push ^ n) D)).re)) := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul (hφ_bound i) (hp_bound i) (norm_nonneg _) (mul_nonneg hM_pos.le (norm_nonneg _))
      _ = C_low * (intersection D ((push ^ n) D)).re * ‖z‖ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_low]
          ring
  let c₁ : ℝ := 1 / C_low
  let c₂ : ℝ := max (‖intersection D‖ * ‖D‖) 1
  have hc₁_pos : 0 < c₁ := div_pos one_pos hC_low_pos
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h_upper : ∀ n : ℕ, (intersection D ((push ^ n) D)).re ≤ c₂ * ‖push ^ n‖ := by
    intro n
    calc (intersection D ((push ^ n) D)).re
        ≤ ‖intersection D ((push ^ n) D)‖ := Complex.re_le_norm _
      _ ≤ ‖intersection D‖ * ‖(push ^ n) D‖ := (intersection D).le_opNorm _
      _ ≤ ‖intersection D‖ * (‖push ^ n‖ * ‖D‖) :=
          mul_le_mul_of_nonneg_left ((push ^ n).le_opNorm D) (norm_nonneg _)
      _ = (‖intersection D‖ * ‖D‖) * ‖push ^ n‖ := by ring
      _ ≤ c₂ * ‖push ^ n‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have h_low_mul : ∀ n : ℕ, c₁ * ‖push ^ n‖ ≤ (intersection D ((push ^ n) D)).re := by
    intro n
    dsimp only [c₁]
    rw [one_div, inv_mul_le_iff₀ hC_low_pos]
    exact h_lower n
  have hGelfand := OMA.Mo402062Helper.tendsto_norm_pow_one_div push
  have h_const_lim : ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ => c ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    intro c hc
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 := (Real.continuousAt_const_rpow hc.ne').tendsto.comp h0
    rw [Real.rpow_zero] at h1
    exact h1
  have h_lhs : Tendsto (fun n : ℕ => c₁ ^ (1 / (n : ℝ)) * ‖push ^ n‖ ^ (1 / (n : ℝ)))
      atTop (𝓝 (1 * (spectralRadius ℂ push).toReal)) :=
    (h_const_lim c₁ hc₁_pos).mul hGelfand
  have h_rhs : Tendsto (fun n : ℕ => c₂ ^ (1 / (n : ℝ)) * ‖push ^ n‖ ^ (1 / (n : ℝ)))
      atTop (𝓝 (1 * (spectralRadius ℂ push).toReal)) :=
    (h_const_lim c₂ hc₂_pos).mul hGelfand
  rw [one_mul] at h_lhs h_rhs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lhs h_rhs ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hpow : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    calc c₁ ^ (1 / (n : ℝ)) * ‖push ^ n‖ ^ (1 / (n : ℝ))
        = (c₁ * ‖push ^ n‖) ^ (1 / (n : ℝ)) := (Real.mul_rpow hc₁_pos.le (norm_nonneg _)).symm
      _ ≤ (intersection D ((push ^ n) D)).re ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (mul_nonneg hc₁_pos.le (norm_nonneg _)) (h_low_mul n) hpow
  · filter_upwards [eventually_ge_atTop 1] with n _
    have hpow : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    calc (intersection D ((push ^ n) D)).re ^ (1 / (n : ℝ))
        ≤ (c₂ * ‖push ^ n‖) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (h_nonneg n) (h_upper n) hpow
      _ = c₂ ^ (1 / (n : ℝ)) * ‖push ^ n‖ ^ (1 / (n : ℝ)) :=
          Real.mul_rpow hc₂_pos.le (norm_nonneg _)
