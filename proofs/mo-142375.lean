import OMAStatements.S_mo_142375

open OMA.S_mo_142375
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_142375.main := by
  intro H _ _ _ A hsym
  rintro ⟨c, hc, hcoer⟩
  let K : Submodule ℝ H := A.kerᗮ
  let : CompleteSpace K := (Submodule.isClosed_orthogonal A.ker).completeSpace_coe
  let : CompleteSpace A.ker := A.isClosed_ker.completeSpace_coe
  have hKorth : Kᗮ = A.ker := Submodule.orthogonal_orthogonal _
  have hproj (f : H) : f - K.starProjection f ∈ A.ker := by
    exact Eq.mp (congrArg (fun L : Submodule ℝ H => f - K.starProjection f ∈ L) hKorth)
      (Submodule.sub_starProjection_mem_orthogonal f)
  have hA (v : H) : A v ∈ K := by
    apply (Submodule.mem_orthogonal _ _).mpr
    intro w hw
    have hw' : A w = 0 := LinearMap.mem_ker.mp hw
    rw [← hsym w v, hw', inner_zero_left]

  let T : K →L[ℝ] H := A.comp K.subtypeL
  let C : NNReal := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have hlower (x : K) : ‖x‖ ≤ (C : ℝ) * ‖T x‖ := by
    have h := (hcoer (x : H) x.property).trans (real_inner_le_norm (A x) x)
    change c * ‖x‖ ^ 2 ≤ ‖T x‖ * ‖x‖ at h
    by_cases hz : x = 0
    · simp [hz]
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hz
    change ‖x‖ ≤ c⁻¹ * ‖T x‖
    rw [← div_eq_inv_mul, le_div_iff₀ hc]
    apply (mul_le_mul_iff_right₀ hn).mp
    simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h
  have hanti : AntilipschitzWith C T := by
    apply AntilipschitzWith.of_le_mul_dist
    intro x y
    simpa only [dist_eq_norm, map_sub] using hlower (x - y)

  have hrange : T.range = A.range := by
    ext f
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(x : H), rfl⟩
    · rintro ⟨v, rfl⟩
      refine ⟨K.orthogonalProjectionOnto v, ?_⟩
      change A (K.starProjection v) = A v
      have hp := LinearMap.mem_ker.mp (hproj v)
      change A (v - K.starProjection v) = 0 at hp
      rw [map_sub, sub_eq_zero] at hp
      exact hp.symm
  have hclosed : IsClosed (A.range : Set H) := by
    rw [← hrange]
    exact (hanti.isClosedEmbedding T.uniformContinuous).isClosed_range
  have horth : A.rangeᗮ = A.ker := by
    ext f
    constructor
    · intro hf
      have hz := (Submodule.mem_orthogonal _ _).mp hf (A (A f)) ⟨A f, rfl⟩
      rw [hsym] at hz
      exact LinearMap.mem_ker.mpr (inner_self_eq_zero.mp hz)
    · intro hf
      apply (Submodule.mem_orthogonal _ _).mpr
      rintro _ ⟨v, rfl⟩
      change ⟪A v, f⟫ = 0
      have hz : A f = 0 := LinearMap.mem_ker.mp hf
      rw [hsym, hz, inner_zero_right]
  have hrangeK : A.range = K := by
    change A.range = A.kerᗮ
    rw [← horth, Submodule.orthogonal_orthogonal_eq_closure,
      hclosed.submodule_topologicalClosure_eq]

  let S : K →L[ℝ] K := T.codRestrict K (fun x => hA x)
  have hSinj : Function.Injective S := by
    intro x y h
    apply hanti.injective
    exact congrArg Subtype.val h
  have hSsurj : Function.Surjective S := by
    intro y
    have hy : (y : H) ∈ T.range := by
      rw [hrange, hrangeK]
      exact y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let E : K ≃L[ℝ] K := ContinuousLinearEquiv.ofBijective S
    (LinearMap.ker_eq_bot.mpr hSinj) (LinearMap.range_eq_top.mpr hSsurj)
  have hE (x : K) : E x = S x := rfl
  let B : H →L[ℝ] H :=
    K.subtypeL.comp (E.symm.toContinuousLinearMap.comp K.orthogonalProjectionOnto)
  have hBK (f : H) : B f ∈ K := (E.symm (K.orthogonalProjectionOnto f)).property
  have hAB (f : H) : A (B f) = K.starProjection f := by
    change ((S (E.symm (K.orthogonalProjectionOnto f)) : K) : H) =
      (K.orthogonalProjectionOnto f : H)
    rw [← hE, E.apply_symm_apply]
  have hres (f : H) : f - A (B f) ∈ A.ker := by
    rw [hAB]
    exact hproj f
  have hzero {x : H} (hx : x ∈ K) (hk : x ∈ A.ker) : x = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hx x hk)
  have hform (f : H) : ⟪B f, f⟫ = ⟪A (B f), B f⟫ := by
    have hz := (Submodule.mem_orthogonal' _ _).mp (hBK f) _ (hres f)
    rw [inner_sub_right, sub_eq_zero] at hz
    exact hz.trans (real_inner_comm _ _)
  have hbound (f : H) : c * ‖B f‖ ^ 2 ≤ ⟪B f, f⟫ := by
    rw [hform]
    exact hcoer _ (hBK f)

  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨hBK f, fun v => ?_⟩
    have hz : A (f - A (B f)) = 0 := LinearMap.mem_ker.mp (hres f)
    rw [hsym, hz, inner_zero_right]
  · intro B' hB'
    funext f
    have hr : f - A (B' f) ∈ A.ker := by
      rw [← horth]
      exact (Submodule.mem_orthogonal _ _).mpr (by rintro _ ⟨v, rfl⟩; exact (hB' f).2 v)
    have hd : A (B' f) - A (B f) ∈ A.ker := by
      convert A.ker.sub_mem (hres f) hr using 1
      abel
    have he := hzero (K.sub_mem (hA (B' f)) (hA (B f))) hd
    exact congrArg Subtype.val
      (hanti.injective (show T ⟨B' f, (hB' f).1⟩ = T ⟨B f, hBK f⟩ from sub_eq_zero.mp he))
  · intro f
    exact (mul_nonneg hc.le (sq_nonneg _)).trans (hbound f)
  · let M := ‖A‖ + 1
    have hM : 0 < M := by dsimp [M]; positivity
    refine ⟨c / M ^ 2, div_pos hc (pow_pos hM _), ?_⟩
    intro f hf
    have hfK : f ∈ K := hrangeK ▸ hf
    have hfAB : A (B f) = f := by
      rw [hAB]
      exact Submodule.starProjection_eq_self_iff.mpr hfK
    have hn : ‖f‖ ≤ M * ‖B f‖ := by
      calc
        ‖f‖ = ‖A (B f)‖ := congrArg (fun x : H => ‖x‖) hfAB.symm
        _ ≤ ‖A‖ * ‖B f‖ := A.le_opNorm _
        _ ≤ M * ‖B f‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          dsimp [M]
          linarith
    have hs : ‖f‖ ^ 2 ≤ M ^ 2 * ‖B f‖ ^ 2 := by
      rw [← mul_pow]
      gcongr
    calc
      c / M ^ 2 * ‖f‖ ^ 2 ≤ c / M ^ 2 * (M ^ 2 * ‖B f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hs (div_nonneg hc.le (sq_nonneg _))
      _ = c * ‖B f‖ ^ 2 := by field_simp [ne_of_gt hM]
      _ ≤ ⟪B f, f⟫ := hbound f
