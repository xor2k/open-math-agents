import OMAStatements.S_mo_138807

open OMA.S_mo_138807
open scoped RealInnerProductSpace

namespace P138807
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma gram_pos (u v : F) (h : LinearIndependent ℝ ![u, v]) :
    0 < ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 := by
  have h' := (LinearIndependent.pair_iff.1 h)
  have hu : u ≠ 0 := by
    intro hu
    have := (h' 1 0 (by simp [hu])).1
    exact one_ne_zero this
  have huu : 0 < ⟪u, u⟫ := real_inner_self_pos.2 hu
  have hw : ⟪u, u⟫ • v - ⟪u, v⟫ • u ≠ 0 := by
    intro h0
    have := (h' (-⟪u, v⟫) ⟪u, u⟫ (by rw [neg_smul, neg_add_eq_sub]; exact h0)).2
    exact huu.ne' this
  have h2 := real_inner_self_pos.2 hw
  have e : ⟪⟪u, u⟫ • v - ⟪u, v⟫ • u, ⟪u, u⟫ • v - ⟪u, v⟫ • u⟫
      = ⟪u, u⟫ * (⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2) := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u v]
    ring
  rw [e] at h2
  exact pos_of_mul_pos_right h2 huu.le

lemma gram_g (f : F → ℝ) (x u v : F) :
    ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ ^ 2 ≤ g f x u u * g f x v v - g f x u v ^ 2 := by
  set α := fderiv ℝ f x u with hα
  set β := fderiv ℝ f x v with hβ
  have h := real_inner_self_nonneg (x := β • u - α • v)
  have e : ⟪β • u - α • v, β • u - α • v⟫
      = β ^ 2 * ⟪u, u⟫ - 2 * α * β * ⟪u, v⟫ + α ^ 2 * ⟪v, v⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm u v]
    ring
  rw [e] at h
  simp only [g, ← hα, ← hβ]
  nlinarith [h]

lemma K_pos (f : F → ℝ) (hf : ContDiff ℝ 2 f) (hp : ∀ x u : F, u ≠ 0 → 0 < hess f x u u)
    (x u v : F) (h : LinearIndependent ℝ ![u, v]) : 0 < K f x u v := by
  have h' := (LinearIndependent.pair_iff.1 h)
  have hu : u ≠ 0 := by
    intro hu
    exact one_ne_zero (h' 1 0 (by simp [hu])).1
  have huu := hp x u hu
  have hsym : hess f x u v = hess f x v u :=
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq u v
  have hw : hess f x u u • v - hess f x u v • u ≠ 0 := by
    intro h0
    have := (h' (-hess f x u v) (hess f x u u) (by rw [neg_smul, neg_add_eq_sub]; exact h0)).2
    exact huu.ne' this
  have h2 := hp x _ hw
  have e : hess f x (hess f x u u • v - hess f x u v • u)
        (hess f x u u • v - hess f x u v • u)
      = hess f x u u * (hess f x u u * hess f x v v - hess f x u v ^ 2) := by
    have expand : ∀ (a b : ℝ), hess f x (a • v - b • u) (a • v - b • u)
        = a * a * hess f x v v - a * b * hess f x v u - b * a * hess f x u v
          + b * b * hess f x u u := by
      intro a b
      simp only [hess, map_sub, map_smul, ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    rw [expand, ← hsym]
    ring
  rw [e] at h2
  have num := pos_of_mul_pos_right h2 huu.le
  have den := (gram_pos u v h).trans_le (gram_g f x u v)
  exact div_pos num (mul_pos (by positivity) den)

lemma fd (a : ℝ) (x : F) :
    HasFDerivAt (paraboloid a : F → ℝ) (a • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (a / 2)
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp
  ring

lemma fd1 (a : ℝ) : fderiv ℝ (paraboloid a : F → ℝ) = ⇑(a • innerSL ℝ (E := F)) := by
  funext x
  rw [(fd a x).fderiv]
  rfl

lemma hess_p (a : ℝ) (x u v : F) : hess (paraboloid a) x u v = a * ⟪u, v⟫ := by
  unfold hess
  rw [fd1, ContinuousLinearMap.fderiv]
  rfl

lemma K_le (a : ℝ) (x u v : F) (h : LinearIndependent ℝ ![u, v]) :
    K (paraboloid a) x u v ≤ a ^ 2 := by
  have G := gram_pos u v h
  have le := gram_g (paraboloid a : F → ℝ) x u v
  have den : 0 < (1 + ‖fderiv ℝ (paraboloid a : F → ℝ) x‖ ^ 2) *
      (g (paraboloid a) x u u * g (paraboloid a) x v v - g (paraboloid a) x u v ^ 2) :=
    mul_pos (by positivity) (G.trans_le le)
  unfold K
  rw [div_le_iff₀ den, hess_p, hess_p, hess_p]
  have h1 : (1 : ℝ) ≤ 1 + ‖fderiv ℝ (paraboloid a : F → ℝ) x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖fderiv ℝ (paraboloid a : F → ℝ) x‖]
  have h2 := mul_le_mul h1 le G.le (by positivity)
  rw [one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg a)
  nlinarith [h3]

lemma K_zero (a : ℝ) (u v : F) (h : LinearIndependent ℝ ![u, v]) :
    K (paraboloid a) 0 u v = a ^ 2 := by
  have G := gram_pos u v h
  have z : fderiv ℝ (paraboloid a : F → ℝ) 0 = 0 := by
    rw [fd1]; exact map_zero _
  unfold K g
  rw [hess_p, hess_p, hess_p, z]
  simp only [ContinuousLinearMap.zero_apply, mul_zero, add_zero, norm_zero]
  rw [div_eq_iff (by simpa using G.ne')]
  ring

end P138807

open P138807 in
theorem OMA.solution : type_of% @OMA.S_mo_138807.main := by
  intro F _ _ _
  refine ⟨fun f hf hp => ⟨K_pos f hf hp, fun x u => ?_, ?_⟩, fun ⟨u, v, huv⟩ => ?_⟩
  · unfold g
    rw [real_inner_self_eq_norm_sq]
    nlinarith [mul_self_nonneg (fderiv ℝ f x u)]
  · exact (isClosed_eq continuous_snd (hf.continuous.comp continuous_fst)).isComplete
  · have great : ∀ a : ℝ, IsGreatest (curvatures (paraboloid a : F → ℝ)) (a ^ 2) := by
      intro a
      refine ⟨⟨0, u, v, huv, K_zero a u v huv⟩, ?_⟩
      rintro k ⟨x, u', v', h', rfl⟩
      exact K_le a x u' v' h'
    refine ⟨fun a ha => ⟨fun x w hw => ?_, great a⟩, fun a b ha hb hab => ?_⟩
    · rw [hess_p]
      exact mul_pos ha (real_inner_self_pos.2 hw)
    · have h1 := great a
      rw [hab] at h1
      have h2 := h1.unique (great b)
      exact (sq_eq_sq₀ ha.le hb.le).1 h2
