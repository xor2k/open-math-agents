import OMAStatements.S_mo_477683

open OMA.S_mo_477683
open scoped RealInnerProductSpace

namespace Sol_mo_477683

variable {k n : ℕ}

theorem exists_normal (f : J k n) (h : k < n) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ∀ x, ⟪f.1 x, v⟫ = 0 := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range f.1.toLinearMap
  have hV : Vᗮ ≠ ⊥ := by
    intro hb
    rw [Submodule.orthogonal_eq_bot_iff] at hb
    have h1 : Module.finrank ℝ V ≤ k := by
      simpa using LinearMap.finrank_range_le f.1.toLinearMap
    rw [hb, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 hV
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0, fun x => ?_⟩
  have : ⟪f.1 x, w⟫ = 0 := (Submodule.mem_orthogonal V w).1 hw _ ⟨x, rfl⟩
  rw [inner_smul_right, this, mul_zero]

theorem sol : type_of% @OMA.S_mo_477683.main := by
  intro k n hk hkn
  have key : ∀ f : J k n, ∃ (r : J k k) (γ : C(unitInterval, J k n)),
      γ 0 = comp f r ∧ γ 1 = f ∧ LinearMap.det r.1.toLinearMap = -1 ∧ Function.Injective γ := by
    intro f
    obtain ⟨ν, hν, horth⟩ := exists_normal f hkn
    let i0 : Fin k := ⟨0, hk⟩
    let e : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hfe : ‖f.1 e‖ = 1 := by rw [f.2, he]
    let w : ℝ → EuclideanSpace ℝ (Fin n) := fun a =>
      (Real.cos a - 1) • f.1 e + Real.sin a • ν
    let F : ℝ → (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun a =>
      f.1 + (innerSL ℝ e).smulRight (w a)
    have Fap : ∀ a x, F a x = f.1 x + ⟪e, x⟫ • w a := fun a x => rfl
    have hinner : ∀ x y, ⟪f.1 x, f.1 y⟫ = ⟪x, y⟫ := by
      intro x y
      exact (LinearIsometry.mk f.1.toLinearMap f.2).inner_map_map x y
    have Fiso : ∀ a x, ‖F a x‖ = ‖x‖ := by
      intro a x
      have h1 : ⟪f.1 x, w a⟫ = (Real.cos a - 1) * ⟪e, x⟫ := by
        simp only [w, inner_add_right, inner_smul_right, horth, hinner, mul_zero, add_zero]
        rw [real_inner_comm]
      have h2 : ‖w a‖ ^ 2 = (Real.cos a - 1) ^ 2 + Real.sin a ^ 2 := by
        simp only [w]
        rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, norm_smul, norm_smul,
          hfe, hν]
        simp [sq_abs]
      have h3 : ‖F a x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [Fap, norm_add_sq_real, inner_smul_right, h1, norm_smul, mul_pow, h2, f.2,
          Real.norm_eq_abs, sq_abs]
        have := Real.sin_sq_add_cos_sq a
        linear_combination (⟪e, x⟫) ^ 2 * this
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
    let R : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
      ContinuousLinearMap.id ℝ _ - (innerSL ℝ e).smulRight ((2 : ℝ) • e)
    have Rap : ∀ x, R x = x - ⟪e, x⟫ • ((2 : ℝ) • e) := fun x => rfl
    have Riso : ∀ x, ‖R x‖ = ‖x‖ := by
      intro x
      have h3 : ‖R x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [Rap, norm_sub_sq_real, inner_smul_right, inner_smul_right, real_inner_comm x e,
          norm_smul, norm_smul, he]
        simp [mul_pow, sq_abs]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
    have Fcont : Continuous F := by
      have : F = fun a => f.1 + ContinuousLinearMap.smulRightL ℝ _ _ (innerSL ℝ e) (w a) := rfl
      rw [this]
      have hw : Continuous w := by
        simp only [w]; fun_prop
      exact continuous_const.add ((ContinuousLinearMap.continuous _).comp hw)
    let γ : C(unitInterval, J k n) :=
      ⟨fun t => ⟨F (Real.pi * (1 - (t : ℝ))), Fiso _⟩,
        Continuous.subtype_mk (Fcont.comp (by fun_prop)) _⟩
    refine ⟨⟨R, Riso⟩, γ, ?_, ?_, ?_, ?_⟩
    · apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      change F (Real.pi * (1 - 0)) x = f.1 (R x)
      rw [Fap, Rap, map_sub, map_smul, map_smul]
      simp only [w, sub_zero, mul_one, Real.cos_pi, Real.sin_pi, zero_smul, add_zero]
      module
    · apply Subtype.ext
      apply ContinuousLinearMap.ext
      intro x
      change F (Real.pi * (1 - 1)) x = f.1 x
      rw [Fap]
      simp [w]
    · let b := EuclideanSpace.basisFun (Fin k) ℝ
      have hM : LinearMap.toMatrix b.toBasis b.toBasis R.toLinearMap
          = Matrix.diagonal (fun j => if j = i0 then (-1 : ℝ) else 1) := by
        ext a c
        rw [LinearMap.toMatrix_apply]
        simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
          ContinuousLinearMap.coe_coe]
        have hbc : b c = EuclideanSpace.single c 1 := by simp [b]
        rw [Rap, hbc]
        simp only [b, EuclideanSpace.basisFun_repr, e, EuclideanSpace.inner_single_left,
          map_one, one_mul, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        by_cases hac : a = c
        · subst hac
          by_cases ha : a = i0
          · subst ha; simp; norm_num
          · simp [ha, Ne.symm ha]
        · by_cases ha : a = i0
          · subst ha; simp [hac]
          · simp [hac, ha]
      change LinearMap.det R.toLinearMap = -1
      rw [← LinearMap.det_toMatrix b.toBasis, hM, Matrix.det_diagonal,
        Finset.prod_ite_eq' Finset.univ i0]
      simp
    · intro s t hst
      have h1 : F (Real.pi * (1 - (s : ℝ))) e = F (Real.pi * (1 - (t : ℝ))) e :=
        congrArg (fun z : J k n => z.1 e) hst
      have hc : ∀ a, ⟪f.1 e, F a e⟫ = Real.cos a := by
        intro a
        have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
        rw [Fap, hee, one_smul, inner_add_right, hinner, hee]
        simp only [w, inner_add_right, inner_smul_right, horth, hinner, hee]
        ring
      have h2 : Real.cos (Real.pi * (1 - (s : ℝ))) = Real.cos (Real.pi * (1 - (t : ℝ))) := by
        rw [← hc, ← hc, h1]
      have mem : ∀ u : unitInterval, Real.pi * (1 - (u : ℝ)) ∈ Set.Icc 0 Real.pi := by
        intro u
        have h0 := u.2.1
        have h1 := u.2.2
        have hp := Real.pi_pos
        constructor
        · exact mul_nonneg hp.le (by linarith)
        · nlinarith
      have h3 := Real.injOn_cos (mem s) (mem t) h2
      have h4 := mul_left_cancel₀ Real.pi_ne_zero h3
      exact Subtype.ext (by linarith)
  constructor
  · obtain ⟨f⟩ : Nonempty (J k n) := by
      let b := EuclideanSpace.basisFun (Fin k) ℝ
      let c := EuclideanSpace.basisFun (Fin n) ℝ
      let g := b.toBasis.constr ℝ (fun j => c (Fin.castLE hkn.le j))
      have hg : Orthonormal ℝ (g ∘ b.toBasis) := by
        have : g ∘ b.toBasis = c ∘ Fin.castLE hkn.le := by
          funext j; simp [g]
        rw [this]
        exact c.orthonormal.comp _ (Fin.castLE_injective _)
      let G := g.isometryOfOrthonormal (v := b.toBasis)
        (by rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal) hg
      exact ⟨⟨G.toContinuousLinearMap, G.norm_map⟩⟩
    obtain ⟨r, γ, _, _, _, hinj⟩ := key f
    refine ⟨fun hc => ?_⟩
    have : Countable unitInterval := hinj.countable
    have h2 : (Set.Icc (0 : ℝ) 1).Countable := Set.countable_coe_iff.1 this
    exact Cardinal.Real.Icc_countable_iff.not.2 (by norm_num) h2
  · intro f
    obtain ⟨r, γ, h0, h1, hdet, _⟩ := key f
    have hid : ∀ x : EuclideanSpace ℝ (Fin k),
        ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)) x‖ = ‖x‖ := fun x => rfl
    let i : J k k := ⟨ContinuousLinearMap.id ℝ _, hid⟩
    have hci : comp f i = f := Subtype.ext (ContinuousLinearMap.comp_id _)
    refine ⟨⟨(i, ContinuousMap.const _ f), hci.symm, rfl⟩, ⟨(r, γ), h0, h1⟩, ?_⟩
    rintro ⟨P⟩
    let d : unitInterval → ℝ := fun t => LinearMap.det (P t).1.1.1.toLinearMap
    have dcont : Continuous d := by
      have h1 : Continuous fun t => (P t).1.1.1 :=
        continuous_subtype_val.comp (continuous_fst.comp
          (continuous_subtype_val.comp P.continuous))
      exact ContinuousLinearMap.continuous_det.comp h1
    have d0 : d 0 = 1 := by
      simp only [d, P.source]
      exact LinearMap.det_id
    have d1 : d 1 = -1 := by
      simp only [d, P.target]
      exact hdet
    have h0mem : (0 : ℝ) ∈ Set.Icc (d 1) (d 0) := by rw [d0, d1]; constructor <;> norm_num
    obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 dcont h0mem
    have hinj : LinearMap.ker (P t).1.1.1.toLinearMap = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      have := (P t).1.1.2 x
      rw [show (P t).1.1.1 x = 0 from hx, norm_zero] at this
      exact norm_eq_zero.1 this.symm
    have hu := (LinearMap.isUnit_iff_ker_eq_bot _).2 hinj
    exact (LinearMap.isUnit_det _ hu).ne_zero ht

end Sol_mo_477683

theorem OMA.solution : type_of% @OMA.S_mo_477683.main := by
  exact Sol_mo_477683.sol
