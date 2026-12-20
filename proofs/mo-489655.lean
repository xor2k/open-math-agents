import OMAStatements.S_mo_489655

open OMA.S_mo_489655

namespace OMA.Helper489655

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fd_horiz (Γ : E → E →L[ℝ] E →L[ℝ] E) (X : E → E) (x v a b : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hX : DifferentiableAt ℝ X x) :
    fderiv ℝ (horizLift Γ X) (x, v) (a, b) =
      (fderiv ℝ X x a, -(fderiv ℝ Γ x a (X x) v + Γ x (fderiv ℝ X x a) v + Γ x (X x) b)) := by
  have hf : HasFDerivAt (fun p : E × E => p.1) (ContinuousLinearMap.fst ℝ E E) (x, v) :=
    hasFDerivAt_fst
  have hΓ' : HasFDerivAt Γ (fderiv ℝ Γ x) x := hΓ.hasFDerivAt
  have hX' : HasFDerivAt X (fderiv ℝ X x) x := hX.hasFDerivAt
  have h1 := HasFDerivAt.comp (g := Γ) (g' := fderiv ℝ Γ x) (f := fun p : E × E => p.1)
    (x, v) hΓ' hf
  have h2 := HasFDerivAt.comp (g := X) (g' := fderiv ℝ X x) (f := fun p : E × E => p.1)
    (x, v) hX' hf
  have h3 := ((h1.clm_apply h2).clm_apply hasFDerivAt_snd).neg
  have h4 := h2.prodMk h3
  have h5 : HasFDerivAt (horizLift Γ X) _ (x, v) := h4
  rw [h5.fderiv]
  ext
  · simp
  · simp; abel

lemma fd_vert (Y : E → E) (x v a b : E) (hY : DifferentiableAt ℝ Y x) :
    fderiv ℝ (vertLift Y) (x, v) (a, b) = (0, fderiv ℝ Y x a) := by
  have hf : HasFDerivAt (fun p : E × E => p.1) (ContinuousLinearMap.fst ℝ E E) (x, v) :=
    hasFDerivAt_fst
  have hY' : HasFDerivAt Y (fderiv ℝ Y x) x := hY.hasFDerivAt
  have h2 := HasFDerivAt.comp (g := Y) (g' := fderiv ℝ Y x) (f := fun p : E × E => p.1)
    (x, v) hY' hf
  have h4 := (hasFDerivAt_const (0 : E) (x, v)).prodMk h2
  have h5 : HasFDerivAt (vertLift Y) _ (x, v) := h4
  rw [h5.fderiv]
  simp

lemma fd_cov (Γ : E → E →L[ℝ] E →L[ℝ] E) (Y Z : E → E) (x a : E)
    (hΓ : DifferentiableAt ℝ Γ x) (hY : DifferentiableAt ℝ Y x)
    (hZ : DifferentiableAt ℝ Z x) (hZ1 : DifferentiableAt ℝ (fderiv ℝ Z) x) :
    fderiv ℝ (covDeriv Γ Y Z) x a =
      fderiv ℝ (fderiv ℝ Z) x a (Y x) + fderiv ℝ Z x (fderiv ℝ Y x a) +
      (fderiv ℝ Γ x a (Y x) (Z x) + Γ x (fderiv ℝ Y x a) (Z x) + Γ x (Y x) (fderiv ℝ Z x a)) := by
  have h := (hZ1.hasFDerivAt.clm_apply hY.hasFDerivAt).add
    ((hΓ.hasFDerivAt.clm_apply hY.hasFDerivAt).clm_apply hZ.hasFDerivAt)
  have h5 : HasFDerivAt (covDeriv Γ Y Z) _ x := h
  rw [h5.fderiv]
  simp; abel

end OMA.Helper489655

open OMA.Helper489655 in
theorem OMA.solution : type_of% @OMA.S_mo_489655.main := by
  refine ⟨fun E _ _ => ?_, fun E _ _ Γ X p W => ?_, fun E _ _ Γ γ hγ hsym => ?_,
    fun E _ _ Γ X Y Z x v hΓ hX hY hZ hv => ?_⟩
  · have hJ : ∀ z : E × E, almostTangentJ E z = (0, z.1) := fun z => by simp [almostTangentJ]
    have hV : ∀ z : E × E, z ∈ verticalSubspace E ↔ z.1 = 0 := fun z => by
      simp [verticalSubspace, tauPush]
    have g : ∀ K'' : E × E →ₗ[ℝ] E,
        K''.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) →
        ∀ u, K'' (0, u) = u := by
      intro K'' h u
      have := LinearMap.congr_fun h (u, 0)
      simpa [hJ, tauPush] using this
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun z => ?_
      simp [hJ]
    · ext z
      simp only [LinearMap.mem_range, hV]
      constructor
      · rintro ⟨y, rfl⟩
        simp [hJ]
      · intro h
        exact ⟨(z.2, 0), by ext <;> simp [hJ, h]⟩
    · ext z
      simp [hV, hJ, LinearMap.mem_ker]
    · intro K hK
      constructor
      · rw [Submodule.disjoint_def]
        rintro ⟨a, b⟩ h1 h2
        rw [hV] at h2
        simp only at h2
        subst h2
        rw [LinearMap.mem_ker, g K hK] at h1
        simp [h1]
      · rw [Submodule.codisjoint_iff_exists_add_eq]
        intro z
        refine ⟨z - (0, K z), (0, K z), ?_, ?_, by abel⟩
        · rw [LinearMap.mem_ker, map_sub, g K hK, sub_self]
        · rw [hV]
    · intro H hc
      set e := Submodule.prodEquivOfIsCompl H (verticalSubspace E) hc
      let K : E × E →ₗ[ℝ] E := (LinearMap.snd ℝ E E).comp ((verticalSubspace E).subtype.comp
        ((LinearMap.snd ℝ H (verticalSubspace E)).comp e.symm.toLinearMap))
      have hKJ : K.comp (almostTangentJ E : E × E →ₗ[ℝ] E × E) = (tauPush E : E × E →ₗ[ℝ] E) := by
        refine LinearMap.ext fun z => ?_
        have hm : ((0 : E), z.1) ∈ verticalSubspace E := by rw [hV]
        have := Submodule.prodEquivOfIsCompl_symm_apply_right H (verticalSubspace E) hc ⟨_, hm⟩
        simp only [K, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hJ]
        simp only [e]
        rw [show (((0 : E), z.1) : E × E) = ((⟨_, hm⟩ : verticalSubspace E) : E × E) from rfl]
        rw [LinearEquiv.coe_toLinearMap, this]
        simp [tauPush]
      have hker : LinearMap.ker K = H := by
        ext z
        rw [LinearMap.mem_ker, ← Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero H _ hc]
        show (((e.symm z).2 : E × E)).2 = 0 ↔ _
        constructor
        · intro h
          apply Subtype.ext
          exact Prod.ext ((hV _).mp (e.symm z).2.2) h
        · intro h
          rw [h]
          rfl
      refine ⟨K, ⟨hKJ, hker⟩, ?_⟩
      rintro K' ⟨h1, h2⟩
      refine LinearMap.ext fun z => ?_
      have hz : z - (0, K z) ∈ LinearMap.ker K' := by
        rw [h2, ← hker, LinearMap.mem_ker, map_sub, g K hKJ, sub_self]
      rw [LinearMap.mem_ker, map_sub, g K' h1, sub_eq_zero] at hz
      exact hz
  · obtain ⟨x, w⟩ := p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun z => ?_
      simp [dombrowskiK, almostTangentJ, tauPush]
    · simp [vertLift, tauPush]
    · simp [vertLift, dombrowskiK]
    · simp [horizLift, tauPush]
    · simp [horizLift, dombrowskiK]
    · obtain ⟨a, b⟩ := W
      simp [horizLift, vertLift, dombrowskiK, tauPush]
  · have hd : DifferentiableAt ℝ (fderiv ℝ γ) (0, 0) :=
      (hγ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsy := hγ.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)
    have hS : HasFDerivAt (partialS γ) _ (0, 0) :=
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((1, 0) : ℝ × ℝ) (0, 0))
    have hT : HasFDerivAt (partialT γ) _ (0, 0) :=
      hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0, 1) : ℝ × ℝ) (0, 0))
    rw [hS.fderiv, hT.fderiv]
    simp [dombrowskiK, hsy, hsym (partialT γ (0, 0))]
  · subst hv
    have hZd : DifferentiableAt ℝ Z x := hZ.differentiableAt (by norm_num)
    have hZ1 : DifferentiableAt ℝ (fderiv ℝ Z) x :=
      (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hsy := hZ.isSymmSndFDerivAt (by simp) (X x) (Y x)
    have hbr : lieBracket (horizLift Γ X) (horizLift Γ Y) (x, Z x) =
        (lieBracket X Y x, fderiv ℝ Γ x (Y x) (X x) (Z x) - fderiv ℝ Γ x (X x) (Y x) (Z x) -
          Γ x (lieBracket X Y x) (Z x) + Γ x (Y x) (Γ x (X x) (Z x)) -
          Γ x (X x) (Γ x (Y x) (Z x))) := by
      rw [lieBracket, show horizLift Γ X (x, Z x) = (X x, -Γ x (X x) (Z x)) from rfl,
        show horizLift Γ Y (x, Z x) = (Y x, -Γ x (Y x) (Z x)) from rfl,
        fd_horiz Γ Y x _ _ _ hΓ hY, fd_horiz Γ X x _ _ _ hΓ hX]
      ext
      · simp [lieBracket]
      · simp [lieBracket]; abel
    have hc : ∀ A B : E → E, covDeriv Γ A B x = fderiv ℝ B x (A x) + Γ x (A x) (B x) :=
      fun _ _ => rfl
    have hR : riemannCurv Γ X Y Z x = fderiv ℝ Γ x (X x) (Y x) (Z x) -
        fderiv ℝ Γ x (Y x) (X x) (Z x) + Γ x (X x) (Γ x (Y x) (Z x)) -
        Γ x (Y x) (Γ x (X x) (Z x)) := by
      simp only [riemannCurv, hc]
      rw [fd_cov Γ Y Z x (X x) hΓ hY hZd hZ1, fd_cov Γ X Z x (Y x) hΓ hX hZd hZ1, hsy]
      simp [lieBracket]
      abel
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [lieBracket, show vertLift X (x, Z x) = (0, X x) from rfl,
        show vertLift Y (x, Z x) = (0, Y x) from rfl, fd_vert Y x _ _ _ hY, fd_vert X x _ _ _ hX]
      simp
    · rw [hbr]; simp [tauPush]
    · rw [lieBracket, show horizLift Γ X (x, Z x) = (X x, -Γ x (X x) (Z x)) from rfl,
        show vertLift Y (x, Z x) = (0, Y x) from rfl, fd_vert Y x _ _ _ hY,
        fd_horiz Γ X x _ _ _ hΓ hX]
      ext <;> simp [vertLift, covDeriv]
    · rw [hbr, hR]; simp [dombrowskiK]; abel
    · rw [hbr, show vertLift (riemannCurv Γ X Y Z) (x, Z x) = (0, riemannCurv Γ X Y Z x) from rfl,
        hR]
      ext <;> simp [horizLift]; abel
