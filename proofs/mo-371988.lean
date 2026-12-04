import OMAStatements.S_mo_371988

open OMA.S_mo_371988

theorem OMA.solution : type_of% @OMA.S_mo_371988.main := by
  intro m n f hf A b
  let g : (Fin m → ℝ) → (Fin n → ℝ) := fun x => A x + b
  let T : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Fin m → ℝ) (Fin n → ℝ) ℝ).flip A
  have hgc : ContDiff ℝ 2 g := A.contDiff.add contDiff_const
  have hg (x : Fin m → ℝ) : HasFDerivAt g A x :=
    A.hasFDerivAt.add_const b
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfirst : fderiv ℝ (fun x => f (g x)) =
      fun x => T (fderiv ℝ f (g x)) := by
    funext x
    exact (((hd (g x)).hasFDerivAt).comp x (hg x)).fderiv
  refine ⟨hf.comp hgc, ?_⟩
  intro x v w
  change fderiv ℝ (fderiv ℝ (fun y => f (g y))) x v w =
    fderiv ℝ (fderiv ℝ f) (g x) (A v) (A w)
  rw [hfirst]
  change fderiv ℝ (T ∘ fderiv ℝ f ∘ g) x v w =
    fderiv ℝ (fderiv ℝ f) (g x) (A v) (A w)
  rw [(T.hasFDerivAt.comp x (((hdf (g x)).hasFDerivAt).comp x (hg x))).fderiv]
  rfl
