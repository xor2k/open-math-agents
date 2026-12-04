import OMAStatements.S_mo_366534

open OMA.S_mo_366534
open scoped ContDiff

section

variable {A B C : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

lemma omaSmoothFderiv {f : A → B} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) := by
  exact h.fderiv_right (by simp)

lemma omaSmoothApply {f : A → B →L[ℝ] C} {v : A → B}
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => f x (v x)) := by
  fun_prop

lemma omaCompDeriv {f : A → B} {u : ℝ → A} {u' : A} {x : ℝ}
    (hf : DifferentiableAt ℝ f (u x)) (hu : HasDerivAt u u' x) :
    HasDerivAt (fun z => f (u z)) (fderiv ℝ f (u x) u') x := by
  exact hf.hasFDerivAt.comp_hasDerivAt x hu

lemma omaApplyDeriv {f : ℝ → B →L[ℝ] C} {v : ℝ → B}
    {f' : B →L[ℝ] C} {v' : B} {x : ℝ}
    (hf : HasDerivAt f f' x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun z => f z (v z)) (f' (v x) + f x v') x := by
  exact hf.clm_apply hv

lemma omaSliceR (s r t : ℝ) :
    HasDerivAt (fun x : ℝ => (s, x, t)) (0, 1, 0) r := by
  exact (hasDerivAt_const r s).prodMk ((hasDerivAt_id r).prodMk (hasDerivAt_const r t))

lemma omaSliceT (s r t : ℝ) :
    HasDerivAt (fun x : ℝ => (s, r, x)) (0, 0, 1) t := by
  exact (hasDerivAt_const t s).prodMk ((hasDerivAt_const t r).prodMk (hasDerivAt_id t))

lemma omaSlicePair (s r : ℝ) :
    HasDerivAt (fun x : ℝ => (s, x)) (0, 1) r := by
  exact (hasDerivAt_const r s).prodMk (hasDerivAt_id r)

lemma omaSmoothHasDeriv {f : ℝ → B} (h : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x :=
  (h.differentiable (by simp) x).hasDerivAt

end

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_366534.main := by
  intro E _ _ _ a g ha hg t
  let p : ℝ → E := fun s => g (s, 0, t)
  let Y : ℝ → E := fun s => deriv (fun r : ℝ => g (s, r, t)) 0
  let V : ℝ → ℝ → E := fun s r => deriv (fun u : ℝ => g (s, r, u)) t
  let W : ℝ → E := fun s => deriv (V s) 0
  have hp : ContDiff ℝ ∞ p := by
    dsimp [p]
    fun_prop
  have hga := omaSmoothFderiv hg
  have haa := omaSmoothFderiv ha
  have hy (s : ℝ) : Y s = fderiv ℝ g (s, 0, t) (0, 1, 0) :=
    (omaCompDeriv (hg.differentiable (by simp) _) (omaSliceR s 0 t)).deriv
  have hY : ContDiff ℝ ∞ Y := by
    rw [show Y = (fun s : ℝ => fderiv ℝ g (s, 0, t) (0, 1, 0)) from funext hy]
    exact omaSmoothApply (hga.comp (by fun_prop)) contDiff_const
  let v : ℝ × ℝ → E := fun q => fderiv ℝ g (q.1, q.2, t) (0, 0, 1)
  have hv : ContDiff ℝ ∞ v := by
    dsimp [v]
    apply omaSmoothApply _ contDiff_const
    fun_prop
  have hv_eq (s r : ℝ) : V s r = v (s, r) :=
    (omaCompDeriv (hg.differentiable (by simp) _) (omaSliceT s r t)).deriv
  have hV (s : ℝ) : ContDiff ℝ ∞ (V s) := by
    rw [show V s = (fun r : ℝ => v (s, r)) from funext (hv_eq s)]
    exact hv.comp (by fun_prop)
  have hV0 : ContDiff ℝ ∞ (fun s : ℝ => V s 0) := by
    simp_rw [hv_eq]
    exact hv.comp (by fun_prop)
  have hw (s : ℝ) : W s = fderiv ℝ v (s, 0) (0, 1) := by
    change deriv (V s) 0 = _
    rw [show V s = (fun r : ℝ => v (s, r)) from funext (hv_eq s)]
    exact (omaCompDeriv (hv.differentiable (by simp) _) (omaSlicePair s 0)).deriv
  have hW : ContDiff ℝ ∞ W := by
    rw [show W = (fun s : ℝ => fderiv ℝ v (s, 0) (0, 1)) from funext hw]
    exact omaSmoothApply ((omaSmoothFderiv hv).comp (by fun_prop)) contDiff_const
  have hinner (s : ℝ) :
      deriv (fun r : ℝ => a (g (s, r, t)) (V s r)) 0 =
        (fderiv ℝ a (p s) (Y s)) (V s 0) + a (p s) (W s) := by
    have hgR : ContDiff ℝ ∞ (fun r : ℝ => g (s, r, t)) := by fun_prop
    have hcomp := omaCompDeriv (ha.differentiable (by simp) _)
      (omaSmoothHasDeriv hgR 0)
    exact (omaApplyDeriv hcomp (omaSmoothHasDeriv (hV s) 0)).deriv
  change deriv (fun s : ℝ =>
      deriv (fun r : ℝ => a (g (s, r, t)) (V s r)) 0) 0 =
    (fderiv ℝ (fderiv ℝ a) (p 0) (deriv p 0) (Y 0)) (V 0 0) +
    (fderiv ℝ a (p 0) (deriv Y 0)) (V 0 0) +
    (fderiv ℝ a (p 0) (Y 0)) (deriv (fun s : ℝ => V s 0) 0) +
    (fderiv ℝ a (p 0) (deriv p 0)) (W 0) + a (p 0) (deriv W 0)
  simp_rw [hinner]
  have hfirst := omaApplyDeriv
    (omaCompDeriv (haa.differentiable (by simp) _) (omaSmoothHasDeriv hp 0))
    (omaSmoothHasDeriv hY 0)
  have hsecond := omaApplyDeriv hfirst (omaSmoothHasDeriv hV0 0)
  have hthird := omaApplyDeriv
    (omaCompDeriv (ha.differentiable (by simp) _) (omaSmoothHasDeriv hp 0))
    (omaSmoothHasDeriv hW 0)
  change deriv
    ((fun s : ℝ => (fderiv ℝ a (p s) (Y s)) (V s 0)) +
      (fun s : ℝ => a (p s) (W s))) 0 = _
  simpa only [ContinuousLinearMap.add_apply, add_assoc] using (hsecond.add hthird).deriv
