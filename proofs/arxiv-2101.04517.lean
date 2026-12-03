import OMAStatements.S_arxiv_2101_04517

open OMA.S_arxiv_2101_04517

private def switchEquiv {V : Type*} (potential : V → ℚ) :
    (Option V → ℚ) ≃ₗ[ℚ] (Option V → ℚ) where
  toFun f
    | none => f none
    | some v => f (some v) - potential v * f none
  invFun f
    | none => f none
    | some v => f (some v) + potential v * f none
  left_inv f := by
    ext x
    cases x <;> simp [sub_add_cancel]
  right_inv f := by
    ext x
    cases x <;> simp [add_sub_cancel_right]
  map_add' f g := by
    ext x
    cases x <;> (simp; try ring)
  map_smul' c f := by
    ext x
    cases x <;> (simp; try ring)

private def dualSwitchEquiv {V : Type*} (potential : V → ℚ) :
    ((Option V → ℚ) →ₗ[ℚ] ℚ) ≃ₗ[ℚ] ((Option V → ℚ) →ₗ[ℚ] ℚ) where
  toFun φ := φ.comp (switchEquiv potential).toLinearMap
  invFun φ := φ.comp (switchEquiv potential).symm.toLinearMap
  left_inv φ := by
    ext f
    simp
  right_inv φ := by
    ext f
    simp
  map_add' φ ψ := by
    ext f
    simp
  map_smul' c φ := by
    ext f
    simp

private lemma dualSwitchEquiv_liftNormal {V E : Type*} (src dst : E → V) (gain : E → ℚ)
    (potential : V → ℚ) (x : Option E) :
    dualSwitchEquiv potential (liftNormal src dst gain x) =
      liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e)) x := by
  ext f
  cases x with
  | none =>
    simp [dualSwitchEquiv, switchEquiv, liftNormal, liftCoordinate]
  | some e =>
    simp [dualSwitchEquiv, switchEquiv, liftNormal, liftCoordinate]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain potential S
  have hcomp :
      liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e)) =
        dualSwitchEquiv potential ∘ liftNormal src dst gain := by
    ext x f
    exact (congrArg (fun φ => φ f) (dualSwitchEquiv_liftNormal src dst gain potential x)).symm
  rw [hcomp]
  constructor
  · intro h
    exact h.map' (dualSwitchEquiv potential).toLinearMap (by simp)
  · intro h
    simpa [LinearIndepOn, Function.comp_def] using
      h.map' (dualSwitchEquiv potential).symm.toLinearMap (by simp)
