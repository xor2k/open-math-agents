import OMAStatements.S_mo_348002
open OMA.S_mo_348002
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

lemma oma348002_continuous_killCompl {σ τ R : Type*} [CommRing R] [UniformSpace R]
    (e : σ ↪ τ) : Continuous (killCompl (R := R) e) := by
  apply continuous_pi
  intro n
  change Continuous (fun p : MvPowerSeries τ R => coeff n (killCompl e p))
  simp only [coeff_killCompl]
  exact WithPiTopology.continuous_coeff R _

theorem OMA.solution : type_of% @OMA.S_mo_348002.main := by
  classical
  intro σ τ R _ _ e f g h n hf hfg
  dsimp only
  let d : σ → MvPowerSeries σ R := fun i => killCompl e (f (e i))
  have : Finite σ := Finite.of_injective e e.injective
  have ha : HasSubst f := hasSubst_of_constantCoeff_zero hf
  have hd : HasSubst d := by
    apply hasSubst_of_constantCoeff_zero
    intro i
    change constantCoeff (killCompl e (f (e i))) = 0
    rw [← coeff_zero_eq_constantCoeff, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff, hf]
  have hk : ∀ p : MvPowerSeries τ R, killCompl e (subst f p) = subst d (killCompl e p) := by
    let : UniformSpace R := ⊥
    let : DiscreteUniformity R := by infer_instance
    let F : MvPowerSeries τ R →ₐ[R] MvPowerSeries σ R :=
      (killCompl e).comp (substAlgHom ha)
    let G : MvPowerSeries τ R →ₐ[R] MvPowerSeries σ R :=
      (substAlgHom hd).comp (killCompl e)
    have hF : Continuous F := by
      change Continuous (⇑(killCompl e) ∘ ⇑(substAlgHom (R := R) ha))
      rw [coe_substAlgHom]
      exact (oma348002_continuous_killCompl e).comp (continuous_subst ha)
    have hG : Continuous G := by
      change Continuous (⇑(substAlgHom hd) ∘ ⇑(killCompl (R := R) e))
      rw [coe_substAlgHom]
      exact (continuous_subst hd).comp (oma348002_continuous_killCompl e)
    have hX (j : τ) : F (X j) = G (X j) := by
      change killCompl e ((substAlgHom ha) (X j)) =
        (substAlgHom hd) (killCompl e (X j))
      simp only [substAlgHom_apply, subst_X ha]
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        rw [killCompl_X, subst_X hd]
      · rw [killCompl_X_eq_zero hj]
        rw [← substAlgHom_apply hd, map_zero]
        rw [hfg j, map_mul, killCompl_X_eq_zero hj, zero_mul]
    let P : MvPolynomial τ R →ₐ[R] MvPowerSeries τ R :=
      MvPolynomial.coeToMvPowerSeries.algHom R
    have hP : F.comp P = G.comp P := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa [P] using hX i
    have hEq : (F : MvPowerSeries τ R → MvPowerSeries σ R) = G :=
      WithPiTopology.denseRange_toMvPowerSeries.equalizer hF hG
        (congrArg (fun A : MvPolynomial τ R →ₐ[R] MvPowerSeries σ R =>
          (A : MvPolynomial τ R → MvPowerSeries σ R)) hP)
    intro p
    have hp := congrFun hEq p
    simpa [F, G, substAlgHom_apply] using hp
  constructor
  · intro i
    change killCompl e (f (e i)) = X i * subst d (killCompl e (g (e i)))
    calc
      killCompl e (f (e i)) =
          killCompl e (X (e i) * subst f (g (e i))) :=
        congrArg (killCompl e) (hfg (e i))
      _ = X i * subst d (killCompl e (g (e i))) := by
        rw [map_mul, killCompl_X, hk]
  · change coeff (Finsupp.embDomain e n) (subst f h) =
      coeff n (subst d (killCompl e h))
    rw [← coeff_killCompl, hk]
