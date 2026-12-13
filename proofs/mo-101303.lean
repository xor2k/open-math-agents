import OMAStatements.S_mo_101303

namespace OMA.S_mo_101303.Disproof

universe u

open OMA.S_mo_101303

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private noncomputable instance liftedInner : InnerProductSpace ℂ (ULift.{u, 0} ℂ) where
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm (𝕜 := ℂ) x.down y.down
  add_left x y z := InnerProductSpace.add_left (𝕜 := ℂ) x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left (𝕜 := ℂ) x.down y.down r

private noncomputable def detNormAct : Representation ℂ (G 2) (ULift.{u, 0} ℂ) where
  toFun g := (‖(g : Matrix (Fin 2) (Fin 2) ℚ_[2]).det‖ : ℂ) • LinearMap.id
  map_one' := by
    apply LinearMap.ext
    intro x
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp [Matrix.det_mul, norm_mul, Complex.ofReal_mul, mul_smul]
    exact smul_comm _ _ _

private noncomputable def counterexample : HilbertRep.{u} 2 where
  V := ULift.{u, 0} ℂ
  act := detNormAct
  complete := completeSpace_ulift_iff.mpr inferInstance
  nontrivial := inferInstance
  bounded g := by
    change Continuous fun x : ULift.{u, 0} ℂ =>
      (‖(g : Matrix (Fin 2) (Fin 2) ℚ_[2]).det‖ : ℂ) • x
    fun_prop
  orbit_continuous x := by
    change Continuous fun g : G 2 =>
      (‖(g : Matrix (Fin 2) (Fin 2) ℚ_[2]).det‖ : ℂ) • x
    exact (Complex.continuous_ofReal.comp
      (continuous_norm.comp (Units.continuous_val.matrix_det))).smul continuous_const
  irreducible W _ := by
    by_cases h : W = ⊥
    · exact Or.inl h
    · right
      have hW : W.toSubmodule ≠ ⊥ := fun h' => h (Subrepresentation.toSubmodule_injective h')
      obtain ⟨x, hx, hx0⟩ := W.toSubmodule.ne_bot_iff.mp hW
      have hx' : x.down ≠ 0 := fun h' => hx0 (ULift.down_injective h')
      apply Subrepresentation.toSubmodule_injective
      change W.toSubmodule = ⊤
      apply top_unique
      intro y _
      have hy : (y.down / x.down) • x = y := by
        apply ULift.down_injective
        change y.down / x.down * x.down = y.down
        exact div_mul_cancel₀ _ hx'
      rw [← hy]
      exact W.toSubmodule.smul_mem _ hx

private lemma completion_unitary {A : UnitarySmoothRep.{u} 2} {K : HilbertRep.{u} 2}
    (h : CompletesTo A K) (g : G 2) (y : K.toInnerRep.V) :
    ‖K.toInnerRep.act g y‖ = ‖y‖ := by
  obtain ⟨j, hj, he⟩ := h
  refine hj.induction_on (p := fun y => ‖K.toInnerRep.act g y‖ = ‖y‖) y ?_ ?_
  · exact isClosed_eq (continuous_norm.comp (K.bounded g)) continuous_norm
  · intro x
    rw [← he, j.norm_map, j.norm_map, A.unitary]

private noncomputable def testElement : G 2 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((↑(2 : ℕ) : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2])) (by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by norm_num))

private lemma testElement_norm :
    ‖(testElement : Matrix (Fin 2) (Fin 2) ℚ_[2]).det‖ = (1 / 4 : ℝ) := by
  change ‖((↑(2 : ℕ) : ℚ_[2]) • (1 : Matrix (Fin 2) (Fin 2) ℚ_[2])).det‖ = _
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, norm_pow,
    Padic.norm_p (p := 2)]
  norm_num

end OMA.S_mo_101303.Disproof

open OMA.S_mo_101303 OMA.S_mo_101303.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101303.main) := by
  intro h
  obtain ⟨A, K, hAK, e, he⟩ := (h 2).2.2.1 counterexample
  let y : K.toInnerRep.V := e.symm (ULift.up 1)
  have hy : y ≠ 0 := by
    intro hz
    have hh : (ULift.up (1 : ℂ) : ULift ℂ) = 0 :=
      e.symm.injective (hz.trans (map_zero e.symm).symm)
    exact one_ne_zero (congrArg ULift.down hh)
  have ha : K.toInnerRep.act testElement y = (↑(1 / 4 : ℝ) : ℂ) • y := by
    apply e.injective
    rw [he, map_smul]
    change (‖(testElement : Matrix (Fin 2) (Fin 2) ℚ_[2]).det‖ : ℂ) • e y = _
    rw [testElement_norm]
  have hn := completion_unitary hAK testElement y
  rw [ha, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)] at hn
  have hypos := norm_pos_iff.mpr hy
  linarith
