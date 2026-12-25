import OMAStatements.S_mo_438644

open OMA.S_mo_438644

namespace OMA.P438644

section

variable {A : Type} [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A]

theorem trans_hequiv (a b : A) (γ : Path (a + b) 0) :
    ∃ e : ContinuousMap.HomotopyEquiv A A, e.toFun = trans A a := by
  have hc : Continuous (fun p : unitInterval × A => γ p.1 + p.2) :=
    (γ.continuous.comp continuous_fst).add continuous_snd
  refine ⟨⟨trans A a, trans A b, ⟨⟨⟨fun p => γ p.1 + p.2, hc⟩, fun x => ?_, fun x => ?_⟩⟩,
    ⟨⟨⟨fun p => γ p.1 + p.2, hc⟩, fun x => ?_, fun x => ?_⟩⟩⟩, rfl⟩
  · show γ 0 + x = b + (a + x)
    rw [γ.source, add_comm a b, add_assoc]
  · show γ 1 + x = x
    rw [γ.target, zero_add]
  · show γ 0 + x = a + (b + x)
    rw [γ.source, add_assoc]
  · show γ 1 + x = x
    rw [γ.target, zero_add]

theorem joined_of_hequiv (a : A) (e : ContinuousMap.HomotopyEquiv A A) (he : e.toFun = trans A a) :
    ∃ b : A, Joined (a + b) 0 := by
  obtain ⟨H⟩ := e.right_inv
  have hc : Continuous (fun t : unitInterval => H (t, (0 : A))) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  have h0 : H (0, (0 : A)) = a + e.invFun 0 := by
    rw [H.apply_zero, ContinuousMap.comp_apply, he]
    rfl
  have h1 : H (1, (0 : A)) = 0 := by
    rw [H.apply_one]
    rfl
  exact ⟨e.invFun 0, ⟨⟨⟨fun t => H (t, (0 : A)), hc⟩, h0, h1⟩⟩⟩

def addC (A : Type) [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A] : C(A × A, A) :=
  ⟨fun q => q.1 + q.2, continuous_add⟩

def addPath (γ δ : Path (0 : A) 0) : Path (0 : A) 0 :=
  ((γ.prod δ).map (addC A).continuous).cast
    (show (0 : A) = addC A (0, 0) from (add_zero 0).symm)
    (show (0 : A) = addC A (0, 0) from (add_zero 0).symm)

theorem addPath_apply (γ δ : Path (0 : A) 0) (t : unitInterval) :
    addPath γ δ t = γ t + δ t := rfl

theorem addPath_congr {γ γ' δ δ' : Path (0 : A) 0} (h₁ : γ.Homotopic γ')
    (h₂ : δ.Homotopic δ') : (addPath γ δ).Homotopic (addPath γ' δ') := by
  have h : (γ.prod δ).Homotopic (γ'.prod δ') :=
    Nonempty.map2 Path.Homotopic.prodHomotopy h₁ h₂
  have h' := Path.Homotopic.map h (addC A)
  rw [← Path.Homotopic.Quotient.eq] at h' ⊢
  unfold addPath
  rw [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_cast, h']

theorem addPath_trans (γ δ : Path (0 : A) 0) : (addPath γ δ).Homotopic (γ.trans δ) := by
  have h1 : (addPath γ δ).Homotopic
      (addPath (γ.trans (Path.refl 0)) ((Path.refl 0).trans δ)) :=
    addPath_congr (Path.Homotopic.trans_refl γ).symm (Path.Homotopic.refl_trans δ).symm
  have h2 : addPath (γ.trans (Path.refl 0)) ((Path.refl 0).trans δ) = γ.trans δ := by
    ext t
    rw [addPath_apply, Path.trans_apply, Path.trans_apply, Path.trans_apply]
    split_ifs <;> simp
  rw [h2] at h1
  exact h1

theorem addPath_trans' (γ δ : Path (0 : A) 0) : (addPath γ δ).Homotopic (δ.trans γ) := by
  have h1 : (addPath γ δ).Homotopic
      (addPath ((Path.refl 0).trans γ) (δ.trans (Path.refl 0))) :=
    addPath_congr (Path.Homotopic.refl_trans γ).symm (Path.Homotopic.trans_refl δ).symm
  have h2 : addPath ((Path.refl 0).trans γ) (δ.trans (Path.refl 0)) = δ.trans γ := by
    ext t
    rw [addPath_apply, Path.trans_apply, Path.trans_apply, Path.trans_apply]
    split_ifs <;> simp
  rw [h2] at h1
  exact h1

theorem pi1_comm (x y : FundamentalGroup A 0) : x * y = y * x := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath x)
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath y)
  have hx : x = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) := hγ.symm
  have hy : y = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) := hδ.symm
  subst hx hy
  have h : (δ.trans γ).Homotopic (γ.trans δ) :=
    (addPath_trans δ γ).symm.trans (addPath_trans' δ γ)
  have e : Path.Homotopic.Quotient.mk (δ.trans γ) = Path.Homotopic.Quotient.mk (γ.trans δ) :=
    Path.Homotopic.Quotient.eq.mpr h
  exact e

end

theorem nnreal_contractible : ContractibleSpace NNReal := by
  have hc : Continuous (fun p : unitInterval × NNReal => Real.toNNReal (1 - (p.1 : ℝ)) * p.2) :=
    (continuous_real_toNNReal.comp
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst))).mul continuous_snd
  refine (contractible_iff_id_nullhomotopic NNReal).2
    ⟨0, ⟨⟨⟨fun p => Real.toNNReal (1 - (p.1 : ℝ)) * p.2, hc⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · show Real.toNNReal (1 - ((0 : unitInterval) : ℝ)) * x = x
    rw [Set.Icc.coe_zero, sub_zero, Real.toNNReal_one, one_mul]
  · show Real.toNNReal (1 - ((1 : unitInterval) : ℝ)) * x = 0
    rw [Set.Icc.coe_one, sub_self, Real.toNNReal_zero, zero_mul]

theorem nnreal_not_group : ¬ ∃ b : NNReal, 1 + b = 0 := by
  rintro ⟨b, hb⟩
  have h1 : (1 : NNReal) ≤ 1 + b := le_self_add
  rw [hb] at h1
  exact absurd h1 (not_le.2 zero_lt_one)

end OMA.P438644

theorem OMA.solution : type_of% @OMA.S_mo_438644.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A _ _ _
    constructor
    · intro h a
      obtain ⟨b, ⟨γ⟩⟩ := h a
      exact OMA.P438644.trans_hequiv a b γ
    · intro h a
      obtain ⟨e, he⟩ := h a
      exact OMA.P438644.joined_of_hequiv a e he
  · intro A _ _ _ x y
    exact OMA.P438644.pi1_comm x y
  · intro a
    have := OMA.P438644.nnreal_contractible
    exact PathConnectedSpace.joined a 0
  · exact OMA.P438644.nnreal_not_group
  · exact OMA.P438644.nnreal_contractible
