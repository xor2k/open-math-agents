import OMAStatements.S_mo_405534
import Mathlib

private lemma part1 {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [ConnectedSpace G] (q : G →* H)
    [DiscreteTopology (MonoidHom.ker q)] (hq : Function.Surjective q) (_hc : Continuous q) :
    ∃ e : (G ⧸ Subgroup.center G) ≃* (H ⧸ Subgroup.center H),
      ∀ g, e (QuotientGroup.mk g) = QuotientGroup.mk (q g) := by
  let f : G →* H ⧸ Subgroup.center H := (QuotientGroup.mk' (Subgroup.center H)).comp q
  have hf_surj : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp hq
  have hker : MonoidHom.ker f = Subgroup.center G := by
    ext g
    simp only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    constructor
    · intro hg x
      let c : G → MonoidHom.ker q := fun y =>
        ⟨y * g * y⁻¹ * g⁻¹, by
          simp only [MonoidHom.mem_ker, map_mul, map_inv]
          rw [hg (q y)]
          group⟩
      have hc_cont : Continuous c := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      have hconst : c x = c 1 := PreconnectedSpace.constant inferInstance hc_cont
      have hval : x * g * x⁻¹ * g⁻¹ = 1 * g * 1⁻¹ * g⁻¹ := congrArg Subtype.val hconst
      simp only [one_mul, inv_one, mul_one, mul_inv_cancel] at hval
      exact mul_inv_eq_iff_eq_mul.mp (eq_of_mul_inv_eq_one hval)
    · intro hg h
      obtain ⟨x, rfl⟩ := hq h
      calc q x * q g = q (x * g) := (map_mul q x g).symm
        _ = q (g * x) := by rw [hg x]
        _ = q g * q x := map_mul q g x
  refine ⟨(QuotientGroup.quotientMulEquivOfEq hker).symm.trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf_surj), fun g => ?_⟩
  rfl

private lemma addCircle_lift (f : C(ℝ, AddCircle (1 : ℝ))) (hf0 : f 0 = 0) :
    ∃ F : C(ℝ, ℝ), F 0 = 0 ∧ (fun x : ℝ => (F x : AddCircle (1 : ℝ))) = f := by
  have hcov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    hcov.existsUnique_continuousMap_lifts f 0 0 (by simp [hf0])
  exact ⟨F, hF0, funext (congr_fun hF)⟩

private lemma addCircle_equiv_involutive (φ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) :
    φ.trans φ = ContinuousAddEquiv.refl _ := by
  have hcoe_cont : Continuous ((↑) : ℝ → AddCircle (1 : ℝ)) :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).continuous
  have hlift (ψ : AddCircle (1 : ℝ) ≃ₜ+ AddCircle (1 : ℝ)) :
      ∃ c : ℤ, ∀ t : ℝ, ψ (t : AddCircle (1 : ℝ)) = ((c * t : ℝ) : AddCircle (1 : ℝ)) := by
    let f : C(ℝ, AddCircle (1 : ℝ)) := ⟨fun t => ψ (t : AddCircle (1 : ℝ)), ψ.continuous.comp hcoe_cont⟩
    obtain ⟨F, hF0, hF⟩ := addCircle_lift f (by simp [f])
    have hF_apply : ∀ t : ℝ, (F t : AddCircle (1 : ℝ)) = ψ (t : AddCircle (1 : ℝ)) :=
      fun t => congr_fun hF t
    have hF_add : ∀ x y : ℝ, F (x + y) = F x + F y := by
      let g : ℝ × ℝ → AddSubgroup.zmultiples (1 : ℝ) := fun p =>
        ⟨F (p.1 + p.2) - F p.1 - F p.2, by
          rw [← QuotientAddGroup.eq_zero_iff]
          simp only [QuotientAddGroup.mk_sub]
          change (F (p.1 + p.2) : AddCircle (1 : ℝ)) - (F p.1 : AddCircle (1 : ℝ)) -
            (F p.2 : AddCircle (1 : ℝ)) = 0
          rw [hF_apply, hF_apply, hF_apply, AddCircle.coe_add, map_add]
          abel⟩
      have hg_cont : Continuous g := by
        refine Continuous.subtype_mk ?_ _
        fun_prop
      intro x y
      have hconst : g (x, y) = g (0, 0) := PreconnectedSpace.constant inferInstance hg_cont
      have hval : F (x + y) - F x - F y = F (0 + 0) - F 0 - F 0 := congrArg Subtype.val hconst
      rw [add_zero, hF0] at hval
      linarith
    let Fhom : ℝ →+ ℝ := ⟨⟨F, hF0⟩, hF_add⟩
    let Flin : ℝ →L[ℝ] ℝ := Fhom.toRealLinearMap F.continuous
    have hF_lin : ∀ t : ℝ, F t = t * F 1 := fun t => by
      have hcoe : ∀ s : ℝ, F s = Flin s := fun s => by
        rw [AddMonoidHom.coe_toRealLinearMap Fhom F.continuous]
        rfl
      calc F t = Flin (t • 1) := by rw [hcoe t, smul_eq_mul, mul_one]
        _ = t • Flin 1 := Flin.map_smul t 1
        _ = t * F 1 := by rw [← hcoe 1, smul_eq_mul]
    have hF1_mem : F 1 ∈ AddSubgroup.zmultiples (1 : ℝ) := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change (F 1 : AddCircle (1 : ℝ)) = 0
      rw [hF_apply, AddCircle.coe_period, map_zero]
    obtain ⟨c, hc⟩ := AddSubgroup.mem_zmultiples_iff.mp hF1_mem
    refine ⟨c, fun t => ?_⟩
    rw [← hF_apply t, hF_lin t, ← hc, zsmul_eq_mul, mul_one, mul_comm]
  obtain ⟨c, hc⟩ := hlift φ
  obtain ⟨d, hd⟩ := hlift φ.symm
  have hdc_mem : ∀ t : ℝ, ((d * c - 1 : ℤ) : ℝ) * t ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    intro t
    rw [← QuotientAddGroup.eq_zero_iff]
    have h1 : φ.symm (φ (t : AddCircle (1 : ℝ))) = (t : AddCircle (1 : ℝ)) := φ.symm_apply_apply _
    rw [hc t, hd (c * t)] at h1
    change (((d * c - 1 : ℤ) : ℝ) * t : AddCircle (1 : ℝ)) = 0
    push_cast
    rw [sub_mul, one_mul, mul_assoc]
    change ((d * (c * t) - t : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub, h1, sub_self]
  let k : ℝ → AddSubgroup.zmultiples (1 : ℝ) := fun t => ⟨((d * c - 1 : ℤ) : ℝ) * t, hdc_mem t⟩
  have hk_cont : Continuous k := Continuous.subtype_mk (by fun_prop) _
  have hconst : k 1 = k 0 := PreconnectedSpace.constant inferInstance hk_cont
  have hval : ((d * c - 1 : ℤ) : ℝ) * 1 = ((d * c - 1 : ℤ) : ℝ) * 0 := congrArg Subtype.val hconst
  simp only [mul_one, mul_zero, Int.cast_eq_zero, sub_eq_zero] at hval
  have hc_pm : c = 1 ∨ c = -1 :=
    (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hval).imp And.right And.right
  refine DFunLike.ext _ _ fun x => ?_
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  simp only [ContinuousAddEquiv.trans_apply, ContinuousAddEquiv.refl_apply, hc]
  rcases hc_pm with rfl | rfl <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_405534.main := by
  refine ⟨fun q _ hq hc => part1 q hq hc, AddCircle.isCoveringMap_coe 1, ?_⟩
  rintro ⟨e, he⟩
  have he_refl : e (ContinuousAddEquiv.refl ℝ) = ContinuousAddEquiv.refl (AddCircle (1 : ℝ)) := by
    let a := e.symm (ContinuousAddEquiv.refl _)
    have h : ContinuousAddEquiv.refl (AddCircle (1 : ℝ)) = e a := (e.apply_symm_apply _).symm
    calc e (ContinuousAddEquiv.refl ℝ)
        = (e (ContinuousAddEquiv.refl ℝ)).trans (ContinuousAddEquiv.refl _) := rfl
      _ = (e (ContinuousAddEquiv.refl ℝ)).trans (e a) := by rw [← h]
      _ = e ((ContinuousAddEquiv.refl ℝ).trans a) := (he _ _).symm
      _ = e a := rfl
      _ = ContinuousAddEquiv.refl _ := h.symm
  let mul2 : ℝ ≃ₜ+ ℝ :=
    { toFun := fun x => 2 * x
      invFun := fun x => x / 2
      left_inv := fun x => by ring
      right_inv := fun x => by ring
      map_add' := fun x y => by ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h1 : e (mul2.trans mul2) = ContinuousAddEquiv.refl (AddCircle (1 : ℝ)) := by
    rw [he]
    exact addCircle_equiv_involutive (e mul2)
  rw [← he_refl] at h1
  have h2 := e.injective h1
  have h3 : (mul2.trans mul2) (1 : ℝ) = (ContinuousAddEquiv.refl ℝ) (1 : ℝ) :=
    congrArg (fun f => f 1) h2
  simp [mul2] at h3
  norm_num at h3
