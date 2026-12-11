import OMAStatements.S_mo_408047

open OMA.S_mo_408047 Matrix Filter Topology
open scoped NNReal

noncomputable section

namespace Counterexample408047

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev F := Padic 3

private lemma norm_three : ‖(3 : F)‖ = (3 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 3))

private lemma val_eq_of_norm_eq (x y : Fˣ) (h : ‖(x : F)‖ = ‖(y : F)‖) :
    (x : F).valuation = (y : F).valuation := by
  rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, Padic.norm_eq_zpow_neg_valuation y.ne_zero] at h
  exact neg_injective ((zpow_right_injective₀ (by norm_num : (0 : ℝ) < 3)
    (by norm_num : (3 : ℝ) ≠ 1)) h)

private noncomputable def normalized (x : Fˣ) : PadicInt 3 :=
  ⟨(x : F) * (3 : F) ^ (-(x : F).valuation), by
    change ‖(x : F) * (3 : F) ^ (-(x : F).valuation)‖ ≤ 1
    rw [norm_mul, norm_zpow, norm_three, Padic.norm_eq_zpow_neg_valuation x.ne_zero,
      _root_.inv_zpow]
    change (3 : ℝ) ^ (-(x : F).valuation) * ((3 : ℝ) ^ (-(x : F).valuation))⁻¹ ≤ 1
    rw [mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))]⟩

private noncomputable def normalization : Fˣ →* PadicInt 3 where
  toFun := normalized
  map_one' := by
    apply Subtype.ext
    change (1 : F) * (3 : F) ^ (-(1 : F).valuation) = 1
    simp [Padic.valuation_one]
  map_mul' x y := by
    apply Subtype.ext
    change ((x : F) * (y : F)) * (3 : F) ^ (-((x : F) * (y : F)).valuation) =
      ((x : F) * (3 : F) ^ (-(x : F).valuation)) *
        ((y : F) * (3 : F) ^ (-(y : F).valuation))
    rw [Padic.valuation_mul x.ne_zero y.ne_zero, neg_add, zpow_add₀ (by norm_num)]
    ac_rfl

private noncomputable def residue : Fˣ →* (ZMod 3)ˣ :=
  (PadicInt.toZMod (p := 3)).toMonoidHom.comp normalization |>.toHomUnits

private lemma residue_lc : IsLocallyConstant (⇑residue) := by
  apply (IsLocallyConstant.iff_eventually_eq _).2
  intro x
  have hc : Continuous (fun y : Fˣ => ‖(y : F) - (x : F)‖) :=
    (Units.continuous_val.sub continuous_const).norm
  have hn : ∀ᶠ y : Fˣ in 𝓝 x, ‖(y : F) - (x : F)‖ < ‖(x : F)‖ :=
    (isOpen_lt hc continuous_const).mem_nhds (by simp [x.ne_zero])
  filter_upwards [hn] with y hy
  have hv := val_eq_of_norm_eq y x (Padic.norm_eq_of_norm_sub_lt_right hy)
  apply Units.ext
  change PadicInt.toZMod (normalized y) = PadicInt.toZMod (normalized x)
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ← PadicInt.norm_lt_one_iff_dvd]
  change ‖(y : F) * (3 : F) ^ (-(y : F).valuation) -
    (x : F) * (3 : F) ^ (-(x : F).valuation)‖ < 1
  rw [hv, ← sub_mul, norm_mul, norm_zpow, norm_three, _root_.inv_zpow,
    mul_inv_lt_iff₀ (zpow_pos (by norm_num) _), one_mul]
  change ‖(y : F) - (x : F)‖ < ((3 : ℕ) : ℝ) ^ (-(x : F).valuation)
  rwa [← Padic.norm_eq_zpow_neg_valuation x.ne_zero]

private noncomputable def signChar : Character F :=
  ⟨(Units.map (Int.castRingHom ℂ).toMonoidHom).comp
      ((quadraticChar (ZMod 3)).toUnitHom.comp residue),
    residue_lc.comp (fun z =>
      Units.map (Int.castRingHom ℂ).toMonoidHom ((quadraticChar (ZMod 3)).toUnitHom z))⟩

private lemma sign_neg_one : ((signChar.val (-1) : ℂˣ) : ℂ) = -1 := by
  have hv : (-1 : F).valuation = 0 := by
    simpa [Padic.valuation_one] using
      val_eq_of_norm_eq (-1 : Fˣ) 1 (by simp)
  have hn : normalized (-1 : Fˣ) = -1 := by
    apply Subtype.ext
    change (-1 : F) * (3 : F) ^ (-(-1 : F).valuation) = -1
    simp [hv]
  change ((quadraticChar (ZMod 3) (PadicInt.toZMod (normalized (-1 : Fˣ))) : ℤ) : ℂ) = -1
  rw [hn, map_neg, map_one]
  have hq : quadraticChar (ZMod 3) (-1) = -1 := by
    change quadraticCharFun (ZMod 3) (-1) = -1
    have hs : ¬ IsSquare (-1 : ZMod 3) := by decide
    simp [quadraticCharFun, hs]
  simp [hq]

universe u

private abbrev L := ULift.{u} F

private instance : NontriviallyNormedField L.{u} where
  dist_eq x y := by
    change dist x.down y.down = ‖-x.down + y.down‖
    exact NormedField.dist_eq _ _
  norm_mul x y := show ‖x.down * y.down‖ = ‖x.down‖ * ‖y.down‖ from norm_mul _ _
  non_trivial := by
    obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := F)
    exact ⟨ULift.up x, hx⟩

private instance : IsUltrametricDist L.{u} where
  dist_triangle_max x y z := by
    change dist x.down z.down ≤ max (dist x.down y.down) (dist y.down z.down)
    exact IsUltrametricDist.dist_triangle_max _ _ _

private instance : LocallyCompactSpace L.{u} :=
  Homeomorph.ulift.locallyCompactSpace_iff.mpr (inferInstance : LocallyCompactSpace F)

private instance : CharZero L.{u} := by
  let e : L.{u} ≃+* F := ULift.ringEquiv
  exact (RingHom.charZero_iff (ϕ := e.toRingHom) e.injective).mpr inferInstance

private noncomputable def downUnits : L.{u}ˣ →* Fˣ :=
  Units.map (ULift.ringEquiv : L.{u} ≃+* F).toMonoidHom

private noncomputable def liftedSign : Character L.{u} :=
  ⟨signChar.val.comp downUnits.{u},
    signChar.property.comp_continuous (Units.continuous_map continuous_uliftDown)⟩

private noncomputable def liftedTrivial : Character L.{u} :=
  ⟨1, IsLocallyConstant.const _⟩

private lemma lifted_sign_neg_one : (((liftedSign.{u}).val (-1 : L.{u}ˣ) : ℂˣ) : ℂ) = -1 := by
  have h : downUnits.{u} (-1 : L.{u}ˣ) = -1 := by
    apply Units.ext
    rfl
  change ((signChar.val (downUnits.{u} (-1)) : ℂˣ) : ℂ) = -1
  rw [h, sign_neg_one]

private noncomputable def χ (i : Fin 3) : Character L.{u} :=
  if i.val < 2 then liftedSign.{u} else liftedTrivial.{u}

private noncomputable def ψ (i : Fin 3) : Character L.{u} :=
  if i.val < 1 then liftedSign.{u} else liftedTrivial.{u}

private lemma sets_eq : characterSet χ.{u} = characterSet ψ.{u} := by
  have hr : Set.range (fun i => (χ.{u} i).val) = Set.range (fun i => (ψ.{u} i).val) := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
  have hi := congrArg (Set.image fun a : L.{u}ˣ →* ℂˣ => a⁻¹) hr
  simp only [← Set.range_comp'] at hi
  unfold characterSet
  rw [hr, hi]

private noncomputable def central : borel L.{u} 3 :=
  ⟨⟨-(1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) L.{u}),
      SymplecticGroup.neg_mem (one_mem _)⟩,
    Matrix.blockTriangular_one.neg⟩

private lemma torus_central (i : Fin 3) : torusEntry central.{u} i = -1 := by
  apply Units.ext
  change (-(1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) L.{u})) (Sum.inl i) (Sum.inl i) = -1
  simp

private lemma haar_neg_one : haarAbs (-1 : L.{u}ˣ) = 1 := by
  let d : L.{u}ˣ →* ℝ≥0 := MeasureTheory.distribHaarChar L.{u}
  have hh : d (-1) * d (-1) = 1 := by rw [← map_mul]; simp
  have he : (d (-1) : ℝ) * (d (-1) : ℝ) = 1 := by exact_mod_cast hh
  change (d (-1) : ℝ) = 1
  nlinarith [(d (-1)).coe_nonneg]

private lemma factorχ : inducingFactor χ.{u} central.{u} = 1 := by
  simp [inducingFactor, torus_central, haar_neg_one, Fin.prod_univ_succ,
    χ, lifted_sign_neg_one, liftedTrivial]

private lemma factorψ : inducingFactor ψ.{u} central.{u} = -1 := by
  simp [inducingFactor, torus_central, haar_neg_one, Fin.prod_univ_succ,
    ψ, lifted_sign_neg_one, liftedTrivial]

private lemma central_action (η : Fin 3 → Character L.{u}) (f : inducedSpace η)
    (x : Sp L.{u} 3) :
    ((principalSeries η (central.{u}).val f).val x) = inducingFactor η central.{u} * f.val x := by
  change f.val (x * (central.{u}).val) = _
  have hx : x * (central.{u}).val = (central.{u}).val * x := by
    apply Subtype.ext
    change x.val * (-1) = (-1) * x.val
    simp
  rw [hx]
  exact f.property.1 central.{u} x

private lemma all_zero (T : (principalSeries χ.{u}).IntertwiningMap (principalSeries ψ.{u})) :
    T = 0 := by
  have hχ (f : inducedSpace χ.{u}) : principalSeries χ.{u} (central.{u}).val f = f := by
    apply Subtype.ext
    funext x
    rw [central_action, factorχ, one_mul]
  ext f x
  have h := Representation.IntertwiningMap.isIntertwining _ _ T (central.{u}).val f
  rw [hχ] at h
  have hx := congrArg (fun g : inducedSpace ψ.{u} => g.val x) h
  change (T f).val x = (principalSeries ψ.{u} (central.{u}).val (T f)).val x at hx
  rw [central_action, factorψ, neg_one_mul] at hx
  change (T f).val x = 0
  linear_combination (1 / 2 : ℂ) * hx

end Counterexample408047

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408047.main) := by
  intro h
  open Counterexample408047 in
    obtain ⟨T, hT⟩ := (h (F := L) 3 χ ψ).2 sets_eq
    exact hT (all_zero T)
