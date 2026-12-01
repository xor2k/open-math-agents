import OMAStatements.S_mo_309652

/-!
Dave Benson's example (MathOverflow 451973) is the square-zero extension of
the field of four elements with its left action twisted by Frobenius.
-/

noncomputable section

section

open MulOpposite TrivSqZeroExt
open OMA.S_mo_309652

private abbrev F := GaloisField 2 2

private def σ : F →+* F := frobenius F 2

private def Twisted := F

private def untwist (x : Twisted) : F := x

local instance : AddCommGroup Twisted := inferInstanceAs (AddCommGroup F)

local instance : Module F Twisted := Module.compHom F σ

local instance : Module Fᵐᵒᵖ Twisted :=
  Module.compHom F ((RingHom.id F).fromOpposite fun _ _ => mul_comm _ _)

local instance : SMulCommClass F Fᵐᵒᵖ Twisted where
  smul_comm a b x := by
    change σ a * (unop b * untwist x) = unop b * (σ a * untwist x)
    exact mul_left_comm _ _ _

private abbrev A := TrivSqZeroExt F Twisted

local instance : CharP A 2 :=
  charP_of_injective_ringHom (f := inlHom F Twisted) inl_injective 2

local instance : Algebra (ZMod 2) A := ZMod.algebra A 2

local instance : Finite A := show Finite (F × F) from inferInstance

private def radicalElem : F →+ A where
  toFun b := inr (M := Twisted) b
  map_zero' := rfl
  map_add' a b := inr_add F (M := Twisted) a b

private lemma radicalElem_injective : Function.Injective radicalElem :=
  fun _ _ h => congrArg (fun x : A => untwist x.snd) h

private lemma radicalElem_mul (b : F) (x : A) :
    radicalElem b * x = radicalElem (x.fst * b) := by
  apply TrivSqZeroExt.ext
  · change 0 * x.fst = 0
    exact zero_mul _
  · change σ 0 * untwist x.snd + x.fst * b = x.fst * b
    rw [map_zero, zero_mul, zero_add]

private lemma mul_radicalElem (x : A) (b : F) :
    x * radicalElem b = radicalElem (σ x.fst * b) := by
  apply TrivSqZeroExt.ext
  · change x.fst * 0 = 0
    exact mul_zero _
  · change σ x.fst * b + 0 * untwist x.snd = σ x.fst * b
    rw [zero_mul, add_zero]

private lemma eq_radicalElem_of_fst_eq_zero {x : A} (hx : x.fst = 0) :
    x = radicalElem (untwist x.snd) :=
  TrivSqZeroExt.ext hx rfl

-- As in mo-365386, elements with nonzero first coordinate are units, and the rest square to zero.
private lemma eq_one_of_primitive {e : A} (he : IsPrimitiveIdempotent e) : e = 1 := by
  by_cases h : e.fst = 0
  · have hsq : e * e = 0 := by
      rw [eq_radicalElem_of_fst_eq_zero h, radicalElem_mul]
      change radicalElem (0 * untwist e.snd) = 0
      rw [zero_mul, map_zero]
    exact (he.2.1 (he.1.symm.trans hsq)).elim
  · exact (IsIdempotentElem.iff_eq_one_of_isUnit
      (isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr h))).mp he.1

private lemma exists_frobenius_ne : ∃ w : F, σ w ≠ w := by
  classical
  by_contra! h
  have hsurj : Function.Surjective (fun b : Bool => if b then (1 : F) else 0) := by
    intro x
    have hx : IsIdempotentElem x := by
      simpa [σ, frobenius_def, pow_two, IsIdempotentElem] using h x
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp hx with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hcard := Nat.card_le_card_of_surjective _ hsurj
  rw [GaloisField.card 2 2 (by decide), Nat.card_eq_fintype_card] at hcard
  norm_num [Fintype.card_bool] at hcard

-- Every element of the square-zero ideal is a commutator.
private lemma not_symmetric : ¬ IsSymmetric (ZMod 2) A := by
  rintro ⟨φ, hφ⟩
  have hleft (x a : A) : φ x a = φ 1 (a * x) := by
    simpa only [mul_one, one_mul] using hφ x 1 1 a
  have htrace (x a : A) : φ 1 (x * a) = φ 1 (a * x) := by
    have hright : φ x a = φ 1 (x * a) := by
      simpa only [mul_one, one_mul] using hφ 1 1 x a
    exact hright.symm.trans (hleft x a)
  obtain ⟨w, hw⟩ := exists_frobenius_ne
  have hvanish (b : F) : φ 1 (radicalElem b) = 0 := by
    let d := b / (σ w - w)
    have hcomm : (inl w : A) * radicalElem d - radicalElem d * inl w = radicalElem b := by
      rw [mul_radicalElem, radicalElem_mul, fst_inl, ← map_sub, ← sub_mul,
        mul_div_cancel₀ b (sub_ne_zero.mpr hw)]
    rw [← hcomm, map_sub, htrace (inl w) (radicalElem d), sub_self]
  have hzero : φ (radicalElem 1) = 0 := LinearMap.ext fun a => by
    rw [hleft, mul_radicalElem, hvanish, LinearMap.zero_apply]
  have he : radicalElem 1 = radicalElem 0 :=
    φ.injective (hzero.trans φ.map_zero.symm) |>.trans radicalElem.map_zero.symm
  exact one_ne_zero (radicalElem_injective he)

private abbrev P := rightIdeal (1 : A)

private lemma regular_eq_top : P = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro x
  exact Submodule.mem_span_singleton.mpr ⟨op x, by rw [op_smul_eq_mul, one_mul]⟩

private def asRegular (x : A) : P :=
  ⟨x, by simp only [regular_eq_top, Submodule.mem_top]⟩

-- Left multiplication by the square-zero generator has both kernel and image equal to the radical.
private def timesRadical : P →ₗ[Aᵐᵒᵖ] P where
  toFun x := asRegular (radicalElem 1 * x.val)
  map_add' x y := Subtype.ext (mul_add (radicalElem 1) x.val y.val)
  map_smul' r x := by
    apply Subtype.ext
    change radicalElem 1 * (x.val * unop r) = (radicalElem 1 * x.val) * unop r
    exact (mul_assoc _ _ _).symm

private abbrev J := LinearMap.ker timesRadical

private lemma timesRadical_val (x : P) : (timesRadical x).val = radicalElem x.val.fst := by
  change radicalElem 1 * x.val = _
  rw [radicalElem_mul, mul_one]

private lemma mem_J {x : P} : x ∈ J ↔ x.val.fst = 0 := by
  rw [LinearMap.mem_ker, ← Subtype.val_inj, timesRadical_val]
  change radicalElem x.val.fst = (0 : A) ↔ _
  rw [← radicalElem.map_zero, radicalElem_injective.eq_iff]

private lemma range_timesRadical : LinearMap.range timesRadical = J := by
  ext x
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    apply mem_J.mpr
    rw [timesRadical_val]
    rfl
  · intro hx
    refine ⟨asRegular (inl (untwist x.val.snd)), Subtype.ext ?_⟩
    rw [timesRadical_val]
    exact (eq_radicalElem_of_fst_eq_zero (mem_J.mp hx)).symm

private lemma J_ne_bot : J ≠ ⊥ := by
  refine J.ne_bot_iff.mpr ⟨asRegular (radicalElem 1), mem_J.mpr rfl, ?_⟩
  intro h
  exact one_ne_zero (show (1 : F) = 0 from congrArg (fun x : P => untwist x.val.snd) h)

private lemma J_ne_top : J ≠ ⊤ := by
  intro h
  have hmem : asRegular (1 : A) ∈ J := by simp only [h, Submodule.mem_top]
  exact one_ne_zero (mem_J.mp hmem)

private lemma le_J_of_ne_top {S : Submodule Aᵐᵒᵖ P} (hS : S ≠ ⊤) : S ≤ J := by
  intro x hx
  apply mem_J.mpr
  by_contra hn
  obtain ⟨u, hu⟩ := isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hn)
  apply hS
  apply Submodule.eq_top_iff'.mpr
  intro y
  have hxy : op ((↑u⁻¹ : A) * y.val) • x = y := by
    apply Subtype.ext
    change x.val * ((↑u⁻¹ : A) * y.val) = y.val
    rw [← hu, ← mul_assoc, Units.mul_inv, one_mul]
  exact hxy ▸ S.smul_mem _ hx

private lemma J_le_of_ne_bot {S : Submodule Aᵐᵒᵖ P} (hS : S ≠ ⊥) (hSJ : S ≤ J) :
    J ≤ S := by
  obtain ⟨x, hx, hx0⟩ := S.ne_bot_iff.mp hS
  have hxr := eq_radicalElem_of_fst_eq_zero (mem_J.mp (hSJ hx))
  have hxsnd : untwist x.val.snd ≠ 0 := by
    intro he
    apply hx0
    apply Subtype.ext
    rw [hxr, he, map_zero]
    rfl
  intro y hy
  let c := untwist y.val.snd / untwist x.val.snd
  have hxy : op (inl c : A) • x = y := by
    apply Subtype.ext
    change x.val * inl c = y.val
    calc
      x.val * inl c = radicalElem (untwist x.val.snd) * inl c := congrArg (· * inl c) hxr
      _ = radicalElem (c * untwist x.val.snd) := radicalElem_mul _ _
      _ = radicalElem (untwist y.val.snd) := congrArg radicalElem (div_mul_cancel₀ _ hxsnd)
      _ = y.val := (eq_radicalElem_of_fst_eq_zero (mem_J.mp hy)).symm
  exact hxy ▸ S.smul_mem _ hx

private lemma socle_eq_J : socle Aᵐᵒᵖ P = J := by
  have hJ : IsAtom J := isAtom_iff_le_of_ge.mpr ⟨J_ne_bot, fun _ => J_le_of_ne_bot⟩
  rw [socle]
  refine le_antisymm (sSup_le fun S hS => ?_) (le_sSup hJ)
  change IsAtom S at hS
  apply le_J_of_ne_top
  intro htop
  subst S
  exact J_ne_top ((hS.le_iff_eq J_ne_bot).mp le_top)

private lemma jacobson_eq_J : Module.jacobson Aᵐᵒᵖ P = J := by
  have hJ : IsCoatom J := isCoatom_iff_ge_of_le.mpr ⟨J_ne_top, fun _ h _ => le_J_of_ne_top h⟩
  rw [Module.jacobson]
  refine le_antisymm (sInf_le hJ) (le_sInf fun S hS => ?_)
  change IsCoatom S at hS
  exact ((hS.le_iff_eq J_ne_top).mp (le_J_of_ne_top hS.ne_top)).le

private lemma weakly_symmetric : IsWeaklySymmetric A := by
  intro e he
  obtain rfl : e = 1 := eq_one_of_primitive he
  rw [socle_eq_J, jacobson_eq_J]
  exact ⟨(timesRadical.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ range_timesRadical)).symm⟩

theorem OMA.solution : type_of% @OMA.S_mo_309652.main := by
  exact ⟨A, inferInstance, inferInstance, inferInstance, weakly_symmetric, not_symmetric⟩

end
