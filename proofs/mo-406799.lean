import OMAStatements.S_mo_406799
import Mathlib.GroupTheory.HNNExtension
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

namespace OMA.S_mo_406799Proof

open OMA.S_mo_406799

private lemma rel_one {X : Type*} {R : Set (FreeGroup X)} {w : FreeGroup X}
    (hw : w ∈ R) : PresentedGroup.mk R w = 1 :=
  PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hw)

private lemma lift_mk {X G : Type*} [Group G] {R : Set (FreeGroup X)} {f : X → G}
    (hf : ∀ w ∈ R, FreeGroup.lift f w = 1) (w : FreeGroup X) :
    PresentedGroup.toGroup hf (PresentedGroup.mk R w) = FreeGroup.lift f w := rfl

section HNN

variable {H : Type*} [Group H] {A B : Subgroup H} (φ : A ≃* B)

private lemma incl_mul (x y : H) :
    PresentedGroup.of (rels := hnnRels H A B φ) (some x) *
      PresentedGroup.of (some y) = PresentedGroup.of (some (x * y)) := by
  apply mul_inv_eq_one.mp
  have hw : FreeGroup.of (some x) * FreeGroup.of (some y) *
      (FreeGroup.of (some (x * y)))⁻¹ ∈ hnnRels H A B φ :=
    Or.inl ⟨x, y, rfl⟩
  simpa only [PresentedGroup.of, map_mul, map_inv] using rel_one hw

private def incl : H →* HNNGroup H A B φ where
  toFun x := PresentedGroup.of (some x)
  map_one' := mul_eq_left.mp (by simpa only [mul_one] using incl_mul φ 1 1)
  map_mul' x y := (incl_mul φ x y).symm

private lemma stable_conj (a : A) :
    hnnStable φ * incl φ a.val * (hnnStable φ)⁻¹ = incl φ (φ a).val := by
  apply mul_inv_eq_one.mp
  have hw : FreeGroup.of none * FreeGroup.of (some a.val) *
      (FreeGroup.of none)⁻¹ * (FreeGroup.of (some (φ a).val))⁻¹ ∈ hnnRels H A B φ :=
    Or.inr ⟨a, rfl⟩
  simpa only [hnnStable, incl, MonoidHom.coe_mk, OneHom.coe_mk, PresentedGroup.of,
    map_mul, map_inv] using rel_one hw

variable {G : Type*} [Group G]

private def hnnLift (f : H →* G) (t : G)
    (ht : ∀ a : A, t * f a.val * t⁻¹ = f (φ a).val) : HNNGroup H A B φ →* G :=
  PresentedGroup.toGroup (f := fun x => x.elim t f) (by
    rintro w (⟨x, y, rfl⟩ | ⟨a, rfl⟩)
    · simp [FreeGroup.lift_apply_of, map_mul, map_inv]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Option.elim, ht,
        mul_inv_cancel])

private lemma hnnLift_of (f : H →* G) (t : G) (ht) (x : Option H) :
    hnnLift φ f t ht (PresentedGroup.of x) = x.elim t f :=
  PresentedGroup.toGroup.of _

private lemma incl_injective : Function.Injective (incl φ) := by
  let f : H →* HNNExtension H A B φ := HNNExtension.of
  let t : HNNExtension H A B φ := HNNExtension.t
  have ht (a : A) : t * f a.val * t⁻¹ = f (φ a).val := by
    change HNNExtension.t * HNNExtension.of a.val * HNNExtension.t⁻¹ =
      HNNExtension.of (φ a).val
    rw [HNNExtension.t_mul_of]
    group
  intro x y heq
  apply HNNExtension.of_injective (φ := φ)
  have heq' := congrArg (hnnLift φ f t ht) heq
  change hnnLift φ f t ht (PresentedGroup.of (some x)) =
    hnnLift φ f t ht (PresentedGroup.of (some y)) at heq'
  simpa only [hnnLift_of, Option.elim] using heq'

end HNN

private lemma infinite_of_proj {G : Type*} [Group G] (f : G →* Multiplicative ℤ)
    {x : G} (hx : f x = Multiplicative.ofAdd 1) : HasInfiniteOrder x := by
  intro n hn h
  have he : f (x ^ n) = 1 := by rw [h, map_one]
  rw [map_zpow, hx] at he
  have hz : n • (1 : ℤ) = 0 := congrArg Multiplicative.toAdd he
  rw [zsmul_eq_mul, mul_one] at hz
  exact hn hz

private def cyclicMap {G : Type*} [Group G] (x : G) :
    Multiplicative ℤ →* Subgroup.closure ({x} : Set G) :=
  (zpowersHom G x).codRestrict _ (fun n =>
    Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_singleton x)) n.toAdd)

private noncomputable def cyclicEquiv {G : Type*} [Group G] {x : G}
    (hx : HasInfiniteOrder x) : Multiplicative ℤ ≃* Subgroup.closure ({x} : Set G) :=
  MulEquiv.ofBijective (cyclicMap x) ⟨by
    intro a b hab
    have hab' : x ^ a.toAdd = x ^ b.toAdd := congrArg Subtype.val hab
    have hd : x ^ (a.toAdd - b.toAdd) = 1 := by rw [zpow_sub, hab', mul_inv_cancel]
    have hz : a.toAdd - b.toAdd = 0 := by
      by_contra hn
      exact hx _ hn hd
    have he : a.toAdd = b.toAdd := sub_eq_zero.mp hz
    exact congrArg Multiplicative.ofAdd he, by
    rintro ⟨y, hy⟩
    rw [← Subgroup.zpowers_eq_closure] at hy
    obtain ⟨n, rfl⟩ := hy
    exact ⟨Multiplicative.ofAdd n, rfl⟩⟩

private lemma cyclicEquiv_gen {G : Type*} [Group G] {x : G} (hx : HasInfiniteOrder x) :
    cyclicEquiv hx (Multiplicative.ofAdd 1) = ⟨x, Subgroup.subset_closure rfl⟩ := by
  apply Subtype.ext
  change x ^ (1 : ℤ) = x
  exact zpow_one x

private def tail {G : Type*} [Group G] {g k : ℕ}
    (a b : Fin g → G) (c : Fin k → G) : G :=
  ((List.finRange g).map (fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹)).prod *
  ((List.finRange k).map c).prod

private lemma eval_cut_tail {G : Type*} [Group G] {g k : ℕ}
    (f : FreeGroup (CutGen g k) →* G) :
    f (cutTailWord g k) =
      tail (fun i => f (FreeGroup.of (.a i))) (fun i => f (FreeGroup.of (.b i)))
        (fun j => f (FreeGroup.of (.c j))) := by
  simp only [cutTailWord, tail, map_mul, map_list_prod, List.map_map, Function.comp_def,
    fgComm, map_inv]

private lemma eval_orb_tail {G : Type*} [Group G] {g k : ℕ}
    (f : FreeGroup (OrbGen g k) →* G) :
    f (orbTailWord g k) =
      tail (fun i => f (FreeGroup.of (.a i))) (fun i => f (FreeGroup.of (.b i)))
        (fun j => f (FreeGroup.of (.c j))) := by
  simp only [orbTailWord, tail, map_mul, map_list_prod, List.map_map, Function.comp_def,
    fgComm, map_inv]

section Orbifold

variable (g : ℕ) {k : ℕ} (m : Fin k → ℕ)

private abbrev Cut := CutOrbifoldGroup g k m
private abbrev Orb := OrbifoldGroup g k m

private abbrev uc := cutLeft g k m
private abbrev vc := cutRight g k m
private abbrev WC := PresentedGroup.mk (cutRels g k m) (cutTailWord g k)
private abbrev WO := PresentedGroup.mk (orbRels g k m) (orbTailWord g k)
private abbrev cg (x : CutGen g k) : Cut g m := PresentedGroup.of x
private abbrev og (x : OrbGen g k) : Orb g m := PresentedGroup.of x

private lemma cut_cone (j : Fin k) : cg g m (.c j) ^ m j = 1 := by
  have hw : FreeGroup.of (.c j) ^ m j ∈ cutRels g k m := ⟨j, rfl⟩
  simpa only [PresentedGroup.of, map_pow] using rel_one hw

private lemma orb_cone (j : Fin k) : og g m (.c j) ^ m j = 1 := by
  have hw : FreeGroup.of (.c j) ^ m j ∈ orbRels g k m := Or.inr ⟨j, rfl⟩
  simpa only [PresentedGroup.of, map_pow] using rel_one hw

private lemma orb_surface :
    og g m .a0 * og g m .b0 * (og g m .a0)⁻¹ * (og g m .b0)⁻¹ * WO g m = 1 := by
  have hw : fgComm (FreeGroup.of .a0) (FreeGroup.of .b0) * orbTailWord g k ∈
      orbRels g k m := Or.inl rfl
  simpa only [PresentedGroup.of, fgComm, map_mul, map_inv] using rel_one hw

private def projGen : CutGen g k → Multiplicative ℤ
  | .a0 => Multiplicative.ofAdd (-1)
  | _ => 1

private def proj : Cut g m →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := projGen g) (by
    rintro w ⟨j, rfl⟩
    simp [FreeGroup.lift_apply_of, projGen])

private lemma proj_left : proj g m (uc g m) = Multiplicative.ofAdd 1 := by
  change (proj g m (cg g m .a0))⁻¹ = _
  rw [proj, PresentedGroup.toGroup.of]
  rfl

private lemma proj_right : proj g m (vc g m) = Multiplicative.ofAdd 1 := by
  have ht : proj g m (WC g m) = 1 := by
    rw [proj, lift_mk, eval_cut_tail]
    simp [FreeGroup.lift_apply_of, projGen, tail]
  change proj g m (uc g m * (WC g m)⁻¹) = _
  rw [map_mul, map_inv, ht, inv_one, mul_one, proj_left]

private def cutOrb : Cut g m →* Orb g m :=
  PresentedGroup.toGroup (f := fun x => og g m (cutToOrbGen x)) (by
    rintro w ⟨j, rfl⟩
    simpa only [map_pow, FreeGroup.lift_apply_of, cutToOrbGen] using orb_cone g m j)

private lemma cutOrb_gen (x : CutGen g k) : cutOrb g m (cg g m x) = og g m (cutToOrbGen x) :=
  PresentedGroup.toGroup.of _

private lemma cutOrb_tail : cutOrb g m (WC g m) = WO g m := by
  change _ = PresentedGroup.mk _ _
  rw [cutOrb, lift_mk, eval_cut_tail, eval_orb_tail]
  simp only [FreeGroup.lift_apply_of, cutToOrbGen, og, PresentedGroup.of]

private lemma surface_iff {G : Type*} [Group G] (a b w : G) :
    a * b * a⁻¹ * b⁻¹ * w = 1 ↔ b * a⁻¹ * b⁻¹ = a⁻¹ * w⁻¹ := by
  constructor
  · intro h
    calc
      b * a⁻¹ * b⁻¹ = a⁻¹ * (a * b * a⁻¹ * b⁻¹ * w) * w⁻¹ := by group
      _ = a⁻¹ * w⁻¹ := by rw [h, mul_one]
  · intro h
    calc
      a * b * a⁻¹ * b⁻¹ * w = a * (b * a⁻¹ * b⁻¹) * w := by group
      _ = 1 := by rw [h]; group

variable (φ : Subgroup.closure ({uc g m} : Set (Cut g m)) ≃*
  Subgroup.closure ({vc g m} : Set (Cut g m)))

private abbrev Ext := HNNGroup (Cut g m) (Subgroup.closure {uc g m})
  (Subgroup.closure {vc g m}) φ

private def orbGen : OrbGen g k → Ext g m φ
  | .a0 => incl φ (cg g m .a0)
  | .b0 => hnnStable φ
  | .a i => incl φ (cg g m (.a i))
  | .b i => incl φ (cg g m (.b i))
  | .c j => incl φ (cg g m (.c j))

variable (hφ : (φ ⟨uc g m, Subgroup.subset_closure rfl⟩).val = vc g m)

private def orbExt : Orb g m →* Ext g m φ :=
  PresentedGroup.toGroup (f := orbGen g m φ) (by
    rintro w (rfl | ⟨j, rfl⟩)
    · have ht : FreeGroup.lift (orbGen g m φ) (orbTailWord g k) = incl φ (WC g m) := by
        change _ = ((incl φ).comp (PresentedGroup.mk (cutRels g k m))) (cutTailWord g k)
        rw [eval_orb_tail, eval_cut_tail]
        simp only [FreeGroup.lift_apply_of, orbGen, MonoidHom.comp_apply, cg,
          PresentedGroup.of]
      have hc := stable_conj φ ⟨uc g m, Subgroup.subset_closure rfl⟩
      change hnnStable φ * incl φ (uc g m) * (hnnStable φ)⁻¹ =
        incl φ (φ ⟨uc g m, Subgroup.subset_closure rfl⟩).val at hc
      rw [hφ] at hc
      change hnnStable φ * incl φ ((cg g m .a0)⁻¹) * (hnnStable φ)⁻¹ =
        incl φ ((cg g m .a0)⁻¹ * (WC g m)⁻¹) at hc
      simp only [map_mul, map_inv] at hc
      simpa only [fgComm, map_mul, map_inv, FreeGroup.lift_apply_of, orbGen, ht] using
        (surface_iff _ _ _).mpr hc
    · rw [map_pow, FreeGroup.lift_apply_of]
      change incl φ (cg g m (.c j)) ^ m j = 1
      rw [← map_pow, cut_cone, map_one])

private lemma orbExt_gen (x : OrbGen g k) : orbExt g m φ hφ (og g m x) = orbGen g m φ x :=
  PresentedGroup.toGroup.of _

private lemma orbExt_comp : (orbExt g m φ hφ).comp (cutOrb g m) = incl φ := by
  apply PresentedGroup.ext
  intro x
  change orbExt g m φ hφ (cutOrb g m (cg g m x)) = incl φ (cg g m x)
  rw [cutOrb_gen, orbExt_gen]
  cases x <;> rfl

include hφ in
private lemma cutOrb_conj (a : Subgroup.closure ({uc g m} : Set (Cut g m))) :
    og g m .b0 * cutOrb g m a.val * (og g m .b0)⁻¹ = cutOrb g m (φ a).val := by
  let U : Subgroup.closure ({uc g m} : Set (Cut g m)) := ⟨uc g m, Subgroup.subset_closure rfl⟩
  let f := (MulAut.conj (og g m .b0)).toMonoidHom.comp
    ((cutOrb g m).comp (Subgroup.closure ({uc g m} : Set (Cut g m))).subtype)
  let h := (cutOrb g m).comp ((Subgroup.closure ({vc g m} : Set (Cut g m))).subtype.comp
    φ.toMonoidHom)
  have hU : f U = h U := by
    change og g m .b0 * cutOrb g m (uc g m) * (og g m .b0)⁻¹ =
      cutOrb g m (φ ⟨uc g m, Subgroup.subset_closure rfl⟩).val
    rw [hφ]
    change _ * cutOrb g m ((cg g m .a0)⁻¹) * _ = cutOrb g m ((cg g m .a0)⁻¹ * (WC g m)⁻¹)
    simp only [map_mul, map_inv, cutOrb_gen, cutToOrbGen, cutOrb_tail]
    exact (surface_iff _ _ _).mp (orb_surface g m)
  have ha : a.val ∈ Subgroup.zpowers (uc g m) := by
    simpa only [Subgroup.zpowers_eq_closure] using a.property
  obtain ⟨n, hn⟩ := ha
  have ha' : U ^ n = a := Subtype.ext hn
  have hEq : f a = h a := by rw [← ha', map_zpow, map_zpow, hU]
  exact hEq

private def extOrb : Ext g m φ →* Orb g m :=
  hnnLift φ (cutOrb g m) (og g m .b0) (cutOrb_conj g m φ hφ)

private lemma extOrb_gen (x : Option (Cut g m)) :
    extOrb g m φ hφ (PresentedGroup.of x) = x.elim (og g m .b0) (cutOrb g m) :=
  hnnLift_of φ _ _ _ x

private lemma extOrb_comp : (extOrb g m φ hφ).comp (orbExt g m φ hφ) =
    MonoidHom.id (Orb g m) := by
  apply PresentedGroup.ext
  intro x
  change extOrb g m φ hφ (orbExt g m φ hφ (og g m x)) = og g m x
  rw [orbExt_gen]
  cases x <;> simp only [orbGen, incl, hnnStable, MonoidHom.coe_mk, OneHom.coe_mk,
    extOrb_gen, Option.elim, cutOrb_gen, cutToOrbGen]

private lemma orbExt_extOrb : (orbExt g m φ hφ).comp (extOrb g m φ hφ) =
    MonoidHom.id (Ext g m φ) := by
  apply PresentedGroup.ext
  intro x
  change orbExt g m φ hφ (extOrb g m φ hφ (PresentedGroup.of x)) = PresentedGroup.of x
  rw [extOrb_gen]
  cases x with
  | none => exact orbExt_gen g m φ hφ .b0
  | some h => exact DFunLike.congr_fun (orbExt_comp g m φ hφ) h

private def orbEquiv : Orb g m ≃* Ext g m φ where
  toFun := orbExt g m φ hφ
  invFun := extOrb g m φ hφ
  left_inv := DFunLike.congr_fun (extOrb_comp g m φ hφ)
  right_inv := DFunLike.congr_fun (orbExt_extOrb g m φ hφ)
  map_mul' := map_mul (orbExt g m φ hφ)

private def coneGen (j : Fin k) : CutGen g k → Multiplicative (ZMod (m j))
  | .c i => if i = j then Multiplicative.ofAdd 1 else 1
  | _ => 1

private def coneProj (j : Fin k) : Cut g m →* Multiplicative (ZMod (m j)) :=
  PresentedGroup.toGroup (f := coneGen g m j) (by
    rintro w ⟨i, rfl⟩
    simp only [map_pow, FreeGroup.lift_apply_of, coneGen]
    split_ifs with hi
    · subst i
      change m j • (1 : ZMod (m j)) = 0
      rw [nsmul_eq_mul, mul_one, ZMod.natCast_self]
    · exact one_pow _)

private lemma cut_cone_exact (j : Fin k) : HasExactOrder (cg g m (.c j)) (m j) := by
  refine ⟨cut_cone g m j, ?_⟩
  intro r hr hrm he
  have h : coneProj g m j (cg g m (.c j)) ^ r = 1 := by rw [← map_pow, he, map_one]
  rw [coneProj, PresentedGroup.toGroup.of] at h
  simp only [coneGen, ↓reduceIte] at h
  have hz : r • (1 : ZMod (m j)) = 0 := congrArg Multiplicative.toAdd h
  rw [nsmul_eq_mul, mul_one] at hz
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hrm, ZMod.val_zero] at hv
  omega

end Orbifold

end OMA.S_mo_406799Proof

open OMA.S_mo_406799 OMA.S_mo_406799Proof in
theorem OMA.solution : type_of% @OMA.S_mo_406799.main := by
  refine ⟨?_, ?_⟩
  · intro H _ A B φ
    exact ⟨incl φ, fun _ => rfl, incl_injective φ, stable_conj φ⟩
  · intro g k m hm
    dsimp only
    have hu : HasInfiniteOrder (uc g m) := infinite_of_proj (proj g m) (proj_left g m)
    have hv : HasInfiniteOrder (vc g m) := infinite_of_proj (proj g m) (proj_right g m)
    let φ := (cyclicEquiv hu).symm.trans (cyclicEquiv hv)
    have hφ : (φ ⟨uc g m, Subgroup.subset_closure rfl⟩).val = vc g m := by
      rw [← cyclicEquiv_gen hu]
      change (cyclicEquiv hv ((cyclicEquiv hu).symm (cyclicEquiv hu _))).val = _
      rw [MulEquiv.symm_apply_apply, cyclicEquiv_gen hv]
    let e := orbEquiv g m φ hφ
    have hcomp (h : Cut g m) : e (cutOrb g m h) = PresentedGroup.of (some h) :=
      DFunLike.congr_fun (orbExt_comp g m φ hφ) h
    have hi : Function.Injective (cutOrb g m) := by
      intro x y he
      apply incl_injective φ
      exact (hcomp x).symm.trans ((congrArg e he).trans (hcomp y))
    refine ⟨hu, hv, φ, cutOrb g m, e, hφ, cutOrb_gen g m, hi, hcomp, ?_, ?_⟩
    · exact orbExt_gen g m φ hφ .b0
    · intro j
      refine ⟨orb_cone g m j, ?_⟩
      intro r hr hrm he
      apply (cut_cone_exact g m j).2 r hr hrm
      apply hi
      simpa only [map_pow, map_one, cutOrb_gen, cutToOrbGen] using he
