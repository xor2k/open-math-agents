import OMAStatements.S_mo_434953
import Mathlib

open OMA.S_mo_434953

namespace OMA.Mo434953

local instance group (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero x := (A.add_comm x A.zero).trans (A.zero_add x)
  neg_add_cancel := A.add_left_neg
  nsmul := @nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩
    (@nsmulRec A.Carrier ⟨A.zero⟩ ⟨A.add⟩)

private def hom {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

private theorem toFun_zero {A B : AbGroup} (f : AbHom A B) :
    f.toFun A.zero = B.zero :=
  map_zero (hom f)

private theorem toFun_sub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (abSub x y) = abSub (f.toFun x) (f.toFun y) :=
  map_sub (hom f) x y

variable {RI : RealWithInt} (D : SphereBundleData RI)

private def corrected : AbHom D.C2n1S RI.R where
  toFun y := abSub (D.Q.toFun y) (RI.iota.toFun (D.u.toFun y))
  map_add x y := by
    simp only [D.Q.map_add, D.u.map_add, RI.iota.map_add]
    change (_ + _ : RI.R.Carrier) - (_ + _) = (_ - _) + (_ - _)
    abel

private theorem section_eval (y : D.C2n1S.Carrier) (hy : D.d1S.toFun y = D.C2n2S.zero) :
    (liftT1 D).toFun (D.pi1.toFun y) = (corrected D).toFun y := by
  let s := D.s1.toFun (D.pi1.toFun y)
  have hs : D.d1S.toFun s = D.C2n2S.zero := by
    apply D.s1_cycle
    rw [← D.pi_comm1, hy, toFun_zero]
  have hv : (corrected D).toFun (abSub s y) = RI.R.zero := by
    have h₁ : D.d1S.toFun (abSub s y) = D.C2n2S.zero := by
      rw [toFun_sub, hs, hy]
      exact sub_self _
    have h₂ : D.pi1.toFun (abSub s y) = D.C2n1M.zero := by
      rw [toFun_sub, show D.pi1.toFun s = D.pi1.toFun y from D.pi1_s1 _]
      exact sub_self _
    change abSub (D.Q.toFun (abSub s y)) _ = _
    rw [D.fiber_norm _ h₁ h₂]
    exact sub_self _
  rw [toFun_sub] at hv
  exact sub_eq_zero.mp hv

private theorem boundary_eval (w : D.C2nM.Carrier) :
    (liftT1 D).toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun (D.e.toFun w)) := by
  obtain ⟨τ, hτ⟩ := D.pi2_surj w
  rw [← hτ, ← D.pi_comm2, section_eval D _ (D.dS_sq τ)]
  change abSub (D.Q.toFun (D.d2S.toFun τ)) (RI.iota.toFun (D.u.toFun (D.d2S.toFun τ))) = _
  rw [D.dQ_eq_piP, D.du_eq_pie]

private theorem raw_eq (z : D.C2n1M.Carrier) (y : D.C2n1S.Carrier) (w : D.C2nM.Carrier)
    (hy : D.d1S.toFun y = D.C2n2S.zero)
    (hz : z = D.C2n1M.add (D.pi1.toFun y) (D.d2M.toFun w)) :
    csRaw D y w = RI.R.add ((liftT1 D).toFun z)
      (RI.iota.toFun (D.u.toFun y + D.e.toFun w)) := by
  rw [hz, (liftT1 D).map_add, section_eval D y hy, boundary_eval D w]
  change (_ + _ : RI.R.Carrier) = ((_ - _) + (_ - _)) + RI.iota.toFun (intGroup.add _ _)
  rw [RI.iota.map_add]
  change (_ + _ : RI.R.Carrier) = ((_ - _) + (_ - _)) + (_ + _)
  abel

private theorem offsets (RI : RealWithInt) (x : RI.R.Carrier) (a b : Int) :
    ModInt RI (RI.R.add x (RI.iota.toFun a)) (RI.R.add x (RI.iota.toFun b)) := by
  refine ⟨a - b, ?_⟩
  change abSub _ _ = RI.iota.toFun (abSub (A := intGroup) a b)
  rw [toFun_sub RI.iota a b]
  change (x + _ : RI.R.Carrier) - (x + _) = _ - _
  abel

private theorem lift_zero_eq (z : D.C2n1M.Carrier) :
    (liftT0 D).toFun z = RI.R.add ((liftT1 D).toFun z) (RI.iota.toFun (D.u.toFun (D.s1.toFun z))) := by
  change _ = ((_ - _) + _ : RI.R.Carrier)
  abel

private theorem boundary_zero (w : D.C2nM.Carrier) :
    (liftT0 D).toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun ((cocycleC0 D).toFun w)) := by
  rw [lift_zero_eq, boundary_eval]
  change (_ - _ : RI.R.Carrier) + _ = _ - RI.iota.toFun (abSub _ _)
  rw [toFun_sub]
  change (_ - _ : RI.R.Carrier) + _ = _ - (_ - _)
  abel

private theorem cocycle_zero : IntCohomologous D.d2M (cocycleC0 D) D.e := by
  refine ⟨⟨fun z => -(D.u.toFun (D.s1.toFun z)), ?_⟩, ?_⟩
  · intro x y
    rw [D.s1.map_add, D.u.map_add]
    change -((_ + _) : Int) = -_ + -_
    omega
  · intro w
    change ((_ - _) : Int) - _ = -_
    omega

private theorem independent (T : AbHom D.C2n1M RI.R) (c : AbHom D.C2nM intGroup)
    (diffInt : D.C2n1M.Carrier → Int)
    (hdiff : ∀ z, D.d1M.toFun z = D.C2n2M.zero →
      abSub (T.toFun z) ((liftT1 D).toFun z) = RI.iota.toFun (diffInt z))
    (hT : ∀ w, T.toFun (D.d2M.toFun w) = abSub (D.P.toFun w) (RI.iota.toFun (c.toFun w))) :
    IntCohomologous D.d2M c D.e := by
  let r := D.cycleRetract
  have hk (x : D.C2n1M.Carrier) :
      RI.iota.toFun (-(diffInt (r.toFun x))) =
        abSub ((liftT1 D).toFun (r.toFun x)) (T.toFun (r.toFun x)) := by
    rw [show -(diffInt (r.toFun x)) = abSub (A := intGroup) intGroup.zero (diffInt (r.toFun x)) by
      change -_ = 0 - (_ : Int)
      omega, toFun_sub RI.iota intGroup.zero (diffInt (r.toFun x)),
        toFun_zero RI.iota, ← hdiff _ (D.retract_cycle x)]
    change (0 : RI.R.Carrier) - (_ - _) = _ - _
    abel
  refine ⟨⟨fun x => -(diffInt (r.toFun x)), ?_⟩, ?_⟩
  · intro x y
    apply RI.iota_inj
    rw [RI.iota.map_add (-(diffInt (r.toFun x))) (-(diffInt (r.toFun y))), hk, hk, hk]
    rw [r.map_add, (liftT1 D).map_add, T.map_add]
    change (_ + _ : RI.R.Carrier) - (_ + _) = (_ - _) + (_ - _)
    abel
  · intro w
    apply RI.iota_inj
    change RI.iota.toFun (abSub _ _) = RI.iota.toFun (-(diffInt (r.toFun (D.d2M.toFun w))))
    rw [toFun_sub, hk, D.retract_id_on_cycle _ (D.dM_sq w), boundary_eval, hT]
    change (_ - _ : RI.R.Carrier) = (_ - _) - (_ - _)
    abel

private def packed (A : Type) [AddCommGroup A] : AbGroup where
  Carrier := A
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel

private def identity (A : AbGroup) : AbHom A A :=
  ⟨id, fun _ _ => rfl⟩

private def zeroHom (A B : AbGroup) : AbHom A B :=
  ⟨fun _ => B.zero, fun _ _ => (B.zero_add B.zero).symm⟩

private def double : AbHom intGroup intGroup :=
  ⟨fun x : Int => 2 * x, fun (x y : Int) => by
    change 2 * (x + y) = 2 * x + 2 * y
    omega⟩

private def witnessRI : RealWithInt where
  R := intGroup
  iota := double
  iota_inj m n h := by
    change 2 * m = 2 * n at h
    omega

private def pairGroup : AbGroup := packed (Int × Int)

private def witnessData : SphereBundleData witnessRI where
  C2nM := intGroup
  C2n1M := intGroup
  C2n2M := intGroup
  d2M := zeroHom _ _
  d1M := zeroHom _ _
  dM_sq _ := rfl
  C2nS := intGroup
  C2n1S := pairGroup
  C2n2S := intGroup
  d2S := ⟨fun x => (0, x), fun _ _ => rfl⟩
  d1S := zeroHom _ _
  dS_sq _ := rfl
  pi2 := identity _
  pi1 := ⟨Prod.fst, fun _ _ => rfl⟩
  pi0 := identity _
  pi_comm2 _ := rfl
  pi_comm1 _ := rfl
  Q := ⟨fun x : Int × Int => x.1 + 2 * x.2, fun (a, b) (c, d) => by
    change (a + c) + 2 * (b + d) = (a + 2 * b) + (c + 2 * d)
    omega⟩
  P := double
  dQ_eq_piP (x : Int) := by
    change 0 + 2 * x = 2 * x
    omega
  u := ⟨Prod.snd, fun _ _ => rfl⟩
  e := identity _
  du_eq_pie _ := rfl
  fiber_norm (v : Int × Int) _ hv := by
    change v.1 = 0 at hv
    change v.1 + 2 * v.2 = 2 * v.2
    omega
  s1 := ⟨fun x => (x, 0), fun _ _ => rfl⟩
  pi1_s1 _ := rfl
  s1_cycle _ _ := rfl
  pi2_surj w := ⟨w, rfl⟩
  cycleRetract := identity _
  retract_cycle _ := rfl
  retract_id_on_cycle _ _ := rfl

end OMA.Mo434953

open OMA.Mo434953 in
theorem OMA.solution : type_of% @OMA.S_mo_434953.main := by
  constructor
  · intro RI D
    refine ⟨?_, ?_, ⟨?_, boundary_eval D⟩, ⟨?_, boundary_zero D, cocycle_zero D⟩,
      independent D⟩
    · intro z hz
      refine ⟨D.s1.toFun z, D.C2nM.zero, D.s1_cycle z hz, ?_⟩
      rw [D.pi1_s1, toFun_zero]
      exact ((D.C2n1M.add_comm z _).trans (D.C2n1M.zero_add z)).symm
    · intro z y₁ y₂ w₁ w₂ hy₁ hy₂ hz₁ hz₂
      rw [raw_eq D z y₁ w₁ hy₁ hz₁, raw_eq D z y₂ w₂ hy₂ hz₂]
      exact offsets RI _ _ _
    · intro z y w _ hy hz
      rw [raw_eq D z y w hy hz]
      have hzero : RI.R.add ((liftT1 D).toFun z) (RI.iota.toFun intGroup.zero) =
          (liftT1 D).toFun z := by
        rw [toFun_zero]
        exact (RI.R.add_comm _ _).trans (RI.R.zero_add _)
      have h := offsets RI ((liftT1 D).toFun z) 0 (intGroup.add (D.u.toFun y) (D.e.toFun w))
      change ModInt RI (RI.R.add ((liftT1 D).toFun z) (RI.iota.toFun intGroup.zero)) _ at h
      rw [hzero] at h
      exact h
    · intro z y w _ hy hz
      rw [lift_zero_eq, raw_eq D z y w hy hz]
      exact offsets RI _ _ _
  · refine ⟨witnessRI, witnessData, (1 : Int), (1 : Int), ?_, rfl, ?_⟩
    · change (1 : Int) ≠ 0
      decide
    · rintro ⟨k, hk⟩
      change (1 : Int) = 2 * k at hk
      omega
