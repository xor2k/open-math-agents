import OMAStatements.S_mo_414950
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

open OMA.S_mo_414950

namespace OMA.Mo414950

variable {k : FieldData}

private abbrev algRing (A : KAlg k) : Ring A.Carrier :=
  letI : Zero A.Carrier := ⟨A.zero⟩
  letI : One A.Carrier := ⟨A.one⟩
  letI : Add A.Carrier := ⟨A.add⟩
  letI : Neg A.Carrier := ⟨A.neg⟩
  letI : Mul A.Carrier := ⟨A.mul⟩
  Ring.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc
    A.one_mul A.mul_one A.left_distrib A.right_distrib

private abbrev fieldRing (k : FieldData) : CommRing k.Carrier :=
  { algRing (baseKAlg k) with mul_comm := k.mul_comm }

local instance (k : FieldData) : CommRing k.Carrier := fieldRing k
local instance (A : KAlg k) : Ring A.Carrier := algRing A

private def scalar (A : KAlg k) : k.Carrier →+* A.Carrier where
  toFun c := A.smul c A.one
  map_zero' := by
    have h := A.add_smul k.zero k.zero A.one
    rw [k.zero_add] at h
    change A.smul k.zero A.one = 0
    exact (add_eq_left.mp h.symm)
  map_one' := A.smul_one _
  map_add' c d := A.add_smul c d _
  map_mul' c d := by
    change A.smul (k.mul c d) A.one = A.mul (A.smul c A.one) (A.smul d A.one)
    rw [A.mul_smul_left, A.one_mul, A.smul_mul]

private abbrev algInst (A : KAlg k) : Algebra k.Carrier A.Carrier where
  smul := A.smul
  algebraMap := scalar A
  commutes' c a := by
    change A.mul (A.smul c A.one) a = A.mul a (A.smul c A.one)
    rw [A.mul_smul_left, A.mul_smul_right, A.one_mul, A.mul_one]
  smul_def' c a := by
    change A.smul c a = A.mul (A.smul c A.one) a
    rw [A.mul_smul_left, A.one_mul]

local instance (A : KAlg k) : Algebra k.Carrier A.Carrier := algInst A

private abbrev pack (k : FieldData) (T : Type) [Ring T] [Algebra k.Carrier T] : KAlg k where
  Carrier := T
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := mul_add
  right_distrib := add_mul
  smul_one := one_smul _
  smul_mul c d a := by
    change (c * d) • a = _
    simp only [Algebra.smul_def, map_mul, mul_assoc]
  smul_add := smul_add
  add_smul := add_smul
  mul_smul_left := smul_mul_assoc
  mul_smul_right := mul_smul_comm

private theorem hom_ext {A B : KAlg k} {f g : KAlgHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

private def asRingHom {A B : KAlg k} (f : KAlgHom A B) : A.Carrier →+* B.Carrier :=
  ⟨⟨⟨f.toFun, f.map_one⟩, f.map_mul⟩, f.map_zero, f.map_add⟩

private def asAlgHom {A B : KAlg k} (f : KAlgHom A B) : A.Carrier →ₐ[k.Carrier] B.Carrier where
  __ := asRingHom f
  commutes' c := by
    change f.toFun (A.smul c A.one) = B.smul c B.one
    rw [f.map_smul, f.map_one]

private theorem map_neg' {A B : KAlg k} (f : KAlgHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) :=
  map_neg (asRingHom f) x

private def freeSystem (k : FieldData) : FreeAlgSystem k where
  alg n := pack k (FreeAlgebra k.Carrier (Fin n))
  gen n := FreeAlgebra.ι k.Carrier
  lift A v :=
    let f := FreeAlgebra.lift k.Carrier v
    { toFun := fun x => f x
      map_zero := map_zero f
      map_one := map_one f
      map_add := map_add f
      map_mul := map_mul f
      map_smul := map_smul f }
  lift_gen A v i := congrFun (FreeAlgebra.ι_comp_lift v) i
  lift_unique {n} {A} f g h := by
    let cv := fun f : KAlgHom (pack k (FreeAlgebra k.Carrier (Fin n))) A =>
      ({
        toFun := f.toFun
        map_zero' := f.map_zero
        map_one' := f.map_one
        map_add' := f.map_add
        map_mul' := f.map_mul
        commutes' c := by
          show f.toFun (algebraMap k.Carrier (FreeAlgebra k.Carrier (Fin n)) c) = A.smul c A.one
          rw [Algebra.algebraMap_eq_smul_one]
          exact (f.map_smul c _).trans (congrArg (A.smul c) f.map_one)
      } : FreeAlgebra k.Carrier (Fin n) →ₐ[k.Carrier] A.Carrier)
    have hh : cv f = cv g := FreeAlgebra.hom_ext (funext h)
    exact hom_ext (fun x => DFunLike.congr_fun hh x)

private def rel (A : KAlg k) (p : A.Carrier → A.Carrier → Prop) : RingCon A.Carrier :=
  sInf {c | ∀ x y, p x y → c x y}

private abbrev quotient (A : KAlg k) (p : A.Carrier → A.Carrier → Prop) : KAlg k :=
  pack k (rel A p).Quotient

private def proj (A : KAlg k) (p : A.Carrier → A.Carrier → Prop) : KAlgHom A (quotient A p) where
  toFun := fun x => (rel A p).mk' x
  map_zero := map_zero _
  map_one := map_one _
  map_add := map_add _
  map_mul := map_mul _
  map_smul _ _ := rfl

private theorem proj_surj (A : KAlg k) (p : A.Carrier → A.Carrier → Prop) :
    Function.Surjective (proj A p).toFun :=
  (rel A p).mk'_surjective

private theorem proj_eq (A : KAlg k) (p : A.Carrier → A.Carrier → Prop)
    {x y : A.Carrier} (h : p x y) : (proj A p).toFun x = (proj A p).toFun y :=
  Quotient.sound (show ∀ c ∈ {c : RingCon A.Carrier | ∀ x y, p x y → c x y}, c x y from
    fun _ hc => hc x y h)

private def factor {A B : KAlg k} {p : A.Carrier → A.Carrier → Prop}
    (f : KAlgHom A B) (h : ∀ x y, p x y → f.toFun x = f.toFun y) :
    KAlgHom (quotient A p) B := by
  let g := (rel A p).lift (asRingHom f) (sInf_le (show RingCon.ker (asRingHom f) ∈
    {c | ∀ x y, p x y → c x y} from h))
  exact {
    toFun := fun x => g x
    map_zero := map_zero g
    map_one := map_one g
    map_add := map_add g
    map_mul := map_mul g
    map_smul := fun c z => by
      obtain ⟨x, rfl⟩ := proj_surj A p z
      exact f.map_smul c x }

private def trivialQuotient {A : KAlg k} {p : A.Carrier → A.Carrier → Prop}
    (h : ∀ x y, p x y → x = y) : KAlgIso (quotient A p) A where
  toHom := factor (KAlgHom.id A) h
  invHom := proj A p
  left_inv z := by obtain ⟨x, rfl⟩ := proj_surj A p z; rfl
  right_inv _ := rfl

private def degreeZero (R : DGAlgLe0 k) : KAlg k where
  Carrier := R.Carrier 0
  zero := R.zero 0
  one := R.one
  add := R.add 0
  neg := R.neg 0
  mul := R.mul 0 0
  smul := R.smul 0
  add_assoc := R.add_assoc 0
  zero_add := R.zero_add 0
  add_left_neg := R.add_left_neg 0
  add_comm := R.add_comm 0
  mul_assoc := R.mul_assoc 0 0 0
  one_mul := R.one_mul 0
  mul_one := R.mul_one 0
  left_distrib := R.left_distrib 0 0
  right_distrib := R.right_distrib 0 0
  smul_one := R.smul_one 0
  smul_mul := R.smul_mul 0
  smul_add := R.smul_add 0
  add_smul := R.add_smul 0
  mul_smul_left := R.mul_smul_left 0 0
  mul_smul_right := R.mul_smul_right 0 0

private def restrict {R : DGAlgLe0 k} {A : KAlg k}
    (f : DGAlgLe0Hom R (iotaAlg k A)) : KAlgHom (degreeZero R) A where
  toFun := f.map 0
  map_zero := f.map_zero 0
  map_one := f.map_one
  map_add := f.map_add 0
  map_mul := f.map_mul 0 0
  map_smul := f.map_smul 0

private theorem kills_d {R : DGAlgLe0 k} {A : KAlg k}
    (f : DGAlgLe0Hom R (iotaAlg k A)) (x : R.Carrier 1) :
    (restrict f).toFun (R.d 0 x) = A.zero :=
  f.map_d 0 x

private def extend {R : DGAlgLe0 k} {A : KAlg k}
    (f : KAlgHom (degreeZero R) A) (hf : ∀ x, f.toFun (R.d 0 x) = A.zero) :
    DGAlgLe0Hom R (iotaAlg k A) where
  map
    | 0, x => f.toFun x
    | _ + 1, _ => PUnit.unit
  map_zero
    | 0 => f.map_zero
    | _ + 1 => rfl
  map_add
    | 0, x, y => f.map_add x y
    | _ + 1, _, _ => rfl
  map_smul
    | 0, c, x => f.map_smul c x
    | _ + 1, _, _ => rfl
  map_d
    | 0, x => hf x
    | _ + 1, _ => rfl
  map_one := f.map_one
  map_mul
    | 0, 0, x, y => f.map_mul x y
    | 0, _ + 1, _, _ => rfl
    | _ + 1, 0, _, _ => rfl
    | _ + 1, _ + 1, _, _ => rfl

private theorem dg_ext {R : DGAlgLe0 k} {A : KAlg k}
    {f g : DGAlgLe0Hom R (iotaAlg k A)} (h : ∀ x, f.map 0 x = g.map 0 x) : f = g := by
  have hh : f.map = g.map := funext fun n => funext fun x => by
    cases n with
    | zero => exact h x
    | succ n => rfl
  cases f with
  | mk f =>
    cases g with
    | mk g =>
      cases f
      cases g
      cases hh
      rfl

private def dRel (R : DGAlgLe0 k) (x y : (degreeZero R).Carrier) : Prop :=
  ∃ z : R.Carrier 1, x = R.d 0 z ∧ y = R.zero 0

private def reflectDG (R : DGAlgLe0 k) : KAlg k := quotient (degreeZero R) (dRel R)

private def reflectUnit (R : DGAlgLe0 k) : DGAlgLe0Hom R (iotaAlg k (reflectDG R)) :=
  extend (proj (degreeZero R) (dRel R))
    (fun z => (proj_eq _ _ ⟨z, rfl, rfl⟩).trans (proj (degreeZero R) (dRel R)).map_zero)

private theorem reflectDG_spec (R : DGAlgLe0 k) (A : KAlg k)
    (f : DGAlgLe0Hom R (iotaAlg k A)) :
    ∃! g : KAlgHom (reflectDG R) A,
      ∀ n x, (iotaHom g).map n ((reflectUnit R).map n x) = f.map n x := by
  let g := factor (p := dRel R) (restrict f) (by
    rintro x y ⟨z, rfl, rfl⟩
    exact (kills_d f z).trans (f.map_zero 0).symm)
  refine ⟨g, ?_, ?_⟩
  · intro n x
    cases n <;> rfl
  · intro u hu
    apply hom_ext
    intro x
    obtain ⟨z, rfl⟩ := proj_surj (degreeZero R) (dRel R) x
    exact hu 0 z

private def reflectIota (A : KAlg k) : KAlgIso (reflectDG (iotaAlg k A)) A :=
  trivialQuotient (by rintro x y ⟨z, rfl, rfl⟩; rfl)

private def pairAlg (A B : KAlg k) : KAlg k where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  one := (A.one, B.one)
  add a b := (A.add a.1 b.1, B.add a.2 b.2)
  neg a := (A.neg a.1, B.neg a.2)
  mul a b := (A.mul a.1 b.1, B.mul a.2 b.2)
  smul a b := (A.smul a b.1, B.smul a b.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_left_neg _ := Prod.ext (A.add_left_neg _) (B.add_left_neg _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
  mul_assoc _ _ _ := Prod.ext (A.mul_assoc _ _ _) (B.mul_assoc _ _ _)
  one_mul _ := Prod.ext (A.one_mul _) (B.one_mul _)
  mul_one _ := Prod.ext (A.mul_one _) (B.mul_one _)
  left_distrib _ _ _ := Prod.ext (A.left_distrib _ _ _) (B.left_distrib _ _ _)
  right_distrib _ _ _ := Prod.ext (A.right_distrib _ _ _) (B.right_distrib _ _ _)
  smul_one _ := Prod.ext (A.smul_one _) (B.smul_one _)
  smul_mul _ _ _ := Prod.ext (A.smul_mul _ _ _) (B.smul_mul _ _ _)
  smul_add _ _ _ := Prod.ext (A.smul_add _ _ _) (B.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (A.add_smul _ _ _) (B.add_smul _ _ _)
  mul_smul_left _ _ _ := Prod.ext (A.mul_smul_left _ _ _) (B.mul_smul_left _ _ _)
  mul_smul_right _ _ _ := Prod.ext (A.mul_smul_right _ _ _) (B.mul_smul_right _ _ _)

private def fstHom (A B : KAlg k) : KAlgHom (pairAlg A B) A :=
  ⟨Prod.fst, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private def sndHom (A B : KAlg k) : KAlgHom (pairAlg A B) B :=
  ⟨Prod.snd, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem productDG (A B : KAlg k) :
    ∃ (P : KAlg k) (p₁ : KAlgHom P A) (p₂ : KAlgHom P B),
      ∀ (R : DGAlgLe0 k) (f : DGAlgLe0Hom R (iotaAlg k A)) (g : DGAlgLe0Hom R (iotaAlg k B)),
        ∃! h : DGAlgLe0Hom R (iotaAlg k P),
          (∀ n x, (iotaHom p₁).map n (h.map n x) = f.map n x) ∧
          (∀ n x, (iotaHom p₂).map n (h.map n x) = g.map n x) := by
  refine ⟨pairAlg A B, fstHom A B, sndHom A B, ?_⟩
  intro R f g
  let h : KAlgHom (degreeZero R) (pairAlg A B) :=
    ⟨fun x => (f.map 0 x, g.map 0 x), Prod.ext (f.map_zero 0) (g.map_zero 0),
      Prod.ext f.map_one g.map_one,
      fun x y => Prod.ext (f.map_add 0 x y) (g.map_add 0 x y),
      fun x y => Prod.ext (f.map_mul 0 0 x y) (g.map_mul 0 0 x y),
      fun c x => Prod.ext (f.map_smul 0 c x) (g.map_smul 0 c x)⟩
  refine ⟨extend h (fun x => Prod.ext (kills_d f x) (kills_d g x)), ⟨?_, ?_⟩, ?_⟩
  · intro n x; cases n <;> rfl
  · intro n x; cases n <;> rfl
  · intro u hu
    exact dg_ext (fun x => Prod.ext (hu.1 0 x) (hu.2 0 x))

private def equalAlg {A B : KAlg k} (u v : KAlgHom A B) : KAlg k where
  Carrier := {x : A.Carrier // u.toFun x = v.toFun x}
  zero := ⟨A.zero, by rw [u.map_zero, v.map_zero]⟩
  one := ⟨A.one, by rw [u.map_one, v.map_one]⟩
  add a b := ⟨A.add a.1 b.1, by rw [u.map_add, v.map_add, a.2, b.2]⟩
  neg a := ⟨A.neg a.1, by rw [map_neg' u, map_neg' v, a.2]⟩
  mul a b := ⟨A.mul a.1 b.1, by rw [u.map_mul, v.map_mul, a.2, b.2]⟩
  smul a b := ⟨A.smul a b.1, by rw [u.map_smul, v.map_smul, b.2]⟩
  add_assoc _ _ _ := Subtype.ext (A.add_assoc _ _ _)
  zero_add _ := Subtype.ext (A.zero_add _)
  add_left_neg _ := Subtype.ext (A.add_left_neg _)
  add_comm _ _ := Subtype.ext (A.add_comm _ _)
  mul_assoc _ _ _ := Subtype.ext (A.mul_assoc _ _ _)
  one_mul _ := Subtype.ext (A.one_mul _)
  mul_one _ := Subtype.ext (A.mul_one _)
  left_distrib _ _ _ := Subtype.ext (A.left_distrib _ _ _)
  right_distrib _ _ _ := Subtype.ext (A.right_distrib _ _ _)
  smul_one _ := Subtype.ext (A.smul_one _)
  smul_mul _ _ _ := Subtype.ext (A.smul_mul _ _ _)
  smul_add _ _ _ := Subtype.ext (A.smul_add _ _ _)
  add_smul _ _ _ := Subtype.ext (A.add_smul _ _ _)
  mul_smul_left _ _ _ := Subtype.ext (A.mul_smul_left _ _ _)
  mul_smul_right _ _ _ := Subtype.ext (A.mul_smul_right _ _ _)

private def equalHom {A B : KAlg k} (u v : KAlgHom A B) : KAlgHom (equalAlg u v) A :=
  ⟨Subtype.val, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem equalizerDG (A B : KAlg k) (u v : KAlgHom A B) :
    ∃ (E : KAlg k) (e : KAlgHom E A),
      (∀ x, u.toFun (e.toFun x) = v.toFun (e.toFun x)) ∧
      (∀ (R : DGAlgLe0 k) (h : DGAlgLe0Hom R (iotaAlg k A)),
        (∀ n x, (iotaHom u).map n (h.map n x) = (iotaHom v).map n (h.map n x)) →
        ∃! t : DGAlgLe0Hom R (iotaAlg k E),
          ∀ n x, (iotaHom e).map n (t.map n x) = h.map n x) := by
  refine ⟨equalAlg u v, equalHom u v, fun x => x.2, ?_⟩
  intro R h hh
  let t : KAlgHom (degreeZero R) (equalAlg u v) :=
    ⟨fun x => ⟨h.map 0 x, hh 0 x⟩, Subtype.ext (h.map_zero 0), Subtype.ext h.map_one,
      fun x y => Subtype.ext (h.map_add 0 x y), fun x y => Subtype.ext (h.map_mul 0 0 x y),
      fun c x => Subtype.ext (h.map_smul 0 c x)⟩
  refine ⟨extend t (fun x => Subtype.ext (kills_d h x)), ?_, ?_⟩
  · intro n x; cases n <;> rfl
  · intro s hs
    exact dg_ext (fun x => Subtype.ext (hs 0 x))

private def graded (k : FieldData) : DGAlgLe0 k where
  Carrier _ := k.Carrier
  zero _ := k.zero
  add _ := k.add
  neg _ := k.neg
  smul _ := k.mul
  add_assoc _ := k.add_assoc
  zero_add _ := k.zero_add
  add_left_neg _ := k.add_left_neg
  add_comm _ := k.add_comm
  smul_one _ := k.one_mul
  smul_mul _ := k.mul_assoc
  smul_add _ := k.left_distrib
  add_smul _ := (baseKAlg k).add_smul
  d _ _ := k.zero
  d_zero _ := rfl
  d_add _ _ _ := (k.zero_add _).symm
  d_smul _ c _ := (mul_zero c).symm
  d_comp _ _ := rfl
  one := k.one
  mul _ _ := k.mul
  mul_assoc _ _ _ := k.mul_assoc
  one_mul _ := k.one_mul
  mul_one _ := (baseKAlg k).mul_one
  left_distrib _ _ := k.left_distrib
  right_distrib _ _ := (baseKAlg k).right_distrib
  mul_smul_left _ _ := k.mul_assoc
  mul_smul_right _ _ := (baseKAlg k).mul_smul_right
  leibniz_right0 _ _ b := (zero_mul b).symm
  leibniz_left0 _ a _ := (mul_zero a).symm
  leibniz_pos p q a b := by
    change (0 : k.Carrier) = 0 * b + (if (p + 1) % 2 = 0 then a * 0 else -(a * 0))
    simp

private theorem gradedNonzero (k : FieldData) : HasNonzeroNegCohom (graded k).toChLe0 0 :=
  ⟨k.one, rfl, fun ⟨_, h⟩ => k.zero_ne_one h⟩

private theorem gradedOut (A : KAlg k) (f : DGAlgLe0Hom (graded k) (iotaAlg k A)) :
    ¬ IsQuasiIso f.toChLe0Hom := by
  intro hf
  obtain ⟨x, hx, hn⟩ := gradedNonzero k
  exact hn (hf.2.2.2 0 x hx ⟨PUnit.unit, rfl⟩)

private theorem gradedIn (A : KAlg k) (f : DGAlgLe0Hom (iotaAlg k A) (graded k)) :
    ¬ IsQuasiIso f.toChLe0Hom := by
  intro hf
  obtain ⟨x, _, ⟨y, hy⟩⟩ := hf.2.2.1 0 k.one rfl
  have hx : f.map 1 x = k.zero := f.map_zero 1
  change k.zero = k.add (f.map 1 x) (k.neg k.one) at hy
  rw [hx, k.zero_add] at hy
  exact k.zero_ne_one (neg_eq_zero.mp hy.symm).symm

private theorem baseHomUnique {R : KAlg k} (f g : KAlgHom (baseKAlg k) R) : f = g := by
  apply hom_ext
  intro c
  change k.Carrier at c
  have h : (baseKAlg k).smul c (baseKAlg k).one = c := (baseKAlg k).mul_one c
  rw [← h, f.map_smul, g.map_smul, f.map_one, g.map_one]

private theorem yonedaObstruction (R : KAlg k) :
    ¬ Nonempty (AlgPShIso (algPShCoprod (yonedaAlg k (baseKAlg k)) (yonedaAlg k (baseKAlg k)))
      (yonedaAlg k R)) := by
  rintro ⟨e⟩
  let A := baseKAlg k
  let f := KAlgHom.id A
  have h := baseHomUnique (e.toFun A (Sum.inl f)) (e.toFun A (Sum.inr f))
  have hh : Sum.inl f = Sum.inr f :=
    (e.left_inv A (Sum.inl f)).symm.trans
      ((congrArg (e.invFun A) h).trans (e.left_inv A (Sum.inr f)))
  cases hh

private theorem enrichment (A B : KAlg k) (hn : B.zero ≠ B.one) :
    (¬ ∃ f : KAlgHom A B, ∀ a, f.toFun a = B.zero) ∧
    (∀ f g : KAlgHom A B, ¬ ∃ h : KAlgHom A B,
      ∀ a, h.toFun a = B.add (f.toFun a) (g.toFun a)) := by
  constructor
  · rintro ⟨f, hf⟩
    exact hn ((hf A.one).symm.trans f.map_one)
  · rintro f g ⟨h, hh⟩
    have H := hh A.one
    rw [h.map_one, f.map_one, g.map_one] at H
    exact hn (add_eq_left.mp H.symm).symm

section Lawvere

variable {F : FreeAlgSystem k}

private abbrev represent (F : FreeAlgSystem k) (A : KAlg k) : ProdPresPSh F where
  Obj n := KAlgHom (F.alg n) A
  map f g := KAlgHom.comp g f
  map_id _ _ := rfl
  map_comp _ _ _ := rfl
  equivFin n :=
    { toFun := fun f i => KAlgHom.comp f (F.coordHom n i)
      invFun := fun v => F.lift A (fun i => (v i).toFun (F.gen 1 0))
      left_inv := fun f => F.lift_unique _ _ (fun i => by
        rw [F.lift_gen]
        exact congrArg f.toFun (F.lift_gen _ _ _))
      right_inv := fun v => funext fun i => F.lift_unique _ _ (fun j => by
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        exact (congrArg (F.lift A _).toFun (F.lift_gen _ _ _)).trans (F.lift_gen _ _ i)) }
  equivFin_apply _ _ _ := rfl

private def postcomp {A B : KAlg k} (f : KAlgHom A B) :
    ProdPresPShHom (represent F A) (represent F B) where
  app _ g := KAlgHom.comp f g
  nat _ _ := rfl

private def ev (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) (a : (F.alg n).Carrier) :
    X.Obj 1 :=
  X.map (F.lift (F.alg n) (fun _ : Fin 1 => a)) x

private theorem ev_gen (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) (i : Fin n) :
    ev X x (F.gen n i) = X.equivFin n x i :=
  (X.equivFin_apply n x i).symm

private theorem ev_map (X : ProdPresPSh F) {m n : Nat}
    (f : KAlgHom (F.alg m) (F.alg n)) (x : X.Obj n) (a : (F.alg m).Carrier) :
    ev X (X.map f x) a = ev X x (f.toFun a) := by
  unfold ev
  rw [← X.map_comp]
  congr 1
  apply F.lift_unique
  intro i
  simp only [KAlgHom.comp, F.lift_gen]

private def act (X : ProdPresPSh F) {m : Nat} (a : (F.alg m).Carrier) (v : Fin m → X.Obj 1) :
    X.Obj 1 :=
  ev X ((X.equivFin m).symm v) a

private theorem act_ev (X : ProdPresPSh F) {m n : Nat} (a : (F.alg m).Carrier)
    (v : Fin m → (F.alg n).Carrier) (x : X.Obj n) :
    act X a (fun i => ev X x (v i)) = ev X x ((F.lift (F.alg n) v).toFun a) := by
  unfold act
  rw [← ev_map]
  congr 1
  apply (X.equivFin m).injective
  simp only [Equiv.apply_symm_apply]
  funext i
  rw [← ev_gen, ev_map, F.lift_gen]

private def xzero (X : ProdPresPSh F) : X.Obj 1 :=
  act X (F.alg 0).zero (fun i => Fin.elim0 i)

private def xone (X : ProdPresPSh F) : X.Obj 1 :=
  act X (F.alg 0).one (fun i => Fin.elim0 i)

private def xadd (X : ProdPresPSh F) (a b : X.Obj 1) : X.Obj 1 :=
  act X ((F.alg 2).add (F.gen 2 0) (F.gen 2 1)) ![a, b]

private def xneg (X : ProdPresPSh F) (a : X.Obj 1) : X.Obj 1 :=
  act X ((F.alg 1).neg (F.gen 1 0)) ![a]

private def xmul (X : ProdPresPSh F) (a b : X.Obj 1) : X.Obj 1 :=
  act X ((F.alg 2).mul (F.gen 2 0) (F.gen 2 1)) ![a, b]

private def xsmul (X : ProdPresPSh F) (c : k.Carrier) (a : X.Obj 1) : X.Obj 1 :=
  act X ((F.alg 1).smul c (F.gen 1 0)) ![a]

private theorem ev_zero (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) :
    ev X x (F.alg n).zero = xzero X := by
  rw [xzero, ← (F.lift (F.alg n) Fin.elim0).map_zero, ← act_ev]
  congr
  funext i
  exact Fin.elim0 i

private theorem ev_one (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) :
    ev X x (F.alg n).one = xone X := by
  rw [xone, ← (F.lift (F.alg n) Fin.elim0).map_one, ← act_ev]
  congr
  funext i
  exact Fin.elim0 i

private theorem ev_add (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) (a b : (F.alg n).Carrier) :
    ev X x ((F.alg n).add a b) = xadd X (ev X x a) (ev X x b) := by
  let v : Fin 2 → (F.alg n).Carrier := ![a, b]
  have h := act_ev X ((F.alg 2).add (F.gen 2 0) (F.gen 2 1)) v x
  rw [(F.lift _ v).map_add, F.lift_gen, F.lift_gen] at h
  have hv : (fun i => ev X x (v i)) = ![ev X x a, ev X x b] := by
    funext i
    fin_cases i
    all_goals rfl
  rw [hv] at h
  exact h.symm

private theorem ev_mul (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) (a b : (F.alg n).Carrier) :
    ev X x ((F.alg n).mul a b) = xmul X (ev X x a) (ev X x b) := by
  let v : Fin 2 → (F.alg n).Carrier := ![a, b]
  have h := act_ev X ((F.alg 2).mul (F.gen 2 0) (F.gen 2 1)) v x
  rw [(F.lift _ v).map_mul, F.lift_gen, F.lift_gen] at h
  have hv : (fun i => ev X x (v i)) = ![ev X x a, ev X x b] := by
    funext i
    fin_cases i
    all_goals rfl
  rw [hv] at h
  exact h.symm

private theorem ev_neg (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) (a : (F.alg n).Carrier) :
    ev X x ((F.alg n).neg a) = xneg X (ev X x a) := by
  let v : Fin 1 → (F.alg n).Carrier := ![a]
  have h := act_ev X ((F.alg 1).neg (F.gen 1 0)) v x
  rw [map_neg' _, F.lift_gen] at h
  have hv : (fun i => ev X x (v i)) = ![ev X x a] := by
    funext i
    fin_cases i
    all_goals rfl
  rw [hv] at h
  exact h.symm

private theorem ev_smul (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) (c : k.Carrier) (a : (F.alg n).Carrier) :
    ev X x ((F.alg n).smul c a) = xsmul X c (ev X x a) := by
  let v : Fin 1 → (F.alg n).Carrier := ![a]
  have h := act_ev X ((F.alg 1).smul c (F.gen 1 0)) v x
  rw [(F.lift _ v).map_smul, F.lift_gen] at h
  have hv : (fun i => ev X x (v i)) = ![ev X x a] := by
    funext i
    fin_cases i
    all_goals rfl
  rw [hv] at h
  exact h.symm

private theorem ev_tuple (X : ProdPresPSh F) {n : Nat} (v : Fin n → X.Obj 1) (i : Fin n) :
    ev X ((X.equivFin n).symm v) (F.gen n i) = v i := by
  rw [ev_gen, Equiv.apply_symm_apply]

private abbrev recover (X : ProdPresPSh F) : KAlg k where
  Carrier := X.Obj 1
  zero := xzero X
  one := xone X
  add := xadd X
  neg := xneg X
  mul := xmul X
  smul := xsmul X
  add_assoc a b c := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 3).symm ![a, b, c]))
        ((F.alg 3).add_assoc (F.gen 3 0) (F.gen 3 1) (F.gen 3 2))
  zero_add a := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 1).symm ![a]))
        ((F.alg 1).zero_add (F.gen 1 0))
  add_left_neg a := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 1).symm ![a]))
        ((F.alg 1).add_left_neg (F.gen 1 0))
  add_comm a b := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 2).symm ![a, b]))
        ((F.alg 2).add_comm (F.gen 2 0) (F.gen 2 1))
  mul_assoc a b c := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 3).symm ![a, b, c]))
        ((F.alg 3).mul_assoc (F.gen 3 0) (F.gen 3 1) (F.gen 3 2))
  one_mul a := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 1).symm ![a]))
        ((F.alg 1).one_mul (F.gen 1 0))
  mul_one a := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 1).symm ![a]))
        ((F.alg 1).mul_one (F.gen 1 0))
  left_distrib a b c := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 3).symm ![a, b, c]))
        ((F.alg 3).left_distrib (F.gen 3 0) (F.gen 3 1) (F.gen 3 2))
  right_distrib a b c := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 3).symm ![a, b, c]))
        ((F.alg 3).right_distrib (F.gen 3 0) (F.gen 3 1) (F.gen 3 2))
  smul_one a := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 1).symm ![a]))
        ((F.alg 1).smul_one (F.gen 1 0))
  smul_mul c d a := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 1).symm ![a]))
        ((F.alg 1).smul_mul c d (F.gen 1 0))
  smul_add c a b := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 2).symm ![a, b]))
        ((F.alg 2).smul_add c (F.gen 2 0) (F.gen 2 1))
  add_smul c d a := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 1).symm ![a]))
        ((F.alg 1).add_smul c d (F.gen 1 0))
  mul_smul_left c a b := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 2).symm ![a, b]))
        ((F.alg 2).mul_smul_left c (F.gen 2 0) (F.gen 2 1))
  mul_smul_right c a b := by
    simpa only [ev_zero, ev_one, ev_add, ev_neg, ev_mul, ev_smul, ev_tuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using
      congrArg (ev X ((X.equivFin 2).symm ![a, b]))
        ((F.alg 2).mul_smul_right c (F.gen 2 0) (F.gen 2 1))

private def evHom (X : ProdPresPSh F) {n : Nat} (x : X.Obj n) :
    KAlgHom (F.alg n) (recover X) :=
  ⟨ev X x, ev_zero X x, ev_one X x, ev_add X x, ev_mul X x, ev_smul X x⟩

private def recoverIso (X : ProdPresPSh F) : ProdPresPShIso (represent F (recover X)) X where
  toHom :=
    { app n := fun f => (X.equivFin n).symm (fun i => f.toFun (F.gen n i))
      nat := by
        intro m n f g
        apply (X.equivFin m).injective
        funext i
        rw [Equiv.apply_symm_apply, ← ev_gen, ev_map]
        let x := (X.equivFin n).symm (fun i => g.toFun (F.gen n i))
        have h : evHom X x = g := F.lift_unique _ _ (ev_tuple X _)
        exact (congrArg (fun u : KAlgHom (F.alg n) (recover X) => u.toFun (f.toFun (F.gen m i))) h).symm }
  invHom :=
    { app _ := evHom X
      nat := fun f x => hom_ext (ev_map X f x) }
  left_inv _ _ := F.lift_unique _ _ (ev_tuple X _)
  right_inv n x := by
    apply (X.equivFin n).injective
    funext i
    rw [Equiv.apply_symm_apply]
    exact ev_gen X x i

private theorem ev_nat {X Y : ProdPresPSh F} (h : ProdPresPShHom X Y)
    {n : Nat} (x : X.Obj n) (a : (F.alg n).Carrier) :
    h.app 1 (ev X x a) = ev Y (h.app n x) a :=
  h.nat _ _

private theorem act_nat {X Y : ProdPresPSh F} (h : ProdPresPShHom X Y)
    {n : Nat} (a : (F.alg n).Carrier) (v : Fin n → X.Obj 1) :
    h.app 1 (act X a v) = act Y a (fun i => h.app 1 (v i)) := by
  unfold act
  rw [ev_nat]
  congr 1
  apply (Y.equivFin n).injective
  funext i
  rw [Equiv.apply_symm_apply, ← ev_gen, ← ev_nat, ev_tuple]

private def recoverMap {X Y : ProdPresPSh F} (h : ProdPresPShHom X Y) :
    KAlgHom (recover X) (recover Y) where
  toFun := h.app 1
  map_zero := by
    unfold recover xzero
    rw [act_nat]
    congr
    funext i
    exact Fin.elim0 i
  map_one := by
    unfold recover xone
    rw [act_nat]
    congr
    funext i
    exact Fin.elim0 i
  map_add a b := by
    unfold recover xadd
    rw [act_nat]
    congr
    funext i
    fin_cases i <;> rfl
  map_mul a b := by
    unfold recover xmul
    rw [act_nat]
    congr
    funext i
    fin_cases i <;> rfl
  map_smul c a := by
    unfold recover xsmul
    rw [act_nat]
    congr
    funext i
    fin_cases i
    rfl

private theorem eval_repr (A : KAlg k) {n : Nat} (g : KAlgHom (F.alg n) A)
    (a : (F.alg n).Carrier) :
    (ev (represent F A) g a).toFun (F.gen 1 0) = g.toFun a :=
  congrArg g.toFun (F.lift_gen _ _ _)

private def evalAtGen (F : FreeAlgSystem k) (A : KAlg k) :
    KAlgHom (recover (represent F A)) A where
  toFun f := f.toFun (F.gen 1 0)
  map_zero := by
    change (ev (represent F A) _ (F.alg 0).zero).toFun (F.gen 1 0) = _
    rw [eval_repr, KAlgHom.map_zero]
  map_one := by
    change (ev (represent F A) _ (F.alg 0).one).toFun (F.gen 1 0) = _
    rw [eval_repr, KAlgHom.map_one]
  map_add f g := by
    change (ev (represent F A) _ ((F.alg 2).add (F.gen 2 0) (F.gen 2 1))).toFun (F.gen 1 0) = _
    rw [eval_repr, KAlgHom.map_add]
    exact congrArg₂ A.add (F.lift_gen _ _ _) (F.lift_gen _ _ _)
  map_mul f g := by
    change (ev (represent F A) _ ((F.alg 2).mul (F.gen 2 0) (F.gen 2 1))).toFun (F.gen 1 0) = _
    rw [eval_repr, KAlgHom.map_mul]
    exact congrArg₂ A.mul (F.lift_gen _ _ _) (F.lift_gen _ _ _)
  map_smul c f := by
    change (ev (represent F A) _ ((F.alg 1).smul c (F.gen 1 0))).toFun (F.gen 1 0) = _
    rw [eval_repr, KAlgHom.map_smul]
    exact congrArg (A.smul c) (F.lift_gen _ _ _)


private def recoverRepresent (F : FreeAlgSystem k) (A : KAlg k) :
    KAlgIso (recover (represent F A)) A := by
  let f := evalAtGen F A
  let g := fun a => F.lift (n := 1) A (fun _ => a)
  have hg (a) : f.toFun (g a) = a := F.lift_gen _ _ _
  have hf : Function.Injective f.toFun := by
    intro x y h
    apply F.lift_unique
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h
  exact
    ⟨f, ⟨g, hf ((hg _).trans f.map_zero.symm), hf ((hg _).trans f.map_one.symm),
      fun a b => hf (by rw [hg, f.map_add, hg, hg]),
      fun a b => hf (by rw [hg, f.map_mul, hg, hg]),
      fun c a => hf (by rw [hg, f.map_smul, hg])⟩,
      fun x => hf (hg (f.toFun x)), hg⟩

private abbrev representS (F : FreeAlgSystem k) (S : SAlg k) : ProdPresSPSh F where
  level n := represent F (S.obj n)
  smap θ := postcomp (S.map θ)
  smap_id n _ f := hom_ext (fun x => S.map_id n (f.toFun x))
  smap_comp g f _ h := hom_ext (fun x => S.map_comp g f (h.toFun x))

private abbrev recoverS (X : ProdPresSPSh F) : SAlg k where
  obj n := recover (X.level n)
  map θ := recoverMap (X.smap θ)
  map_id n x := X.smap_id n 1 x
  map_comp g f x := X.smap_comp g f 1 x

private def recoverRepresentS (F : FreeAlgSystem k) (S : SAlg k) :
    SAlgIso (recoverS (representS F S)) S where
  toHom := ⟨fun n => (recoverRepresent F (S.obj n)).toHom, fun _ _ => rfl⟩
  invHom :=
    { level := fun n => (recoverRepresent F (S.obj n)).invHom
      nat := by
        intro m n θ x
        apply F.lift_unique
        intro i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact ((recoverRepresent F (S.obj m)).right_inv ((S.map θ).toFun x)).trans
          (congrArg (S.map θ).toFun ((recoverRepresent F (S.obj n)).right_inv x)).symm }
  left_inv n := (recoverRepresent F (S.obj n)).left_inv
  right_inv n := (recoverRepresent F (S.obj n)).right_inv

private def recoverIsoS (X : ProdPresSPSh F) : ProdPresSPShIso (representS F (recoverS X)) X where
  toHom :=
    { app n := (recoverIso (X.level n)).toHom
      snat := by
        intro m n θ r x
        apply ((X.level m).equivFin r).injective
        funext i
        simp only [recoverIso]
        rw [Equiv.apply_symm_apply, (X.level m).equivFin_apply, ← (X.smap θ).nat,
          ← (X.level n).equivFin_apply, Equiv.apply_symm_apply]
        rfl }
  invHom :=
    { app n := (recoverIso (X.level n)).invHom
      snat := fun θ r x => hom_ext (fun a => (ev_nat (X.smap θ) x a).symm) }
  left_inv n := (recoverIso (X.level n)).left_inv
  right_inv n := (recoverIso (X.level n)).right_inv

end Lawvere

private def vertex (n : Nat) (i : Fin (n + 1)) : MonoMap 0 n :=
  ⟨fun _ => i, fun _ _ _ => le_rfl⟩

private theorem simplicial_ext {A B : SAlg k} {f g : SAlgHom A B}
    (h : ∀ n x, (f.level n).toFun x = (g.level n).toFun x) : f = g := by
  have hh : f.level = g.level := funext (fun n => hom_ext (h n))
  cases f
  cases g
  cases hh
  rfl

private theorem constFaithful (A B : KAlg k) (f g : KAlgHom A B)
    (h : constSAlgHom f = constSAlgHom g) : f = g :=
  congrArg (fun u => u.level 0) h

private theorem constFull (A B : KAlg k) (f : SAlgHom (constSAlg A) (constSAlg B)) :
    ∃ g : KAlgHom A B, constSAlgHom g = f :=
  ⟨f.level 0, simplicial_ext (fun n x => f.nat (vertex n 0) x)⟩

private def faceRel (S : SAlg k) (x y : (S.obj 0).Carrier) : Prop :=
  ∃ z : (S.obj 1).Carrier,
    x = (S.map (vertex 1 0)).toFun z ∧ y = (S.map (vertex 1 1)).toFun z

private abbrev components (S : SAlg k) : KAlg k := quotient (S.obj 0) (faceRel S)

private abbrev componentsMap (S : SAlg k) : KAlgHom (S.obj 0) (components S) :=
  proj (S.obj 0) (faceRel S)

private theorem components_spec (S : SAlg k) (A : KAlg k) (f : SAlgHom S (constSAlg A)) :
    ∃! g : KAlgHom (components S) A,
      ∀ x, g.toFun ((componentsMap S).toFun x) = (f.level 0).toFun x := by
  let g := factor (p := faceRel S) (f.level 0) (by
    rintro x y ⟨z, rfl, rfl⟩
    exact (f.nat (vertex 1 0) z).trans (f.nat (vertex 1 1) z).symm)
  refine ⟨g, fun _ => rfl, ?_⟩
  intro u hu
  apply hom_ext
  intro y
  obtain ⟨x, rfl⟩ := proj_surj (S.obj 0) (faceRel S) y
  exact hu x

private def componentsConst (A : KAlg k) : KAlgIso (components (constSAlg A)) A :=
  trivialQuotient (by rintro x y ⟨z, rfl, rfl⟩; rfl)

private theorem componentsConst_inj (A : KAlg k) :
    Function.Injective (componentsMap (constSAlg A)).toFun := by
  intro x y h
  exact congrArg (componentsConst A).toHom.toFun h

private theorem smul_zero' (A : KAlg k) (c : k.Carrier) : A.smul c A.zero = A.zero := by
  change c • (0 : A.Carrier) = 0
  rw [Algebra.smul_def, mul_zero]

private def kernelComplex {A B : KAlg k} (f : KAlgHom A B) : ChLe0 k where
  Carrier
    | 0 => A.Carrier
    | 1 => {a : A.Carrier // f.toFun a = B.zero}
    | _ + 2 => PUnit
  zero
    | 0 => A.zero
    | 1 => ⟨A.zero, f.map_zero⟩
    | _ + 2 => PUnit.unit
  add
    | 0, x, y => A.add x y
    | 1, x, y => ⟨A.add x.1 y.1, by rw [f.map_add, x.2, y.2, B.zero_add]⟩
    | _ + 2, _, _ => PUnit.unit
  neg
    | 0, x => A.neg x
    | 1, x => ⟨A.neg x.1, by rw [map_neg' f, x.2]; exact neg_zero⟩
    | _ + 2, _ => PUnit.unit
  smul
    | 0, c, x => A.smul c x
    | 1, c, x => ⟨A.smul c x.1, by rw [f.map_smul, x.2, smul_zero']⟩
    | _ + 2, _, _ => PUnit.unit
  add_assoc
    | 0, a, b, c => A.add_assoc a b c
    | 1, a, b, c => Subtype.ext (A.add_assoc a.1 b.1 c.1)
    | _ + 2, _, _, _ => rfl
  zero_add
    | 0, a => A.zero_add a
    | 1, a => Subtype.ext (A.zero_add a.1)
    | _ + 2, _ => rfl
  add_left_neg
    | 0, a => A.add_left_neg a
    | 1, a => Subtype.ext (A.add_left_neg a.1)
    | _ + 2, _ => rfl
  add_comm
    | 0, a, b => A.add_comm a b
    | 1, a, b => Subtype.ext (A.add_comm a.1 b.1)
    | _ + 2, _, _ => rfl
  smul_one
    | 0, a => A.smul_one a
    | 1, a => Subtype.ext (A.smul_one a.1)
    | _ + 2, _ => rfl
  smul_mul
    | 0, c, d, a => A.smul_mul c d a
    | 1, c, d, a => Subtype.ext (A.smul_mul c d a.1)
    | _ + 2, _, _, _ => rfl
  smul_add
    | 0, c, a, b => A.smul_add c a b
    | 1, c, a, b => Subtype.ext (A.smul_add c a.1 b.1)
    | _ + 2, _, _, _ => rfl
  add_smul
    | 0, c, d, a => A.add_smul c d a
    | 1, c, d, a => Subtype.ext (A.add_smul c d a.1)
    | _ + 2, _, _, _ => rfl
  d
    | 0, x => x.1
    | 1, _ => ⟨A.zero, f.map_zero⟩
    | _ + 2, _ => PUnit.unit
  d_zero
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  d_add
    | 0, _, _ => rfl
    | 1, _, _ => Subtype.ext (A.zero_add _).symm
    | _ + 2, _, _ => rfl
  d_smul
    | 0, _, _ => rfl
    | 1, c, _ => Subtype.ext (smul_zero' A c).symm
    | _ + 2, _, _ => rfl
  d_comp
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl

private theorem kernelComplex_spec {A B : KAlg k} (f : KAlgHom A B) (x : A.Carrier) :
    f.toFun x = B.zero ↔ IsCoboundary (kernelComplex f) 0 x := by
  constructor
  · intro h
    exact ⟨⟨x, h⟩, rfl⟩
  · rintro ⟨⟨y, hy⟩, h⟩
    exact (congrArg f.toFun h).symm.trans hy

private def kernelComparison {A B : KAlg k} (f : KAlgHom A B)
    (hf : Function.Injective f.toFun) : ChLe0Hom (kernelComplex f) (iotaAlg k A).toChLe0 where
  map
    | 0, x => x
    | _ + 1, _ => PUnit.unit
  map_zero
    | 0 => rfl
    | _ + 1 => rfl
  map_add
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  map_smul
    | 0, _, _ => rfl
    | _ + 1, _, _ => rfl
  map_d
    | 0, x => hf (x.2.trans f.map_zero.symm)
    | _ + 1, _ => rfl

private theorem kernelComparison_qi {A B : KAlg k} (f : KAlgHom A B)
    (hf : Function.Injective f.toFun) : IsQuasiIso (kernelComparison f hf) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    exact ⟨y, ⟨PUnit.unit, ((A.add_comm y (A.neg y)).trans (A.add_left_neg y)).symm⟩⟩
  · rintro x ⟨_, h⟩
    exact ⟨⟨x, (congrArg f.toFun h).symm.trans f.map_zero⟩, rfl⟩
  · intro n y hy
    exact ⟨(kernelComplex f).zero (n + 1), (kernelComplex f).d_zero n, ⟨PUnit.unit, rfl⟩⟩
  · intro n x hx _
    cases n with
    | zero => exact ⟨PUnit.unit, Subtype.ext hx.symm⟩
    | succ n => exact ⟨PUnit.unit, rfl⟩

end OMA.Mo414950

open OMA.Mo414950

theorem OMA.solution : type_of% @OMA.S_mo_414950.main := by
  intro k
  refine ⟨?_, ⟨reflectDG, reflectUnit, reflectDG_spec, fun A => ⟨reflectIota A⟩⟩,
    productDG, equalizerDG, ⟨graded k, gradedNonzero k, gradedOut, gradedIn⟩,
    yonedaObstruction, enrichment, ?_⟩
  · intro A B
    exact ⟨fun f g h => hom_ext (fun x => congrArg (fun u => u.map 0 x) h),
      fun f => ⟨restrict f, dg_ext (fun _ => rfl)⟩⟩
  · let F := freeSystem k
    refine ⟨F, ⟨represent F, recover, fun A => ⟨recoverRepresent F A⟩, fun X => ⟨recoverIso X⟩⟩,
      ⟨representS F, recoverS, fun S => ⟨recoverRepresentS F S⟩, fun X => ⟨recoverIsoS X⟩⟩,
      fun A B => ⟨constFaithful A B, constFull A B⟩, ?_⟩
    refine ⟨components, componentsMap, fun S => kernelComplex (componentsMap S),
      fun _ => Equiv.refl _, components_spec, fun A => ⟨componentsConst A⟩, ?_, ?_⟩
    · intro S
      exact ⟨proj_surj (S.obj 0) (faceRel S), kernelComplex_spec (componentsMap S)⟩
    · intro A
      exact ⟨kernelComparison _ (componentsConst_inj A), kernelComparison_qi _ (componentsConst_inj A)⟩
