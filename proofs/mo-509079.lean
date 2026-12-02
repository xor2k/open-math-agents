import OMAStatements.S_mo_509079
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Ring

/-!
# A triangular algebra counterexample

Take the real algebra of upper triangular matrices with complex entries except for the
real lower-right entry. Its modules are given by a real-linear map from a real vector space
to a complex vector space. Splitting off a line reduces any indecomposable to one of four
such maps. The identity map on the underlying real space of `ℂ` gives the counterexample.
The real and imaginary parts of its source coordinate give two distinct simple quotient
kernels, and a map with nonzero source image generates the module using two copies.
-/

open OMA.S_mo_509079

namespace OMA.Mo509079

noncomputable section

/-- The triangular real algebra with diagonal entries in `ℂ` and `ℝ`. -/
private def Tri := ℂ × ℂ × ℝ

namespace Tri

private instance : AddCommGroup Tri := inferInstanceAs (AddCommGroup (ℂ × ℂ × ℝ))

private def mk (a b : ℂ) (c : ℝ) : Tri := (a, b, c)
private def left (x : Tri) : ℂ := x.1
private def arrow (x : Tri) : ℂ := x.2.1
private def right (x : Tri) : ℝ := x.2.2

private lemma ext {x y : Tri} (ha : x.left = y.left)
    (hb : x.arrow = y.arrow) (hc : x.right = y.right) : x = y :=
  Prod.ext ha (Prod.ext hb hc)

@[simp] private lemma left_mk (a b : ℂ) (c : ℝ) : (mk a b c).left = a := rfl
@[simp] private lemma arrow_mk (a b : ℂ) (c : ℝ) : (mk a b c).arrow = b := rfl
@[simp] private lemma right_mk (a b : ℂ) (c : ℝ) : (mk a b c).right = c := rfl
@[simp] private lemma left_add (x y : Tri) : (x + y).left = x.left + y.left := rfl
@[simp] private lemma arrow_add (x y : Tri) : (x + y).arrow = x.arrow + y.arrow := rfl
@[simp] private lemma right_add (x y : Tri) : (x + y).right = x.right + y.right := rfl
@[simp] private lemma left_zero : (0 : Tri).left = 0 := rfl
@[simp] private lemma arrow_zero : (0 : Tri).arrow = 0 := rfl
@[simp] private lemma right_zero : (0 : Tri).right = 0 := rfl

private def mul (x y : Tri) : Tri :=
  mk (x.left * y.left) (x.left * y.arrow + x.arrow * (y.right : ℂ)) (x.right * y.right)

private instance : Ring Tri where
  __ := (inferInstance : AddCommGroup Tri)
  mul := mul
  one := mk 1 0 1
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    apply ext <;> simp [mul] <;> ring
  one_mul x := by
    change mul (mk 1 0 1) x = x
    apply ext <;> simp [mul]
  mul_one x := by
    change mul x (mk 1 0 1) = x
    apply ext <;> simp [mul]
  zero_mul x := by
    change mul 0 x = 0
    apply ext <;> simp [mul]
  mul_zero x := by
    change mul x 0 = 0
    apply ext <;> simp [mul]
  left_distrib x y z := by
    change mul x (y + z) = mul x y + mul x z
    apply ext <;> simp [mul] <;> ring
  right_distrib x y z := by
    change mul (x + y) z = mul x z + mul y z
    apply ext <;> simp [mul] <;> ring

@[simp] private lemma left_mul (x y : Tri) : (x * y).left = x.left * y.left := rfl
@[simp] private lemma arrow_mul (x y : Tri) :
    (x * y).arrow = x.left * y.arrow + x.arrow * (y.right : ℂ) := rfl
@[simp] private lemma right_mul (x y : Tri) : (x * y).right = x.right * y.right := rfl
@[simp] private lemma left_one : (1 : Tri).left = 1 := rfl
@[simp] private lemma arrow_one : (1 : Tri).arrow = 0 := rfl
@[simp] private lemma right_one : (1 : Tri).right = 1 := rfl

private def realDiag : ℝ →+* Tri where
  toFun r := mk r 0 r
  map_one' := by apply ext <;> simp
  map_zero' := by apply ext <;> simp
  map_add' r s := by apply ext <;> simp
  map_mul' r s := by apply ext <;> simp

private instance : Algebra ℝ Tri :=
  realDiag.toAlgebra' (by
    intro r x
    change mk r 0 r * x = x * mk r 0 r
    apply ext <;> simp [mul_comm])

private instance : FiniteDimensional ℝ Tri := by
  let e : Tri ≃ₗ[ℝ] (ℂ × ℂ × ℝ) :=
    { toFun := fun x => (x.left, x.arrow, x.right)
      invFun := fun x => mk x.1 x.2.1 x.2.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        change ((mk r 0 r * x).left, (mk r 0 r * x).arrow, (mk r 0 r * x).right) =
          ((r : ℂ) * x.left, (r : ℂ) * x.arrow, r * x.right)
        simp }
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

private def e : Tri := mk 1 0 0
private def f : Tri := mk 0 0 1
private def u : Tri := mk 0 1 0
private def l (z : ℂ) : Tri := mk z 0 0
private def r (s : ℝ) : Tri := mk 0 0 s

@[simp] private lemma e_mul_e : e * e = e := by apply ext <;> simp [e]
@[simp] private lemma f_mul_f : f * f = f := by apply ext <;> simp [f]
@[simp] private lemma e_mul_f : e * f = 0 := by apply ext <;> simp [e, f]
@[simp] private lemma f_mul_e : f * e = 0 := by apply ext <;> simp [e, f]
@[simp] private lemma e_add_f : e + f = 1 := by apply ext <;> simp [e, f]
@[simp] private lemma e_mul_u : e * u = u := by apply ext <;> simp [e, u]
@[simp] private lemma u_mul_f : u * f = u := by apply ext <;> simp [f, u]
@[simp] private lemma l_mul_e (z : ℂ) : l z * e = l z := by apply ext <;> simp [l, e]
@[simp] private lemma r_mul_f (s : ℝ) : r s * f = r s := by apply ext <;> simp [r, f]
private lemma u_mul_r (s : ℝ) : u * r s = l (s : ℂ) * u := by
  apply ext <;> simp [u, r, l]
private lemma e_mul (a : Tri) : e * a = l a.left + l a.arrow * u := by
  apply ext <;> simp [e, l, u]
private lemma f_mul (a : Tri) : f * a = r a.right := by
  apply ext <;> simp [f, r]

private def leftCorner : ℂ →ₙ+* Tri where
  toFun := l
  map_zero' := by apply ext <;> simp [l]
  map_add' x y := by apply ext <;> simp [l]
  map_mul' x y := by apply ext <;> simp [l]

private def rightCorner : ℝ →ₙ+* Tri where
  toFun := r
  map_zero' := by apply ext <;> simp [r]
  map_add' x y := by apply ext <;> simp [r]
  map_mul' x y := by apply ext <;> simp [r]

end Tri

/-- The module of a real-linear arrow from a real vector space to a complex vector space. -/
private def Rep {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℝ V]
    (_ : V →ₛₗ[Complex.ofRealHom] W) := W × V

section Rep

variable {W V W' V' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W'] [Module ℂ W'] [AddCommGroup V'] [Module ℝ V']
variable {d : V →ₛₗ[Complex.ofRealHom] W} {d' : V' →ₛₗ[Complex.ofRealHom] W'}

namespace Rep

private instance : AddCommGroup (Rep d) := inferInstanceAs (AddCommGroup (W × V))

private def mk (w : W) (v : V) : Rep d := (w, v)
private def target (x : Rep d) : W := x.1
private def source (x : Rep d) : V := x.2

private lemma ext {x y : Rep d} (hw : x.target = y.target)
    (hv : x.source = y.source) : x = y := Prod.ext hw hv

@[simp] private lemma target_mk (w : W) (v : V) : (mk (d := d) w v).target = w := rfl
@[simp] private lemma source_mk (w : W) (v : V) : (mk (d := d) w v).source = v := rfl
@[simp] private lemma target_zero : (0 : Rep d).target = 0 := rfl
@[simp] private lemma source_zero : (0 : Rep d).source = 0 := rfl
@[simp] private lemma target_add (x y : Rep d) : (x + y).target = x.target + y.target := rfl
@[simp] private lemma source_add (x y : Rep d) : (x + y).source = x.source + y.source := rfl

private def act (a : Tri) (x : Rep d) : Rep d :=
  mk (a.left • x.target + a.arrow • d x.source) (a.right • x.source)

@[simp] private lemma target_act (a : Tri) (x : Rep d) :
    (act a x).target = a.left • x.target + a.arrow • d x.source := rfl
@[simp] private lemma source_act (a : Tri) (x : Rep d) :
    (act a x).source = a.right • x.source := rfl

private instance : Module Tri (Rep d) where
  smul := act
  one_smul x := by
    change act 1 x = x
    apply ext <;> simp
  mul_smul a b x := by
    change act (a * b) x = act a (act b x)
    apply ext
    · simp [mul_smul, add_smul, smul_add, add_assoc]
    · simp [mul_smul]
  smul_zero a := by
    change act a 0 = 0
    apply ext <;> simp
  smul_add a x y := by
    change act a (x + y) = act a x + act a y
    apply ext <;> simp [smul_add, add_add_add_comm]
  add_smul a b x := by
    change act (a + b) x = act a x + act b x
    apply ext <;> simp [add_smul, add_add_add_comm]
  zero_smul x := by
    change act 0 x = 0
    apply ext <;> simp

@[simp] private lemma target_smul (a : Tri) (x : Rep d) :
    (a • x).target = a.left • x.target + a.arrow • d x.source := rfl
@[simp] private lemma source_smul (a : Tri) (x : Rep d) :
    (a • x).source = a.right • x.source := rfl

private def hom (g : W →ₗ[ℂ] W') (h : V →ₗ[ℝ] V')
    (comm : ∀ v, g (d v) = d' (h v)) : Rep d →ₗ[Tri] Rep d' where
  toFun x := mk (g x.target) (h x.source)
  map_add' x y := by apply ext <;> simp
  map_smul' a x := by apply ext <;> simp [comm]

@[simp] private lemma hom_target (g : W →ₗ[ℂ] W') (h : V →ₗ[ℝ] V')
    (comm : ∀ v, g (d v) = d' (h v)) (x : Rep d) : (hom g h comm x).target = g x.target := rfl

@[simp] private lemma hom_source (g : W →ₗ[ℂ] W') (h : V →ₗ[ℝ] V')
    (comm : ∀ v, g (d v) = d' (h v)) (x : Rep d) : (hom g h comm x).source = h x.source := rfl

end Rep
end Rep

section Corners

variable {N : Type} [AddCommGroup N] [Module Tri N]

private def corner (p : Tri) : AddSubgroup N where
  carrier := {x | p • x = x}
  zero_mem' := smul_zero p
  add_mem' {x y} hx hy := by
    change p • x = x at hx
    change p • y = y at hy
    change p • (x + y) = x + y
    rw [smul_add, hx, hy]
  neg_mem' {x} hx := by
    change p • x = x at hx
    change p • (-x) = -x
    rw [smul_neg, hx]

private lemma corner_fixed {p : Tri} (x : corner (N := N) p) : p • (x : N) = x := x.property

private def cornerAct {K : Type} [Semiring K] (g : K →ₙ+* Tri) (a : K)
    (x : corner (N := N) (g 1)) : corner (N := N) (g 1) :=
  ⟨g a • (x : N), by change g 1 • (g a • (x : N)) = _; rw [← mul_smul, ← map_mul, one_mul]⟩

private abbrev cornerModule {K : Type} [Semiring K] (g : K →ₙ+* Tri) :
    Module K (corner (N := N) (g 1)) where
  smul := cornerAct g
  one_smul x := Subtype.ext (corner_fixed x)
  mul_smul a b x := Subtype.ext (by
    change g (a * b) • (x : N) = g a • (g b • (x : N))
    rw [map_mul, mul_smul])
  smul_zero a := Subtype.ext (smul_zero (g a))
  smul_add a x y := Subtype.ext (smul_add (g a) (x : N) (y : N))
  add_smul a b x := Subtype.ext (by
    change g (a + b) • (x : N) = g a • (x : N) + g b • (x : N)
    rw [map_add, add_smul])
  zero_smul x := Subtype.ext (by
    change g 0 • (x : N) = 0
    rw [map_zero, zero_smul])

private instance : Module ℂ (corner (N := N) Tri.e) := cornerModule Tri.leftCorner
private instance : Module ℝ (corner (N := N) Tri.f) := cornerModule Tri.rightCorner

private abbrev Target (N : Type) [AddCommGroup N] [Module Tri N] := corner (N := N) Tri.e
private abbrev Source (N : Type) [AddCommGroup N] [Module Tri N] := corner (N := N) Tri.f

@[simp] private lemma target_corner_smul (z : ℂ) (x : Target N) :
    ((z • x : Target N) : N) = Tri.l z • (x : N) := rfl

@[simp] private lemma source_corner_smul (s : ℝ) (x : Source N) :
    ((s • x : Source N) : N) = Tri.r s • (x : N) := rfl

private def arrowOf (N : Type) [AddCommGroup N] [Module Tri N] :
    Source N →ₛₗ[Complex.ofRealHom] Target N where
  toFun x := ⟨Tri.u • (x : N), by
    change Tri.e • (Tri.u • (x : N)) = _
    rw [← mul_smul, Tri.e_mul_u]⟩
  map_add' x y := Subtype.ext (smul_add Tri.u (x : N) (y : N))
  map_smul' s x := Subtype.ext (by
    change Tri.u • (Tri.r s • (x : N)) = Tri.l (s : ℂ) • (Tri.u • (x : N))
    simp only [← mul_smul, Tri.u_mul_r])

private def atTarget (x : N) : Target N :=
  ⟨Tri.e • x, by change Tri.e • (Tri.e • x) = _; rw [← mul_smul, Tri.e_mul_e]⟩

private def atSource (x : N) : Source N :=
  ⟨Tri.f • x, by change Tri.f • (Tri.f • x) = _; rw [← mul_smul, Tri.f_mul_f]⟩

private def asRep (N : Type) [AddCommGroup N] [Module Tri N] : N ≃ₗ[Tri] Rep (arrowOf N) where
  toFun x := Rep.mk (atTarget x) (atSource x)
  invFun x := (x.target : N) + (x.source : N)
  left_inv x := by change Tri.e • x + Tri.f • x = x; rw [← add_smul, Tri.e_add_f, one_smul]
  right_inv x := by
    apply Rep.ext <;> apply Subtype.ext
    · change Tri.e • ((x.target : N) + (x.source : N)) = x.target
      rw [smul_add, corner_fixed x.target, ← corner_fixed x.source, ← mul_smul,
        Tri.e_mul_f, zero_smul, add_zero]
    · change Tri.f • ((x.target : N) + (x.source : N)) = x.source
      rw [smul_add, corner_fixed x.source, ← corner_fixed x.target, ← mul_smul,
        Tri.f_mul_e, zero_smul, zero_add]
  map_add' x y := by
    apply Rep.ext <;> apply Subtype.ext
    · change Tri.e • (x + y) = Tri.e • x + Tri.e • y
      rw [smul_add]
    · change Tri.f • (x + y) = Tri.f • x + Tri.f • y
      rw [smul_add]
  map_smul' a x := by
    apply Rep.ext <;> apply Subtype.ext
    · change Tri.e • (a • x) = Tri.l a.left • (Tri.e • x) +
        Tri.l a.arrow • (Tri.u • (Tri.f • x))
      simp only [← mul_smul, Tri.l_mul_e, Tri.u_mul_f, Tri.e_mul, add_smul]
    · change Tri.f • (a • x) = Tri.r a.right • (Tri.f • x)
      simp only [← mul_smul, Tri.f_mul, Tri.r_mul_f]

end Corners

private def simpleTargetArrow : PUnit →ₛₗ[Complex.ofRealHom] ℂ := 0
private def simpleSourceArrow : ℝ →ₛₗ[Complex.ofRealHom] PUnit := 0

private def inclusionArrow : ℝ →ₛₗ[Complex.ofRealHom] ℂ where
  toFun r := (r : ℂ)
  map_add' x y := by simp
  map_smul' r x := by simp [smul_eq_mul]

private def identityArrow : ℂ →ₛₗ[Complex.ofRealHom] ℂ where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' r z := by simp [Complex.real_smul, smul_eq_mul]

@[simp] private lemma simpleTarget_apply (x : PUnit) : simpleTargetArrow x = 0 := rfl
@[simp] private lemma simpleSource_apply (x : ℝ) : simpleSourceArrow x = 0 := rfl
@[simp] private lemma inclusion_apply (x : ℝ) : inclusionArrow x = (x : ℂ) := rfl
@[simp] private lemma identity_apply (x : ℂ) : identityArrow x = x := rfl

private lemma rep_finite {W V : Type} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℝ W] [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (d : V →ₛₗ[Complex.ofRealHom] W) : Module.Finite Tri (Rep d) := by
  let : Module ℝ (Rep d) := Module.compHom _ (algebraMap ℝ Tri)
  let : IsScalarTower ℝ Tri (Rep d) := IsScalarTower.of_compHom ℝ Tri (Rep d)
  let e : Rep d ≃ₗ[ℝ] (W × V) :=
    { toFun := fun x => (x.target, x.source)
      invFun := fun x => Rep.mk x.1 x.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        change ((Tri.mk r 0 r • x).target, (Tri.mk r 0 r • x).source) =
          (r • x.target, r • x.source)
        simp [← algebraMap_smul ℂ r x.target] }
  let : Module.Finite ℝ (Rep d) := Module.Finite.of_injective e.toLinearMap e.injective
  exact Module.Finite.of_restrictScalars_finite ℝ Tri (Rep d)

private lemma split_equiv {L N : Type} [AddCommGroup L] [Module Tri L]
    [AddCommGroup N] [Module Tri N] [Nontrivial L]
    (hN : IsIndecomposable Tri N) (i : L →ₗ[Tri] N) (p : N →ₗ[Tri] L)
    (hp : Function.LeftInverse p i) : Nonempty (N ≃ₗ[Tri] L) := by
  have hproj : IsIdempotentElem (i.comp p : Module.End Tri N) := by
    show (i.comp p : Module.End Tri N) * i.comp p = i.comp p
    ext x
    exact congrArg i (hp (p x))
  have hcompl := LinearMap.IsIdempotentElem.isCompl hproj
  have hr : (i.comp p).range ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    intro hbot
    have hmem : (i.comp p) (i x) ∈ (i.comp p).range := LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hmem
    apply hx
    change i (p (i x)) = 0 at hmem
    rw [hp x] at hmem
    have hz : i x = 0 := hmem
    exact (map_eq_zero_iff i hp.injective).mp hz
  have hk : (i.comp p).ker = ⊥ :=
    (hN.2 _ _ hcompl.disjoint hcompl.sup_eq_top).resolve_left hr
  have hsurj : Function.Surjective i := by
    intro x
    have heq : i (p x) = x := (LinearMap.ker_eq_bot.mp hk) (by
      change i (p (i (p x))) = i (p x)
      rw [hp])
    exact ⟨p x, heq⟩
  exact ⟨(LinearEquiv.ofBijective i ⟨hp.injective, hsurj⟩).symm⟩

section Classification

variable {W V : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℝ V]
variable {d : V →ₛₗ[Complex.ofRealHom] W}

private lemma Rep.nontrivial_target [Nontrivial W] : Nontrivial (Rep d) :=
  Function.Injective.nontrivial (f := fun w => Rep.mk (d := d) w 0)
    (fun _ _ h => congrArg Rep.target h)

private lemma Rep.nontrivial_source [Nontrivial V] : Nontrivial (Rep d) :=
  Function.Injective.nontrivial (f := fun v => Rep.mk (d := d) 0 v)
    (fun _ _ h => congrArg Rep.source h)

/-- A nonzero vector in the kernel of the arrow gives a simple summand at the source. -/
private lemma split_source (hind : IsIndecomposable Tri (Rep d)) {v : V}
    (hv : v ≠ 0) (hdv : d v = 0) :
    Nonempty (Rep d ≃ₗ[Tri] Rep simpleSourceArrow) := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let i := Rep.hom (d := simpleSourceArrow) (d' := d) 0
    (LinearMap.toSpanSingleton ℝ V v) (by
      intro r
      simp [LinearMap.toSpanSingleton_apply, hdv])
  let p := Rep.hom (d := d) (d' := simpleSourceArrow) 0 g (fun _ => Subsingleton.elim _ _)
  let : Nontrivial (Rep simpleSourceArrow) := Rep.nontrivial_source
  refine split_equiv hind i p (fun x => Rep.ext (Subsingleton.elim _ _) ?_)
  simp [i, p, LinearMap.toSpanSingleton_apply, hg]

/-- A representation with zero source splits along any complex line in the target. -/
private lemma split_target (hind : IsIndecomposable Tri (Rep d)) (hV : ∀ v : V, v = 0)
    {w : W} (hw : w ≠ 0) :
    Nonempty (Rep d ≃ₗ[Tri] Rep simpleTargetArrow) := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  let i := Rep.hom (d := simpleTargetArrow) (d' := d)
    (LinearMap.toSpanSingleton ℂ W w) 0 (by simp)
  let p := Rep.hom (d := d) (d' := simpleTargetArrow) g 0 (by simp [hV])
  let : Nontrivial (Rep simpleTargetArrow) := Rep.nontrivial_target
  refine split_equiv hind i p (fun x => Rep.ext ?_ (Subsingleton.elim _ _))
  simp [i, p, LinearMap.toSpanSingleton_apply, hg]

private def arrowFunctional (d : V →ₛₗ[Complex.ofRealHom] W) (g : W →ₗ[ℂ] ℂ) :
    V →ₗ[ℝ] ℂ where
  toFun v := g (d v)
  map_add' v w := by simp
  map_smul' r v := by simp [Complex.real_smul]

/-- A complex line in the image of the arrow splits off. -/
private lemma split_complex (hind : IsIndecomposable Tri (Rep d)) {v v' : V}
    (hv : d v ≠ 0) (hv' : d v' = Complex.I • d v) :
    Nonempty (Rep d ≃ₗ[Tri] Rep identityArrow) := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let j : ℂ →ₗ[ℝ] V :=
    (LinearMap.toSpanSingleton ℝ V v).comp Complex.reLm +
    (LinearMap.toSpanSingleton ℝ V v').comp Complex.imLm
  have hj (z : ℂ) : d (j z) = z • d v := by
    change d (z.re • v + z.im • v') = z • d v
    simp only [map_add, LinearMap.map_smulₛₗ, Complex.ofRealHom_eq_coe, hv',
      ← mul_smul, ← add_smul, Complex.re_add_im]
  let i := Rep.hom (d := identityArrow) (d' := d)
    (LinearMap.toSpanSingleton ℂ W (d v)) j (by
      intro z
      exact (hj z).symm)
  let p := Rep.hom (d := d) (d' := identityArrow) g (arrowFunctional d g) (fun _ => rfl)
  let : Nontrivial (Rep identityArrow) := Rep.nontrivial_source
  refine split_equiv hind i p (fun x => Rep.ext ?_ ?_)
  · change g (x.target • d v) = x.target
    simp [hg]
  · change g (d (j x.source)) = x.source
    simp [hj, hg]

private def complexFunctional [Module ℝ W] [IsScalarTower ℝ ℂ W] (F : W →ₗ[ℝ] ℝ) :
    W →ₗ[ℂ] ℂ where
  toFun w := ⟨F w, -F (Complex.I • w)⟩
  map_add' x y := by
    apply Complex.ext
    · simp
    · simp [smul_add, add_comm]
  map_smul' z w := by
    have hz : z • w = z.re • w + z.im • (Complex.I • w) := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul]
      simp only [← Complex.coe_algebraMap, algebraMap_smul]
    have hI : Complex.I • (Complex.I • w) = -w := by
      rw [← mul_smul, Complex.I_mul_I, neg_one_smul]
    apply Complex.ext
    · change F (z • w) = (z * ⟨F w, -F (Complex.I • w)⟩).re
      rw [hz]
      simp [Complex.mul_re, smul_eq_mul, sub_eq_add_neg]
    · change -F (Complex.I • (z • w)) = (z * ⟨F w, -F (Complex.I • w)⟩).im
      rw [hz, smul_add, smul_comm Complex.I z.re, smul_comm Complex.I z.im, hI]
      simp [Complex.mul_im, smul_eq_mul]
      ring

private lemma exists_real_valued_functional {v₀ : V} (hv₀ : d v₀ ≠ 0)
    (h : ∀ v w, Complex.I • d v = d w → d w = 0) :
    ∃ g : W →ₗ[ℂ] ℂ, g (d v₀) = 1 ∧ ∀ v, (g (d v)).im = 0 := by
  let : Module ℝ W := Module.restrictScalars ℝ ℂ W
  let : IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W
  let j : V →ₗ[ℝ] W :=
    { toFun := fun v => Complex.I • d v
      map_add' := by simp [smul_add]
      map_smul' := by
        intro r v
        change Complex.I • d (r • v) = (r : ℂ) • (Complex.I • d v)
        rw [LinearMap.map_smulₛₗ]
        exact smul_comm Complex.I (r : ℂ) (d v) }
  have hnot : d v₀ ∉ j.range := by
    rintro ⟨v, hv⟩
    exact hv₀ (h v v₀ hv)
  have hq : j.range.mkQ (d v₀) ≠ 0 := by
    intro hzero
    exact hnot ((Submodule.Quotient.mk_eq_zero j.range).mp hzero)
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one ℝ hq
  let F := g.comp j.range.mkQ
  have hF (v : V) : F (Complex.I • d v) = 0 := by
    change g (j.range.mkQ (j v)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
      (LinearMap.mem_range_self j v), map_zero]
  refine ⟨complexFunctional F, Complex.ext hg ?_, ?_⟩
  · change -F (Complex.I • d v₀) = 0
    simp [hF]
  · intro v
    change -F (Complex.I • d v) = 0
    simp [hF]

/-- In the absence of a complex line, a nonzero real line in the image splits off. -/
private lemma split_real (hind : IsIndecomposable Tri (Rep d)) {v : V} (hv : d v ≠ 0)
    (h : ∀ v w, Complex.I • d v = d w → d w = 0) :
    Nonempty (Rep d ≃ₗ[Tri] Rep inclusionArrow) := by
  obtain ⟨g, hg, him⟩ := exists_real_valued_functional hv h
  let gR := Complex.reLm.comp (arrowFunctional d g)
  let i := Rep.hom (d := inclusionArrow) (d' := d)
    (LinearMap.toSpanSingleton ℂ W (d v)) (LinearMap.toSpanSingleton ℝ V v) (by
      intro r
      exact (LinearMap.map_smulₛₗ d r v).symm)
  let p := Rep.hom (d := d) (d' := inclusionArrow) g gR (by
    intro w
    change g (d w) = ((g (d w)).re : ℂ)
    exact Complex.ext (by simp) (by simpa using him w))
  let : Nontrivial (Rep inclusionArrow) := Rep.nontrivial_source
  refine split_equiv hind i p (fun x => Rep.ext ?_ ?_)
  · change g (x.target • d v) = x.target
    simp [hg]
  · change (g (d (x.source • v))).re = x.source
    simp [hg]

private lemma indecomp_of_equiv {N N' : Type} [AddCommGroup N] [Module Tri N]
    [AddCommGroup N'] [Module Tri N'] (e : N ≃ₗ[Tri] N')
    (h : IsIndecomposable Tri N) : IsIndecomposable Tri N' := by
  let : Nontrivial N := h.1
  refine ⟨e.injective.nontrivial, fun P Q hd hs => ?_⟩
  let S := (Submodule.orderIsoMapComap e).symm
  have hd' : Disjoint (S P) (S Q) := by
    rw [disjoint_iff, ← S.map_inf, disjoint_iff.mp hd, S.map_bot]
  have hs' : S P ⊔ S Q = ⊤ := by rw [← S.map_sup, hs, S.map_top]
  rcases h.2 _ _ hd' hs' with hb | hb
  · exact Or.inl (S.injective (hb.trans S.map_bot.symm))
  · exact Or.inr (S.injective (hb.trans S.map_bot.symm))

end Classification

private structure Model where
  carrier : Type
  group : AddCommGroup carrier
  action : @Module Tri carrier _ group.toAddCommMonoid
  finite : @Module.Finite Tri carrier _ group.toAddCommMonoid action

private def modelOf {W V : Type} [AddCommGroup W] [Module ℂ W] [Module ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℝ W] [AddCommGroup V] [Module ℝ V]
    [Module.Finite ℝ V] (d : V →ₛₗ[Complex.ofRealHom] W) : Model :=
  ⟨Rep d, inferInstance, inferInstance, rep_finite d⟩

private def models : Fin 4 → Model :=
  ![modelOf simpleTargetArrow, modelOf simpleSourceArrow,
    modelOf inclusionArrow, modelOf identityArrow]

private lemma repFinite : IsRepFinite Tri := by
  classical
  refine ⟨4, (fun i => (models i).carrier), (fun i => (models i).group),
    (fun i => (models i).action), (fun i => (models i).finite), ?_⟩
  intro N _ _ _ hN
  let e := asRep N
  have hind := indecomp_of_equiv e hN
  by_cases hV : ∃ v : Source N, v ≠ 0
  · obtain ⟨v, hv⟩ := hV
    by_cases hker : ∃ u : Source N, u ≠ 0 ∧ arrowOf N u = 0
    · obtain ⟨u, hu, hdu⟩ := hker
      obtain ⟨s⟩ := split_source hind hu hdu
      refine ⟨1, ?_⟩
      change Nonempty (N ≃ₗ[Tri] Rep simpleSourceArrow)
      exact ⟨e.trans s⟩
    · have hdv : arrowOf N v ≠ 0 := fun h => hker ⟨v, hv, h⟩
      by_cases hline : ∃ u w : Source N, arrowOf N w ≠ 0 ∧
          Complex.I • arrowOf N u = arrowOf N w
      · obtain ⟨u, w, hw, hu⟩ := hline
        have hdu : arrowOf N u ≠ 0 := by
          intro hz
          rw [hz, smul_zero] at hu
          exact hw hu.symm
        obtain ⟨s⟩ := split_complex hind hdu hu.symm
        refine ⟨3, ?_⟩
        change Nonempty (N ≃ₗ[Tri] Rep identityArrow)
        exact ⟨e.trans s⟩
      · have h : ∀ u w : Source N, Complex.I • arrowOf N u = arrowOf N w →
            arrowOf N w = 0 := fun u w heq => Classical.byContradiction
              (fun hne => hline ⟨u, w, hne, heq⟩)
        obtain ⟨s⟩ := split_real hind hdv h
        refine ⟨2, ?_⟩
        change Nonempty (N ≃ₗ[Tri] Rep inclusionArrow)
        exact ⟨e.trans s⟩
  · have hV' (v : Source N) : v = 0 := Classical.byContradiction (fun h => hV ⟨v, h⟩)
    let : Nontrivial (Rep (arrowOf N)) := hind.1
    obtain ⟨x, hx⟩ := exists_ne (0 : Rep (arrowOf N))
    have hw : x.target ≠ 0 := fun h => hx (Rep.ext h (hV' x.source))
    obtain ⟨s⟩ := split_target hind hV' hw
    refine ⟨0, ?_⟩
    change Nonempty (N ≃ₗ[Tri] Rep simpleTargetArrow)
    exact ⟨e.trans s⟩

private abbrev Counterexample := Rep identityArrow

private lemma target_generator_mem (P : Submodule Tri Counterexample) (hP : P ≠ ⊥) :
    Rep.mk 1 0 ∈ P := by
  obtain ⟨x, hx, hn⟩ := P.ne_bot_iff.mp hP
  by_cases hw : x.target = 0
  · have hv : x.source ≠ 0 := fun h => hn (Rep.ext hw h)
    have hm := P.smul_mem (Tri.mk 0 x.source⁻¹ 0) hx
    have he : Tri.mk 0 x.source⁻¹ 0 • x = Rep.mk 1 0 := by
      apply Rep.ext <;> simp [hv, smul_eq_mul]
    rwa [he] at hm
  · have hm := P.smul_mem (Tri.mk x.target⁻¹ 0 0) hx
    have he : Tri.mk x.target⁻¹ 0 0 • x = Rep.mk 1 0 := by
      apply Rep.ext <;> simp [hw, smul_eq_mul]
    rwa [he] at hm

private lemma counterexample_indecomp : IsIndecomposable Tri Counterexample := by
  refine ⟨Rep.nontrivial_target, fun P Q hd _ => ?_⟩
  by_cases hp : P = ⊥
  · exact Or.inl hp
  right
  by_contra hq
  have h : Rep.mk 1 0 ∈ P ⊓ Q := ⟨target_generator_mem P hp, target_generator_mem Q hq⟩
  rw [disjoint_iff.mp hd, Submodule.mem_bot] at h
  exact one_ne_zero (congrArg Rep.target h)

private instance : IsSimpleModule Tri (Rep simpleSourceArrow) := by
  refine isSimpleModule_iff_toSpanSingleton_surjective.mpr ⟨Rep.nontrivial_source, ?_⟩
  intro x hx y
  have hv : x.source ≠ 0 := fun h => hx (Rep.ext (Subsingleton.elim _ _) h)
  refine ⟨Tri.r (y.source / x.source), Rep.ext (Subsingleton.elim _ _) ?_⟩
  simp [LinearMap.toSpanSingleton_apply, Tri.r, smul_eq_mul, div_mul_cancel₀ _ hv]

private def sourceQuotient (φ : ℂ →ₗ[ℝ] ℝ) :
    Counterexample →ₗ[Tri] Rep simpleSourceArrow :=
  Rep.hom 0 φ (by simp)

private lemma counterexample_nonlocal : ¬ IsLocalModule Tri Counterexample := by
  have hre : Function.Surjective (sourceQuotient Complex.reLm) := by
    intro x
    refine ⟨Rep.mk 0 (x.source : ℂ), Rep.ext (Subsingleton.elim _ _) ?_⟩
    change ((x.source : ℂ)).re = x.source
    exact Complex.ofReal_re _
  have him : Function.Surjective (sourceQuotient Complex.imLm) := by
    intro x
    refine ⟨Rep.mk 0 ((x.source : ℂ) * Complex.I), Rep.ext (Subsingleton.elim _ _) ?_⟩
    change ((x.source : ℂ) * Complex.I).im = x.source
    simp
  rintro ⟨S, -, hS⟩
  have heq : (sourceQuotient Complex.reLm).ker = (sourceQuotient Complex.imLm).ker :=
    (hS _ (LinearMap.isCoatom_ker_of_surjective hre)).trans
      (hS _ (LinearMap.isCoatom_ker_of_surjective him)).symm
  have hmem : Rep.mk 0 Complex.I ∈ (sourceQuotient Complex.reLm).ker := by
    apply LinearMap.mem_ker.mpr
    exact Rep.ext (Subsingleton.elim _ _) Complex.I_re
  rw [heq, LinearMap.mem_ker] at hmem
  exact one_ne_zero (Complex.I_im.symm.trans (congrArg Rep.source hmem))

private def timesI : Counterexample →ₗ[Tri] Counterexample :=
  let g := LinearMap.toSpanSingleton ℂ ℂ Complex.I
  Rep.hom g (g.restrictScalars ℝ) (fun _ => rfl)

@[simp] private lemma timesI_target (x : Counterexample) :
    (timesI x).target = x.target * Complex.I := rfl

@[simp] private lemma timesI_source (x : Counterexample) :
    (timesI x).source = x.source * Complex.I := rfl

/-- A map that hits a nonzero source coordinate generates the module using two copies. -/
private lemma inFac_of_hit {X : Type} [AddCommGroup X] [Module Tri X]
    (g : X →ₗ[Tri] Counterexample) (x : X) (hx : (g x).source ≠ 0) :
    InFac Tri X Counterexample := by
  let t := (g x).source
  have ht : t ≠ 0 := hx
  refine ⟨2, by decide, (g.comp (LinearMap.proj 0)) +
    ((timesI.comp g).comp (LinearMap.proj 1)), ?_⟩
  intro y
  let z := y.source / t
  let x₀ := Tri.mk 0 (y.target / t) z.re • x
  let x₁ := Tri.mk 0 0 z.im • x
  refine ⟨![x₀, x₁], Rep.ext ?_ ?_⟩
  · change (g x₀).target + (timesI (g x₁)).target = y.target
    simp [x₀, x₁, smul_eq_mul, ← show t = (g x).source from rfl, div_mul_cancel₀ _ ht]
  · change (g x₀).source + (timesI (g x₁)).source = y.source
    calc
      _ = ((z.re : ℂ) + z.im * Complex.I) * t := by
        simp only [x₀, x₁, timesI_source, LinearMap.map_smul, Rep.source_smul, Tri.right_mk,
          Complex.real_smul]
        change (z.re : ℂ) * t + (z.im : ℂ) * (t * Complex.I) = _
        ring
      _ = y.source := by rw [Complex.re_add_im, div_mul_cancel₀ _ ht]

private lemma counterexample_facPrime : IsFacPrime Tri Counterexample := by
  classical
  intro X _ _ Y _ _ h
  by_cases hX : InFac Tri X Counterexample
  · exact Or.inl hX
  by_cases hY : InFac Tri Y Counterexample
  · exact Or.inr hY
  exfalso
  obtain ⟨n, -, f, hf⟩ := h
  obtain ⟨z, hz⟩ := hf (Rep.mk 0 1)
  let j := LinearMap.single Tri (fun _ : Fin n => X × Y)
  let proj : Counterexample →+ ℂ :=
    { toFun := Rep.source
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hpiece (i : Fin n) : proj (f (j i (z i))) = 0 := by
    let gX := (f.comp (j i)).comp (LinearMap.inl Tri X Y)
    let gY := (f.comp (j i)).comp (LinearMap.inr Tri X Y)
    have h₁ : proj (gX (z i).1) = 0 := by
      by_contra hne
      exact hX (inFac_of_hit gX (z i).1 hne)
    have h₂ : proj (gY (z i).2) = 0 := by
      by_contra hne
      exact hY (inFac_of_hit gY (z i).2 hne)
    have hsplit : LinearMap.inl Tri X Y (z i).1 + LinearMap.inr Tri X Y (z i).2 = z i := by
      apply Prod.ext <;> simp
    calc
      _ = proj (gX (z i).1) + proj (gY (z i).2) := by
        conv_lhs => rw [← hsplit]
        simp only [map_add]
        rfl
      _ = 0 := by rw [h₁, h₂, add_zero]
  have hsum : (∑ i, j i (z i)) = z := LinearMap.sum_single_apply _ z
  have hsource : proj (f z) = 0 := calc
    _ = ∑ i, proj (f (j i (z i))) := by
      conv_lhs => rw [← hsum]
      rw [map_sum, map_sum]
    _ = 0 := by simp [hpiece]
  rw [hz] at hsource
  exact one_ne_zero hsource

end

end OMA.Mo509079

open OMA.Mo509079 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509079.main) := by
  intro h
  let : Module.Finite Tri Counterexample := rep_finite identityArrow
  exact counterexample_nonlocal
    (h ℝ Tri repFinite Counterexample counterexample_indecomp counterexample_facPrime)
