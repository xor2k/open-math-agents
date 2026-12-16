import OMAStatements.S_mo_354677

open OMA.S_mo_354677

namespace HopfProof

private lemma cancelDouble {T : Type} (add : T → T → T) (neg : T → T) (z : T)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (inv : ∀ a, add (neg a) a = z) (left : ∀ a, add z a = a)
    {x : T} (h : add x x = x) : x = z := by
  have e := congrArg (add (neg x)) h
  rw [← assoc, inv, left] at e
  exact e

private lemma cancelGraded (G : GradedAbGroup) {n : Int} {x : G.carrier n}
    (h : G.add x x = x) : x = G.zero n :=
  cancelDouble G.add G.neg (G.zero n) G.add_assoc G.add_left_neg G.zero_add h

private lemma restricted (F : StableHomotopyFramework) (H : GradedModule F.hzRing)
    (n : Int) (x : H.carrier n) :
    (restrictModule F.unitMap H).smul F.eta x = H.zero (1 + n) := by
  change H.smul (F.unitMap.toFun 1 F.eta) x = _
  rw [F.hz_concentrated 1 (by decide) (F.unitMap.toFun 1 F.eta)]
  apply cancelGraded H.toGradedAbGroup
  rw [← H.add_smul, F.hzRing.zero_add]

private lemma invariant (F : StableHomotopyFramework) (M : GradedModule F.sphereRing)
    (h : StablyEquivToAbelianGroupSpectrum F M) (n : Int) (x : M.carrier n) :
    M.smul F.eta x = M.zero (1 + n) := by
  obtain ⟨H, ⟨e⟩⟩ := h
  have he : e.toFun (1 + n) (M.smul F.eta x) = e.toFun (1 + n) (M.zero (1 + n)) := by
    rw [e.map_smul, e.map_zero]
    exact restricted F H n (e.toFun n x)
  have hi := congrArg (e.invFun (1 + n)) he
  rw [e.left_inv, e.left_inv] at hi
  exact hi

private lemma sphere (F : StableHomotopyFramework) :
    ¬ StablyEquivToAbelianGroupSpectrum F (sphereModule F) := by
  intro h
  have e := invariant F (sphereModule F) h 0 F.sphereRing.one
  change F.sphereRing.mul F.eta F.sphereRing.one = F.sphereRing.zero (1 + 0) at e
  rw [F.sphereRing.mul_one] at e
  exact F.eta_ne_zero e

-- Project homogeneous scalars to degree zero.
private def proj (R : GradedRing) {m : Int} (r : R.carrier m) : R.carrier 0 :=
  if h : m = 0 then h ▸ r else R.zero 0

private lemma proj_zero (R : GradedRing) (m : Int) :
    proj R (R.zero m) = R.zero 0 := by
  by_cases h : m = 0
  · subst m
    rfl
  · simp only [proj, dif_neg h]

private lemma proj_add (R : GradedRing) {m : Int} (r s : R.carrier m) :
    proj R (R.add r s) = R.add (proj R r) (proj R s) := by
  by_cases h : m = 0
  · subst m
    rfl
  · simp only [proj, dif_neg h, R.zero_add]

private lemma zeroMul (R : GradedRing) {m n : Int} (s : R.carrier n) :
    R.mul (R.zero m) s = R.zero (m + n) := by
  apply cancelGraded R.toGradedAbGroup
  rw [← R.add_mul, R.zero_add]

private lemma mulZero (R : GradedRing) {m n : Int} (r : R.carrier m) :
    R.mul r (R.zero n) = R.zero (m + n) := by
  apply cancelGraded R.toGradedAbGroup
  rw [← R.mul_add, R.add_zero]

private lemma proj_mul (F : StableHomotopyFramework) {m n : Int}
    (r : F.hzRing.carrier m) (s : F.hzRing.carrier n) :
    proj F.hzRing (F.hzRing.mul r s) =
      F.hzRing.mul (proj F.hzRing r) (proj F.hzRing s) := by
  by_cases hm : m = 0
  · subst m
    by_cases hn : n = 0
    · subst n
      rfl
    · rw [F.hz_concentrated n hn s, mulZero, proj_zero, proj_zero, mulZero]
      <;> rfl
  · rw [F.hz_concentrated m hm r, zeroMul, proj_zero, proj_zero, zeroMul]
    <;> rfl

-- Each component embeds additively in A with image supported at d.
private structure Fiber (A : AbGroup) (p : Prop) where
  group : AbGroup
  read : group.carrier → A.carrier
  inj : ∀ {x y}, read x = read y → x = y
  map_add : ∀ x y, read (group.add x y) = A.add (read x) (read y)
  vanish : ¬ p → ∀ x, read x = A.zero
  put : A.carrier → group.carrier
  read_put : ∀ a, (¬ p → a = A.zero) → read (put a) = a

private def trivialGroup : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := by intros; rfl
  zero_add := by intros; rfl
  add_zero := by intros; rfl
  add_left_neg := by intros; rfl
  add_comm := by intros; rfl

private def fiber (A : AbGroup) (d n : Int) : Fiber A (n = d) :=
  if h : n = d then
    { group := A
      read := id
      inj := fun e => e
      map_add := fun _ _ => rfl
      vanish := fun hn => False.elim (hn h)
      put := id
      read_put := fun _ _ => rfl }
  else
    { group := trivialGroup
      read := fun _ => A.zero
      inj := fun _ => rfl
      map_add := fun _ _ => (A.zero_add A.zero).symm
      vanish := fun _ _ => rfl
      put := fun _ => ()
      read_put := fun _ ha => (ha h).symm }

private lemma fiber_type (A : AbGroup) (d n : Int) :
    (fiber A d n).group.carrier = sliceCarrier A.carrier d n := by
  by_cases h : n = d <;> simp only [fiber, sliceCarrier, h, ↓reduceDIte, ↓reduceIte] <;> rfl

private abbrev pieces (A : AbGroup) (d : Int) : GradedAbGroup where
  carrier n := (fiber A d n).group.carrier
  zero n := (fiber A d n).group.zero
  add := fun {n} => (fiber A d n).group.add
  neg := fun {n} => (fiber A d n).group.neg
  add_assoc := fun {n} => (fiber A d n).group.add_assoc
  zero_add := fun {n} => (fiber A d n).group.zero_add
  add_zero := fun {n} => (fiber A d n).group.add_zero
  add_left_neg := fun {n} => (fiber A d n).group.add_left_neg
  add_comm := fun {n} => (fiber A d n).group.add_comm

private lemma read_cast (A : AbGroup) (d : Int) {i j : Int} (h : i = j)
    (x : (pieces A d).carrier i) :
    (fiber A d j).read (h ▸ x : (pieces A d).carrier j) = (fiber A d i).read x := by
  cases h
  rfl

section Slice

variable (F : StableHomotopyFramework) (A : AbGroup) (d : Int)
    (act : F.hzRing.carrier 0 → A.carrier → A.carrier)
    (unitAct : ∀ a, act F.hzRing.one a = a)
    (comp : ∀ r s a, act (F.hzRing.mul (m := 0) (n := 0) r s) a = act r (act s a))
    (dist : ∀ r a b, act r (A.add a b) = A.add (act r a) (act r b))
    (linear : ∀ r s a, act (F.hzRing.add r s) a = A.add (act r a) (act s a))

private def scale {m n : Int} (r : F.hzRing.carrier m) (x : (pieces A d).carrier n) :
    (pieces A d).carrier (m + n) :=
  (fiber A d (m + n)).put (act (proj F.hzRing r) ((fiber A d n).read x))

include dist linear in
private lemma read_scale {m n : Int} (r : F.hzRing.carrier m) (x : (pieces A d).carrier n) :
    (fiber A d (m + n)).read (scale F A d act r x) =
      act (proj F.hzRing r) ((fiber A d n).read x) := by
  apply (fiber A d (m + n)).read_put
  intro h
  by_cases hm : m = 0
  · have hn : n ≠ d := by rw [hm, Int.zero_add] at h; exact h
    rw [(fiber A d n).vanish hn]
    apply cancelDouble A.add A.neg A.zero A.add_assoc A.add_left_neg A.zero_add
    rw [← dist, A.zero_add]
  · rw [F.hz_concentrated m hm r, proj_zero]
    apply cancelDouble A.add A.neg A.zero A.add_assoc A.add_left_neg A.zero_add
    rw [← linear, F.hzRing.zero_add]

include unitAct comp dist linear in
private lemma slice :
    ∃ M : GradedModule F.sphereRing,
      (∀ n : Int, M.carrier n = sliceCarrier A.carrier d n) ∧
      StablyEquivToAbelianGroupSpectrum F M := by
  have action := @read_scale F A d act dist linear
  let H : GradedModule F.hzRing := {
    toGradedAbGroup := pieces A d
    smul := scale F A d act
    one_smul := fun {n} x => by
      apply (fiber A d (0 + n)).inj
      rw [action, read_cast]
      exact unitAct _
    mul_smul := fun {m n k} r s x => by
      apply (fiber A d (m + n + k)).inj
      rw [action, read_cast, action, action, proj_mul, comp]
    smul_add := fun {m n} r x y => by
      apply (fiber A d (m + n)).inj
      dsimp only [pieces]
      rw [action, (fiber A d n).map_add, (fiber A d (m + n)).map_add, action, action, dist]
    add_smul := fun {m n} r s x => by
      apply (fiber A d (m + n)).inj
      dsimp only [pieces]
      rw [action, (fiber A d (m + n)).map_add, action, action, proj_add, linear] }
  refine ⟨restrictModule F.unitMap H, fiber_type A d, H, ⟨?_⟩⟩
  exact {
    toFun := fun _ x => x
    invFun := fun _ x => x
    left_inv := fun _ _ => rfl
    right_inv := fun _ _ => rfl
    map_zero := fun _ => rfl
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl }

end Slice

-- The framework permits a constant graded ring and the zero ring as target.
private lemma constant_cast {i j : Int} (h : i = j) (x : Int) :
    Eq.ndrec (motive := fun _ : Int => Int) x h = x := by
  cases h
  rfl

private def source : GradedRing where
  carrier := fun _ => Int
  zero := fun _ => 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_left_neg := by intro n a; exact Int.add_left_neg a
  add_comm := Int.add_comm
  one := 1
  mul := fun a b => a * b
  mul_one := fun {m} a => (Int.mul_one a).trans (constant_cast (Int.add_zero m).symm a).symm
  one_mul := fun {n} a => (Int.one_mul a).trans (constant_cast (Int.zero_add n).symm a).symm
  mul_assoc := fun {m n k} a b c =>
    (Int.mul_assoc a b c).trans (constant_cast (Int.add_assoc m n k).symm _).symm
  mul_add := Int.mul_add
  add_mul := Int.add_mul

private def target : GradedRing where
  carrier := fun _ => Unit
  zero := fun _ => ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := by intros; rfl
  zero_add := by intros; rfl
  add_zero := by intros; rfl
  add_left_neg := by intros; rfl
  add_comm := by intros; rfl
  one := ()
  mul := fun _ _ => ()
  mul_one := by intros; rfl
  one_mul := by intros; rfl
  mul_assoc := by intros; rfl
  mul_add := by intros; rfl
  add_mul := by intros; rfl

private def model : StableHomotopyFramework where
  sphereRing := source
  hzRing := target
  unitMap := {
    toFun := fun _ _ => ()
    map_zero := fun _ => rfl
    map_add := fun _ _ => rfl
    map_one := rfl
    map_mul := fun _ _ => rfl }
  hz_concentrated := fun _ _ _ => rfl
  eta := (1 : Int)
  eta_ne_zero := by change (1 : Int) ≠ 0; decide

end HopfProof

open HopfProof

theorem OMA.solution : type_of% @OMA.S_mo_354677.main :=
  ⟨restricted, invariant, sphere, slice, ⟨model⟩⟩
