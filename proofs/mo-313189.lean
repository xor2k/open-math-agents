import OMAStatements.S_mo_313189

open OMA.S_mo_313189
namespace Calculus

theorem az (G : AbGrp) (x : G.Carrier) : G.add x G.zero = x := by
  rw [G.add_comm, G.zero_add]

theorem subEq (G : AbGrp) (x y : G.Carrier) :
    G.add x (G.neg y) = G.zero ↔ x = y := by
  constructor
  · intro h
    have e := congrArg (fun z => G.add z y) h
    rwa [G.add_assoc, G.neg_add_cancel, az, G.zero_add] at e
  · rintro rfl
    rw [G.add_comm, G.neg_add_cancel]

theorem cancel (G : AbGrp) {x y : G.Carrier} (h : G.add x y = y) : x = G.zero := by
  have e := congrArg (fun z => G.add z (G.neg y)) h
  rwa [G.add_assoc, (subEq G y y).mpr rfl, az] at e

theorem mz {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply cancel B (y := f.toFun A.zero)
  rw [← f.map_add, A.zero_add]

theorem nz (G : AbGrp) : G.neg G.zero = G.zero := by
  simpa only [az] using G.neg_add_cancel G.zero

variable (C : AddCat) {X Y Z : C.Obj}

theorem zl (f : (C.Hom X Y).Carrier) :
    C.comp (C.Hom Y Z).zero f = (C.Hom X Z).zero :=
  mz (A := C.Hom Y Z) (B := C.Hom X Z) ⟨fun g => C.comp g f, fun _ _ => C.comp_add_left _ _ _⟩

theorem zr (g : (C.Hom Y Z).Carrier) :
    C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero :=
  mz (A := C.Hom X Y) (B := C.Hom X Z) ⟨fun f => C.comp g f, C.comp_add_right g⟩

theorem orth {W : C.Obj} (p s e : (C.Hom W W).Carrier)
    (h : (C.Hom W W).add e s = C.id W) (l : C.comp p s = p) (r : C.comp s p = p) :
    C.comp p e = (C.Hom W W).zero ∧ C.comp e p = (C.Hom W W).zero := by
  constructor
  · apply cancel _ (y := C.comp p s)
    rw [← C.comp_add_right, h, C.comp_id, l]
  · apply cancel _ (y := C.comp s p)
    rw [← C.comp_add_left, h, C.id_comp, r]

variable {C D : AddCat} (F : ReducedFunctor C D)

theorem proj (X Y : C.Obj) :
    let e := crossEffectIdem F X Y
    let p := F.map (C.comp (C.inl X Y) (C.fst X Y))
    let q := F.map (C.comp (C.inr X Y) (C.snd X Y))
    D.comp e e = e ∧ D.comp p e = (D.Hom _ _).zero ∧ D.comp e p = (D.Hom _ _).zero ∧
      D.comp q e = (D.Hom _ _).zero ∧ D.comp e q = (D.Hom _ _).zero := by
  intro e p q
  let W := F.obj (C.biproduct X Y)
  let H := D.Hom W W
  let s := H.add p q
  have h : H.add e s = D.id W := by
    change H.add (H.add (D.id W) (H.neg s)) s = _
    rw [H.add_assoc, H.neg_add_cancel, az]
  have pp : D.comp p p = p := by
    unfold p
    rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.fst X Y), C.fst_inl, C.id_comp]
  have qq : D.comp q q = q := by
    unfold q
    rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.snd X Y), C.snd_inr, C.id_comp]
  have pq : D.comp p q = H.zero := by
    unfold p q
    rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.fst X Y), C.fst_inr, zl, zr, F.map_zero]
  have qp : D.comp q p = H.zero := by
    unfold p q
    rw [← F.map_comp, C.comp_assoc, ← C.comp_assoc (C.snd X Y), C.snd_inl, zl, zr, F.map_zero]
  have a := orth D p s e h (by unfold s H; rw [D.comp_add_right, pp, pq]; exact az H p)
    (by unfold s H; rw [D.comp_add_left, pp, qp]; exact az H p)
  have b := orth D q s e h (by unfold s H; rw [D.comp_add_right, qp, qq]; exact H.zero_add q)
    (by unfold s H; rw [D.comp_add_left, pq, qq]; exact H.zero_add q)
  refine ⟨?_, a.1, a.2, b⟩
  have t := congrArg (fun z => D.comp z e) h
  dsimp only [s, H] at t
  rwa [D.comp_add_left, D.comp_add_left, a.1, b.1, AbGrp.zero_add, az, D.id_comp] at t

theorem additive : IsAdditiveFunctor F ↔ ∀ X Y, crossEffectIdem F X Y = (D.Hom _ _).zero := by
  constructor
  · intro h X Y
    apply (subEq _ _ _).mpr
    rw [← h, C.biprod_id, F.map_id]
  · intro h X Y f g
    let u := (C.Hom X (C.biproduct Y Y)).add (C.comp (C.inl Y Y) f) (C.comp (C.inr Y Y) g)
    let v := (C.Hom (C.biproduct Y Y) Y).add (C.fst Y Y) (C.snd Y Y)
    have a : C.comp (C.fst Y Y) u = f := by
      unfold u
      rw [C.comp_add_right, ← C.comp_assoc, ← C.comp_assoc, C.fst_inl, C.fst_inr,
        C.id_comp, zl, az]
    have b : C.comp (C.snd Y Y) u = g := by
      unfold u
      rw [C.comp_add_right, ← C.comp_assoc, ← C.comp_assoc, C.snd_inl, C.snd_inr,
        C.id_comp, zl, AbGrp.zero_add]
    have c : C.comp v (C.inl Y Y) = C.id Y := by
      unfold v
      rw [C.comp_add_left, C.fst_inl, C.snd_inl, az]
    have d : C.comp v (C.inr Y Y) = C.id Y := by
      unfold v
      rw [C.comp_add_left, C.fst_inr, C.snd_inr, AbGrp.zero_add]
    have t : C.comp v u = (C.Hom X Y).add f g := by
      unfold v
      rw [C.comp_add_left, a, b]
    have j := (subEq _ _ _).mp (h Y Y)
    rw [← t, F.map_comp, ← D.comp_id (F.map v), j, D.comp_add_right, D.comp_add_left,
      ← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_comp,
      ← C.comp_assoc v, ← C.comp_assoc v (C.inr Y Y), c, d, C.id_comp, C.id_comp, a, b]

def cone : ChainCpx where
  obj
    | 0 | 1 => intAbGrp
    | _ + 2 => zeroAbGrp
  d
    | 0 => mulTwoZ0.f 0
    | 1 => ⟨fun _ => (0 : Int), fun _ _ => rfl⟩
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  d_sq
    | 0, _ | 1, _ | _ + 2, _ => rfl

def inc : ChainMap Z0 cone where
  f
    | 0 => (chainId Z0).f 0
    | 1 => Z0.d 0
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ | 1, _ | _ + 2, _ => rfl

def out : ChainMap cone (chSusp Z0) where
  f
    | 0 => ⟨fun _ => (), fun _ _ => rfl⟩
    | 1 => (chainId Z0).f 0
    | _ + 2 => ⟨fun _ => (), fun _ _ => rfl⟩
  comm
    | 0, _ | 1, _ | _ + 2, _ => rfl

theorem kills : ChainHomotopic (chainComp inc mulTwoZ0) (chainZero _ _) := by
  refine ⟨(fun | 0 => (chainId Z0).f 0 | _ + 1 => ⟨fun _ => (), fun _ _ => rfl⟩), ?_, ?_⟩
  · intro x
    exact Int.add_zero _
  · intro n x
    cases n <;> rfl

theorem trivialSusp (f : ChainMap Z0 (chSusp Z0)) :
    ChainHomotopic f (chainZero _ _) := by
  refine ⟨fun n => (chainZero Z0 Z0).f n, fun _ => rfl, ?_⟩
  intro n x
  cases n with
  | zero =>
    have e := mz (f.f 1)
    change (f.f 1).toFun x = (0 : Int) at e
    dsimp only [chainZero]
    rw [e]
    rfl
  | succ => rfl

theorem noCoker : ¬ ∃ (Q : ChainCpx) (q : ChainMap Z0 Q), IsHoCokernel mulTwoZ0 q := by
  rintro ⟨Q, q, ⟨h, univ⟩⟩
  obtain ⟨u, k, hk, _⟩ := (univ cone inc kills).1
  obtain ⟨s, _, hs⟩ := (univ (chSusp Z0) (chainZero _ _) (trivialSusp _)).2
    (chainComp out u) (chainZero _ _) (trivialSusp _) (trivialSusp _)
  obtain ⟨t, ht, _⟩ := h
  let x := (q.f 0).toFun (1 : Int)
  let y := (t 0).toFun (1 : Int)
  have dy : (Q.d 0).toFun y = (Q.obj 0).add x x := by
    have e := ht (1 : Int)
    change (Q.obj 0).add ((q.f 0).toFun ((Z0.obj 0).add (1 : Int) (1 : Int)))
      ((Q.obj 0).neg (Q.obj 0).zero) = _ at e
    rw [nz, az] at e
    exact e.symm.trans ((q.f 0).map_add _ _)
  have a := hk (1 : Int)
  change (show Int from (u.f 0).toFun x) + -(1 : Int) =
    (show Int from (k 0).toFun (1 : Int)) + (show Int from (k 0).toFun (1 : Int)) at a
  have b := hs 0 y
  rw [dy, (s 0).map_add] at b
  change (show Int from (u.f 1).toFun y) + -(0 : Int) =
    (0 : Int) + ((show Int from (s 0).toFun x) + (show Int from (s 0).toFun x)) at b
  have c := u.comm 0 y
  rw [dy, (u.f 0).map_add] at c
  change (show Int from (u.f 1).toFun y) + (show Int from (u.f 1).toFun y) =
    (show Int from (u.f 0).toFun x) + (show Int from (u.f 0).toFun x) at c
  omega

theorem extMap {U V : ChainCpx} {f g : ChainMap U V}
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  have t : f.f = g.f := by
    funext n
    have e := funext (h n)
    generalize f.f n = a, g.f n = b at e ⊢
    cases a
    cases b
    congr
  cases f
  cases g
  congr

theorem jm (F : ChFunctor) (h : ∀ X Y, chCrossEffectIdem F X Y = chainZero _ _)
    (X : ChainCpx) (n : Nat) : JM1IsIdentityAt F X n := by
  intro w
  unfold jmCounit
  rw [h]
  exact mz ((F.map (chFold X)).f n)

theorem loops (k : Nat) {U V : ChainCpx} (f : ChainMap U V)
    (h : ∀ n, IsBijective (f.f n).toFun) (n : Nat) :
    IsBijective ((iterLoopMap k f).f n).toFun := by
  induction k generalizing U V with
  | zero => exact h n
  | succ k ih => exact ih (chLoopMap f) (fun i => h (i+1))

def assembly (F : ChFunctor) : GoodwillieAssembly F where
  α _ := chainZero _ _
  nat f := by
    apply extMap
    intro n x
    exact mz ((chLoopMap (F.map (chSuspMap f))).f n)

theorem loopZero (k : Nat) {U V : ChainCpx} (f : ChainMap U V)
    (h : ∀ n x, (f.f n).toFun x = (V.obj n).zero) (n : Nat) (x) :
    ((iterLoopMap k f).f n).toFun x = ((iterLoop k V).obj n).zero := by
  induction k generalizing U V with
  | zero => exact h n x
  | succ k ih => exact ih (chLoopMap f) (fun i => h (i+1)) x

theorem gw (F : ChFunctor) (X : ChainCpx) (n : Nat) :
    G1VanishesAt F (assembly F) X n := by
  intro k y
  exact ⟨1, loopZero k ((assembly F).α (iterSusp k X)) (fun _ _ => rfl) n y⟩

def same : ChFunctor where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_zero _ _ := rfl

theorem sameZero (X Y : ChainCpx) : chCrossEffectIdem same X Y = chainZero _ _ := by
  apply extMap
  intro n x
  dsimp only [chCrossEffectIdem, chainAdd, chainNeg, chainZero, chainId, same, chainComp,
    chInl, chInr, chFst, chSnd]
  apply (subEq _ _ _).mpr
  change x = ((X.obj n).add x.1 (X.obj n).zero, (Y.obj n).add (Y.obj n).zero x.2)
  rw [az, AbGrp.zero_add]
  rfl

abbrev Dual (G : AbGrp) := AbHom G intAbGrp

def plus {G : AbGrp} (f g : Dual G) : Dual G where
  toFun x := intAbGrp.add (f.toFun x) (g.toFun x)
  map_add x y := by
    rw [f.map_add, g.map_add]
    rw [intAbGrp.add_assoc, ← intAbGrp.add_assoc (f.toFun y),
      intAbGrp.add_comm (f.toFun y), intAbGrp.add_assoc, intAbGrp.add_assoc]

def pull {G H : AbGrp} (u : AbHom G H) (f : Dual H) : Dual G where
  toFun x := f.toFun (u.toFun x)
  map_add x y := by rw [u.map_add, f.map_add]

def forms (G : AbGrp) : AbGrp where
  Carrier := { b : Dual G → Dual G → Int //
    (∀ f g h, b (plus f g) h = b f h + b g h) ∧
    (∀ f g h, b f (plus g h) = b f g + b f h) }
  zero := ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add b c := ⟨fun f g => b.val f g + c.val f g, by
    constructor
    · intro f g h
      dsimp only
      rw [b.property.1, c.property.1]
      omega
    · intro f g h
      dsimp only
      rw [b.property.2, c.property.2]
      omega⟩
  neg b := ⟨fun f g => -b.val f g, by
    constructor
    · intro f g h
      dsimp only
      rw [b.property.1]
      omega
    · intro f g h
      dsimp only
      rw [b.property.2]
      omega⟩
  add_assoc _ _ _ := Subtype.ext (funext fun _ => funext fun _ => Int.add_assoc _ _ _)
  add_comm _ _ := Subtype.ext (funext fun _ => funext fun _ => Int.add_comm _ _)
  zero_add _ := Subtype.ext (funext fun _ => funext fun _ => Int.zero_add _)
  neg_add_cancel _ := Subtype.ext (funext fun _ => funext fun _ => Int.add_left_neg _)

def act {G H : AbGrp} (u v : AbHom G H) : AbHom (forms G) (forms H) where
  toFun b := ⟨fun f g => b.val (pull u f) (pull v g),
    fun f g h => b.property.1 (pull u f) (pull u g) (pull v h),
    fun f g h => b.property.2 (pull u f) (pull v g) (pull v h)⟩
  map_add _ _ := rfl

theorem dualExt {G : AbGrp} {f g : Dual G} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f
  cases g
  have := funext h
  congr

theorem vanish {G : AbGrp} (b : (forms G).Carrier) (f g : Dual G)
    (h : (∀ x, f.toFun x = intAbGrp.zero) ∨ (∀ x, g.toFun x = intAbGrp.zero)) :
    b.val f g = 0 := by
  cases h with
  | inl e =>
    have t : plus f f = f := dualExt fun x => by
      change intAbGrp.add (f.toFun x) (f.toFun x) = _
      rw [e]; rfl
    have a := b.property.1 f f g
    rw [t] at a
    omega
  | inr e =>
    have t : plus g g = g := dualExt fun x => by
      change intAbGrp.add (g.toFun x) (g.toFun x) = _
      rw [e]; rfl
    have a := b.property.2 f g g
    rw [t] at a
    omega

def quadObj (X : ChainCpx) : ChainCpx where
  obj n := forms (X.obj n)
  d n := ⟨fun _ => (forms (X.obj n)).zero, fun _ _ => ((forms (X.obj n)).zero_add _).symm⟩
  d_sq _ _ := rfl

def quad : ChFunctor where
  obj := quadObj
  map u := ⟨fun n => act (u.f n) (u.f n), fun n _ => (mz (act (u.f n) (u.f n))).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_zero X Y := by
    apply extMap
    intro n b
    apply Subtype.ext
    funext f g
    exact vanish (G := X.obj n) b (pull ((chainZero X Y).f n) f)
      (pull ((chainZero X Y).f n) g) (.inl fun _ => mz f)

theorem surj (X : ChainCpx) (n : Nat) : JM1VanishesAt quad X n := by
  intro b
  let i := (chInl X X).f n
  let j := (chInr X X).f n
  let w := (act i j).toFun b
  let p := (chainComp (chInl X X) (chFst X X)).f n
  let q := (chainComp (chInr X X) (chSnd X X)).f n
  let H := forms ((chBiprod X X).obj n)
  have a : (act p p).toFun w = H.zero := by
    apply Subtype.ext
    funext f g
    exact vanish (G := X.obj n) b (pull i (pull p f)) (pull j (pull p g))
      (.inr fun _ => mz g)
  have c : (act q q).toFun w = H.zero := by
    apply Subtype.ext
    funext f g
    exact vanish (G := X.obj n) b (pull i (pull q f)) (pull j (pull q g))
      (.inl fun _ => mz f)
  let d := (chFold X).f n
  refine ⟨w, ?_⟩
  change (act d d).toFun (H.add w (H.neg (H.add ((act p p).toFun w) ((act q q).toFun w)))) = b
  rw [a, c, H.zero_add, nz, az]
  apply Subtype.ext
  funext f g
  have l : pull i (pull d f) = f := dualExt fun x => congrArg f.toFun (az (X.obj n) x)
  have r : pull j (pull d g) = g := dualExt fun x => congrArg g.toFun ((X.obj n).zero_add x)
  change b.val (pull i (pull d f)) (pull j (pull d g)) = b.val f g
  rw [l, r]

def square : (forms intAbGrp).Carrier :=
  ⟨fun f g => (show Int from f.toFun (1 : Int)) * (show Int from g.toFun (1 : Int)),
    fun _ _ _ => Int.add_mul _ _ _, fun _ _ _ => Int.mul_add _ _ _⟩

theorem nonzero : chCrossEffectIdem quad Z0 Z0 ≠ chainZero _ _ := by
  intro h
  obtain ⟨w, hw⟩ := surj Z0 0 square
  unfold jmCounit at hw
  rw [h] at hw
  have e : (forms intAbGrp).zero = square :=
    (mz ((quad.map (chFold Z0)).f 0)).symm.trans hw
  let i : Dual intAbGrp := ⟨fun x => x, fun _ _ => rfl⟩
  have t := congrArg (fun b : (forms intAbGrp).Carrier => b.val i i) e
  exact absurd (show (0 : Int) = 1 from t) (by decide)

end Calculus

open Calculus

theorem OMA.solution : type_of% @OMA.S_mo_313189.main := by
  refine ⟨fun _ _ F => ⟨proj F, additive F⟩, noCoker, ?_,
    ⟨quad, assembly quad, nonzero, fun X n => ⟨surj X n, gw quad X n⟩⟩,
    ⟨same, assembly same, sameZero, jm same sameZero, ?_, gw same Z0 0⟩⟩
  · intro F A h bij X n
    exact ⟨jm F h X n, fun k => loops k (A.α (iterSusp k X)) (bij _) n⟩
  · intro h
    obtain ⟨w, hw⟩ := h (1 : Int)
    exact absurd (show (0 : Int) = 1 from (jm same sameZero Z0 0 w).symm.trans hw) (by decide)
