import OMAStatements.S_mo_435708

open OMA.S_mo_435708
namespace Orbit
variable {k V W R : Type} {K : FieldStruct k} {A : VecStruct K V} {B : VecStruct K W}

lemma cancel (a b : V) (h : A.add a b = A.zero) : b = A.neg a := by
  have e := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add, A.add_comm, A.zero_add] at e
  exact e

lemma idem (a : V) (h : A.add a a = a) : a = A.zero := by
  have e := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at e
  exact e

lemma mz (f : LinMap A B) : f.toFun A.zero = B.zero :=
  idem _ ((f.map_add _ _).symm.trans (congrArg f.toFun (A.zero_add _)))

lemma sz (c : k) : A.smul c A.zero = A.zero :=
  idem _ ((A.smul_add c _ _).symm.trans (congrArg (A.smul c) (A.zero_add _)))

def sub (S : Subspace A) : VecStruct K {x // S.mem x} where
  add x y := ⟨_, S.add_mem x.2 y.2⟩
  zero := ⟨_, S.zero_mem⟩
  neg x := ⟨A.neg x.val, by
    have h : A.smul K.zero x.val = A.zero :=
      idem _ ((A.add_smul _ _ _).symm.trans (congrArg (fun c => A.smul c x.val) (K.zero_add _)))
    have e : A.smul (K.neg K.one) x.val = A.neg x.val := by
      apply cancel
      rw [A.add_comm]
      exact (congrArg (A.add (A.smul (K.neg K.one) x.val)) (A.one_smul x.val).symm).trans
        ((A.add_smul _ _ _).symm.trans (by rw [K.neg_add_cancel, h]))
    rw [← e]
    exact S.smul_mem _ x.2⟩
  smul c x := ⟨_, S.smul_mem c x.2⟩
  add_assoc x y z := Subtype.ext (A.add_assoc _ _ _)
  zero_add x := Subtype.ext (A.zero_add _)
  add_comm x y := Subtype.ext (A.add_comm _ _)
  neg_add_cancel x := Subtype.ext (A.neg_add_cancel _)
  smul_add c x y := Subtype.ext (A.smul_add _ _ _)
  add_smul c d x := Subtype.ext (A.add_smul _ _ _)
  mul_smul c d x := Subtype.ext (A.mul_smul _ _ _)
  one_smul x := Subtype.ext (A.one_smul _)

open StarVertex StarArrow
variable (E : KlyachkoObj K R)

def space : StarVertex R → Type
  | center => E.V
  | arm r i => {x // (E.filt r i).mem x}

def vs : (v : StarVertex R) → VecStruct K (space E v)
  | center => E.vStruct
  | arm r i => sub (E.filt r i)

def rep : StarRep K R where
  space := space E
  vStruct := vs E
  arr := by
    intro u v a
    cases a with
    | step r i => exact ⟨fun x => ⟨x.val, E.decreasing r i _ x.property⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    | toCenter r i => exact ⟨fun x => x.val, fun _ _ => rfl, fun _ _ => rfl⟩
  comm _ _ _ := rfl

variable {E} {F : KlyachkoObj K R}

def push (f : KlyachkoHom E F) : StarRepHom (rep E) (rep F) where
  app
    | center => f.lin
    | arm r i => ⟨fun x => ⟨_, f.preserves r i _ x.property⟩,
        fun x y => Subtype.ext (f.lin.map_add _ _), fun c x => Subtype.ext (f.lin.map_smul _ _)⟩
  nat := by intro u v a; cases a <;> intro x <;> rfl

def pull (g : StarRepHom (rep E) (rep F)) : KlyachkoHom E F where
  lin := g.app center
  preserves r i x h := by
    have e := g.nat (toCenter r i) ⟨x,h⟩
    exact e.symm ▸ ((g.app (arm r i)).toFun ⟨x,h⟩).property

def filtObj (S : StarRep K R) : KlyachkoObj K R where
  V := S.space center
  vStruct := S.vStruct center
  filt r i := {
    mem := fun x => ∃ y, (S.arr (toCenter r i)).toFun y = x
    zero_mem := ⟨_, mz _⟩
    add_mem := by
      rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨_, (S.arr (toCenter r i)).map_add x y⟩
    smul_mem := by
      rintro c _ ⟨x,rfl⟩
      exact ⟨_, (S.arr (toCenter r i)).map_smul c x⟩ }
  decreasing := by
    rintro r i _ ⟨x,rfl⟩
    exact ⟨_, S.comm r i x⟩

def eta (S : StarRep K R) : StarRepHom S (rep (filtObj S)) where
  app
    | center => ⟨id, fun _ _ => rfl, fun _ _ => rfl⟩
    | arm r i => ⟨fun x => ⟨_, x, rfl⟩,
        fun x y => Subtype.ext ((S.arr (toCenter r i)).map_add x y),
        fun c x => Subtype.ext ((S.arr (toCenter r i)).map_smul c x)⟩
  nat := by
    intro u v a x
    cases a with
    | step r i => exact Subtype.ext (S.comm r i x)
    | toCenter => rfl

def pair (A : VecStruct K V) (B : VecStruct K W) : VecStruct K (V × W) where
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  zero := (A.zero, B.zero)
  neg x := (A.neg x.1, B.neg x.2)
  smul c x := (A.smul c x.1, B.smul c x.2)
  add_assoc _ _ _ := Prod.ext (A.add_assoc _ _ _) (B.add_assoc _ _ _)
  zero_add _ := Prod.ext (A.zero_add _) (B.zero_add _)
  add_comm _ _ := Prod.ext (A.add_comm _ _) (B.add_comm _ _)
  neg_add_cancel _ := Prod.ext (A.neg_add_cancel _) (B.neg_add_cancel _)
  smul_add _ _ _ := Prod.ext (A.smul_add _ _ _) (B.smul_add _ _ _)
  add_smul _ _ _ := Prod.ext (A.add_smul _ _ _) (B.add_smul _ _ _)
  mul_smul _ _ _ := Prod.ext (A.mul_smul _ _ _) (B.mul_smul _ _ _)
  one_smul _ := Prod.ext (A.one_smul _) (B.one_smul _)

def ker (f : LinMap A B) : Subspace A where
  mem x := f.toFun x = B.zero
  zero_mem := mz f
  add_mem := by intro x y h g; rw [f.map_add, h, g, B.zero_add]
  smul_mem := by intro c x h; rw [f.map_smul, h, sz]

lemma swap (A : VecStruct K V) (a b c d : V) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc c, A.add_assoc]

variable (M : D4Rep K)

def total : LinMap (pair M.s1 (pair M.s2 M.s3)) M.s0 where
  toFun x := M.s0.add (M.s0.add (M.f1.toFun x.1) (M.f2.toFun x.2.1)) (M.f3.toFun x.2.2)
  map_add := by
    intro x y
    simp only [pair, M.f1.map_add, M.f2.map_add, M.f3.map_add]
    rw [swap M.s0 (M.f1.toFun x.1), swap M.s0]
  map_smul := by
    intro c x
    simp only [pair, M.f1.map_smul, M.f2.map_smul, M.f3.map_smul, M.s0.smul_add]

def mid : VecStruct K (D4TauV0 M) := sub (ker (total M))

def incl (S : Subspace A) : LinMap (sub S) A :=
  ⟨Subtype.val, fun _ _ => rfl, fun _ _ => rfl⟩

def tau : D4Rep K :=
  let a := ker (A := mid M) (B := M.s1) ⟨fun x => x.val.1, fun _ _ => rfl, fun _ _ => rfl⟩
  let b := ker (A := mid M) (B := M.s2) ⟨fun x => x.val.2.1, fun _ _ => rfl, fun _ _ => rfl⟩
  let c := ker (A := mid M) (B := M.s3) ⟨fun x => x.val.2.2, fun _ _ => rfl, fun _ _ => rfl⟩
  ⟨D4TauV0 M, D4TauV1 M, D4TauV2 M, D4TauV3 M, mid M, sub a, sub b, sub c,
    incl a, incl b, incl c⟩

variable {M} {N : D4Rep K}

structure Back (f : LinMap A B) where
  g : W → V
  l : ∀ x, g (f.toFun x) = x
  r : ∀ y, f.toFun (g y) = y

lemma Back.inj {f : LinMap A B} (b : Back f) {x y} (h : f.toFun x = f.toFun y) : x = y :=
  (b.l x).symm.trans ((congrArg b.g h).trans (b.l y))

def Back.lin {f : LinMap A B} (b : Back f) : LinMap B A :=
  ⟨b.g, by intro x y; apply b.inj; rw [f.map_add, b.r, b.r, b.r],
    by intro c x; apply b.inj; rw [f.map_smul, b.r, b.r]⟩

def iso (f : D4Hom M N) (a : Back f.g0) (b : Back f.g1) (c : Back f.g2) (d : Back f.g3) :
    D4Iso M N :=
  ⟨f, ⟨a.lin, b.lin, c.lin, d.lin,
    fun x => a.inj ((a.r _).trans ((f.comm1 _).trans (congrArg N.f1.toFun (b.r x))).symm),
    fun x => a.inj ((a.r _).trans ((f.comm2 _).trans (congrArg N.f2.toFun (c.r x))).symm),
    fun x => a.inj ((a.r _).trans ((f.comm3 _).trans (congrArg N.f3.toFun (d.r x))).symm)⟩,
    a.l, b.l, c.l, d.l, a.r, b.r, c.r, d.r⟩

def armBack {U : Type} {C : VecStruct K U}
    {f : LinMap A B} (a : Back f) (S : Subspace A) (j : LinMap C B)
    (inj : ∀ x y, j.toFun x = j.toFun y → x = y)
    (h : LinMap (sub S) C) (comm : ∀ x, f.toFun x.val = j.toFun (h.toFun x))
    (p : ∀ y, S.mem (a.g (j.toFun y))) : Back h where
  g y := ⟨_, p y⟩
  l x := Subtype.ext ((congrArg a.g (comm x).symm).trans (a.l _))
  r _ := inj _ _ ((comm _).symm.trans (a.r _))

variable (K)

lemma az (x : k) : K.add x K.zero = x := (K.add_comm _ _).trans (K.zero_add _)
lemma nz : K.neg K.zero = K.zero := (az K _).symm.trans (K.neg_add_cancel _)
lemma nn (x : k) : K.neg (K.neg x) = x :=
  (cancel (A := selfVec K) (K.neg x) x (K.neg_add_cancel x)).symm

lemma na (x y : k) : K.neg (K.add x y) = K.add (K.neg x) (K.neg y) := by
  symm
  apply cancel (A := selfVec K)
  change K.add (K.add x y) (K.add (K.neg x) (K.neg y)) = K.zero
  rw [K.add_comm]
  exact (swap (selfVec K) (K.neg x) (K.neg y) x y).trans
    (by change K.add (K.add (K.neg x) x) (K.add (K.neg y) y) = K.zero
        rw [K.neg_add_cancel, K.neg_add_cancel, K.zero_add])

lemma ns (x y : k) : K.neg (K.mul x y) = K.mul x (K.neg y) := by
  symm
  apply cancel (A := selfVec K)
  change K.add (K.mul x y) (K.mul x (K.neg y)) = K.zero
  rw [K.add_comm, ← K.left_distrib, K.neg_add_cancel]
  exact sz (A := selfVec K) x

def plane : D4Hom (tau (d4O1 K)) (d4T K) where
  g0 := ⟨fun x => (x.val.2.1, K.neg x.val.1),
    fun _ _ => Prod.ext rfl (na K _ _), fun _ _ => Prod.ext rfl (ns K _ _)⟩
  g1 := ⟨fun x => x.val.val.2.1, fun _ _ => rfl, fun _ _ => rfl⟩
  g2 := ⟨fun x => K.neg x.val.val.1, fun _ _ => na K _ _, fun _ _ => ns K _ _⟩
  g3 := ⟨fun x => x.val.val.2.1, fun _ _ => rfl, fun _ _ => rfl⟩
  comm1 x := Prod.ext rfl ((congrArg K.neg x.property).trans (nz K))
  comm2 x := Prod.ext x.property rfl
  comm3 x := by
    refine Prod.ext rfl ?_
    have e : K.add (K.add x.val.val.1 x.val.val.2.1) x.val.val.2.2 = K.zero := x.val.property
    have h : x.val.val.2.2 = K.zero := x.property
    erw [h, az K] at e
    exact (cancel (A := selfVec K) _ _ e).symm

def planeBack : Back (plane K).g0 where
  g y := ⟨(K.neg y.2, y.1, K.neg (K.add (K.neg y.2) y.1)),
    (K.add_comm _ _).trans (K.neg_add_cancel _)⟩
  l x := by
    apply Subtype.ext
    change (K.neg (K.neg x.val.1), x.val.2.1, K.neg (K.add (K.neg (K.neg x.val.1)) x.val.2.1)) = x.val
    erw [nn K]
    exact Prod.ext rfl (Prod.ext rfl (cancel (A := selfVec K) _ _ x.property).symm)
  r y := Prod.ext rfl (nn K y.2)

def isoPlane : D4Iso (tau (d4O1 K)) (d4T K) := by
  refine iso (plane K) (planeBack K) ?_ ?_ ?_
  · exact armBack (planeBack K) _ (d4T K).f1 (fun _ _ h => congrArg Prod.fst h)
      _ (plane K).comm1 (fun _ => nz K)
  · exact armBack (planeBack K) _ (d4T K).f2 (fun _ _ h => congrArg Prod.snd h)
      _ (plane K).comm2 (fun _ => rfl)
  · exact armBack (planeBack K) _ (d4T K).f3 (fun _ _ h => congrArg Prod.fst h)
      _ (plane K).comm3 (fun y => (congrArg K.neg (K.neg_add_cancel y)).trans (nz K))

def trivialMap (A : VecStruct K V) : LinMap A (zeroVec K) :=
  ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩

lemma coords (x : D4TauV0 (d4T K)) :
    x.val.1 = K.neg x.val.2.2 ∧ x.val.2.1 = K.neg x.val.2.2 := by
  have h : (K.add (K.add x.val.1 K.zero) x.val.2.2,
      K.add (K.add K.zero x.val.2.1) x.val.2.2) = (K.zero,K.zero) := x.property
  erw [az K, K.zero_add] at h
  exact ⟨cancel (A := selfVec K) _ _ ((K.add_comm _ _).trans (congrArg Prod.fst h)),
    cancel (A := selfVec K) _ _ ((K.add_comm _ _).trans (congrArg Prod.snd h))⟩

lemma negEq (x : k) (h : K.neg x = K.zero) : x = K.zero :=
  (nn K x).symm.trans ((congrArg K.neg h).trans (nz K))

def line : D4Hom (tau (d4T K)) (d4O K) where
  g0 := ⟨fun x => x.val.2.2, fun _ _ => rfl, fun _ _ => rfl⟩
  g1 := trivialMap K _
  g2 := trivialMap K _
  g3 := trivialMap K _
  comm1 x := negEq K _ ((coords K x.val).1.symm.trans x.property)
  comm2 x := negEq K _ ((coords K x.val).2.symm.trans x.property)
  comm3 x := x.property

def lineBack : Back (line K).g0 where
  g y := ⟨(K.neg y, K.neg y, y), Prod.ext
    ((congrArg (fun z => K.add z y) (az K _)).trans (K.neg_add_cancel _))
    ((congrArg (fun z => K.add z y) (K.zero_add _)).trans (K.neg_add_cancel _))⟩
  l x := Subtype.ext (Prod.ext (coords K x).1.symm (Prod.ext (coords K x).2.symm rfl))
  r _ := rfl

def isoLine : D4Iso (tau (d4T K)) (d4O K) :=
  iso (line K) (lineBack K)
    (armBack (lineBack K) _ (d4O K).f1 (fun _ _ _ => rfl) _ (line K).comm1 (fun _ => nz K))
    (armBack (lineBack K) _ (d4O K).f2 (fun _ _ _ => rfl) _ (line K).comm2 (fun _ => nz K))
    (armBack (lineBack K) _ (d4O K).f3 (fun _ _ _ => rfl) _ (line K).comm3 (fun _ => rfl))

def point : D4Hom (tau (d4O K)) (d4Zero K) :=
  ⟨trivialMap K _, trivialMap K _, trivialMap K _, trivialMap K _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

def isoPoint : D4Iso (tau (d4O K)) (d4Zero K) :=
  iso (point K)
    ⟨fun _ => (tau (d4O K)).s0.zero, fun _ => Subtype.ext rfl, fun _ => rfl⟩
    ⟨fun _ => (tau (d4O K)).s1.zero, fun _ => Subtype.ext (Subtype.ext rfl), fun _ => rfl⟩
    ⟨fun _ => (tau (d4O K)).s2.zero, fun _ => Subtype.ext (Subtype.ext rfl), fun _ => rfl⟩
    ⟨fun _ => (tau (d4O K)).s3.zero, fun _ => Subtype.ext (Subtype.ext rfl), fun _ => rfl⟩

lemma scalar (f : LinMap (selfVec K) (selfVec K)) (x : k) :
    f.toFun x = K.mul (f.toFun K.one) x :=
  (congrArg f.toFun ((K.mul_comm x K.one).trans (K.one_mul _)).symm).trans
    ((f.map_smul x K.one).trans (K.mul_comm _ _))

lemma splitT {N : D4Rep K} (f : D4Hom (d4T K) N) (x y : k) :
    f.g0.toFun (x,y) = N.s0.add (N.f1.toFun (f.g1.toFun x)) (N.f2.toFun (f.g2.toFun y)) := by
  have e : (d4T K).s0.add ((d4T K).f1.toFun x) ((d4T K).f2.toFun y) = (x,y) :=
    Prod.ext (az K x) (K.zero_add y)
  exact (congrArg f.g0.toFun e.symm).trans
    ((f.g0.map_add _ _).trans (congrArg₂ N.s0.add (f.comm1 x) (f.comm2 y)))

lemma brickT : IsD4Brick (d4T K) := by
  intro f
  have e (x y : k) : f.g0.toFun (x,y) = (f.g1.toFun x, f.g2.toFun y) :=
    (splitT K f x y).trans (Prod.ext (az K _) (K.zero_add _))
  have h (x : k) : (f.g1.toFun x, f.g2.toFun x) = (f.g3.toFun x, f.g3.toFun x) :=
    (e x x).symm.trans (f.comm3 x)
  have a (x : k) := (congrArg Prod.fst (h x)).trans (scalar K f.g3 x)
  have b (x : k) := (congrArg Prod.snd (h x)).trans (scalar K f.g3 x)
  exact ⟨_, fun x => (e x.1 x.2).trans (Prod.ext (a _) (b _)), a, b, scalar K f.g3⟩

lemma rigid (f : D4Hom M (tau M)) (h : ∀ x, f.g0.toFun x = (tau M).s0.zero) :
    IsZeroD4Hom f :=
  ⟨h, fun x => Subtype.ext ((f.comm1 x).symm.trans (h _)),
    fun x => Subtype.ext ((f.comm2 x).symm.trans (h _)),
    fun x => Subtype.ext ((f.comm3 x).symm.trans (h _))⟩

lemma rigidT (f : D4Hom (d4T K) (tau (d4T K))) : IsZeroD4Hom f := by
  apply rigid K f
  intro x
  have a := isoLine K
  have h (y : (tau (d4T K)).V1) : (tau (d4T K)).f1.toFun y = (tau (d4T K)).s0.zero :=
    (a.left0 _).symm.trans ((congrArg a.invHom.g0.toFun (a.toHom.comm1 y)).trans
      (mz a.invHom.g0))
  have g (y : (tau (d4T K)).V2) : (tau (d4T K)).f2.toFun y = (tau (d4T K)).s0.zero :=
    (a.left0 _).symm.trans ((congrArg a.invHom.g0.toFun (a.toHom.comm2 y)).trans
      (mz a.invHom.g0))
  exact (splitT K f x.1 x.2).trans ((congrArg₂ (tau (d4T K)).s0.add (h _) (g _)).trans
    ((tau (d4T K)).s0.zero_add _))

lemma rigidO1 (f : D4Hom (d4O1 K) (tau (d4O1 K))) : IsZeroD4Hom f := by
  apply rigid K f
  intro x
  exact Subtype.ext (Prod.ext
    ((congrArg (fun y : D4TauV0 (d4O1 K) => y.val.1) (f.comm1 x)).trans (f.g1.toFun x).property)
    (Prod.ext
      ((congrArg (fun y : D4TauV0 (d4O1 K) => y.val.2.1) (f.comm2 x)).trans (f.g2.toFun x).property)
      ((congrArg (fun y : D4TauV0 (d4O1 K) => y.val.2.2) (f.comm3 x)).trans (f.g3.toFun x).property)))

end Orbit
open Orbit

theorem OMA.solution : type_of% @OMA.S_mo_435708.main := by
  constructor
  · intro k K R
    refine ⟨rep, ?_, ?_, ?_⟩
    · intro E u v a x y h
      cases a with
      | step r i => exact Subtype.ext (congrArg (fun z : space E (.arm r i) => z.val) h)
      | toCenter => exact Subtype.ext h
    · intro E F
      refine ⟨push, pull, fun _ _ => rfl, ?_⟩
      intro g v x
      cases v with
      | center => rfl
      | arm r i => exact Subtype.ext (g.nat (.toCenter r i) x)
    · intro S h
      refine ⟨filtObj S, eta S, ?_⟩
      intro v
      cases v with
      | center => exact ⟨fun _ _ e => e, fun y => ⟨y,rfl⟩⟩
      | arm r i =>
        refine ⟨fun x y e => h (.toCenter r i) x y (congrArg Subtype.val e), ?_⟩
        intro y
        obtain ⟨x,e⟩ := y.property
        exact ⟨x, Subtype.ext e⟩
  · intro k K
    refine ⟨tau, ?_, ⟨isoPlane K⟩, ⟨isoLine K⟩, ⟨isoPoint K⟩, ?_, brickT K, ?_,
      fun f => rigid K f (fun _ => Subtype.ext rfl), rigidT K, rigidO1 K, rfl, rfl, rfl⟩
    · intro M
      refine ⟨id,id,id,id,id,id,id,id,?_⟩
      repeat' first | constructor | intro; rfl
    · intro f
      exact ⟨_, scalar K f.g0, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · intro f
      exact ⟨_, scalar K f.g0, fun x => (f.comm1 x).symm.trans (scalar K f.g0 x),
        fun x => (f.comm2 x).symm.trans (scalar K f.g0 x),
        fun x => (f.comm3 x).symm.trans (scalar K f.g0 x)⟩
