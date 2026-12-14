import OMAStatements.S_mo_311144

open OMA.S_mo_311144
namespace Calc311
variable {A B C : AbGrp}

lemma extH {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr 1
  exact funext h

lemma mz (f : AbHom A B) : f.toFun A.zero = B.zero := (kerSubgrp f).zero.2

lemma az (x : A.Carrier) : A.add x A.zero = x :=
  (A.add_comm _ _).trans (A.zero_add _)

def d (A : AbGrp) (x y : A.Carrier) := A.add x (A.neg y)

lemma restore (x y : A.Carrier) : A.add (d A x y) y = x := by
  rw [d, A.add_assoc, A.neg_add_cancel, az]

lemma dz {x y : A.Carrier} : d A x y = A.zero ↔ x = y := by
  constructor
  · intro h
    rw [← restore x y, h, A.zero_add]
  · rintro rfl
    rw [d, A.add_comm, A.neg_add_cancel]

lemma cancel {x y z : A.Carrier} (h : A.add x z = A.add y z) : x = y := by
  have t := congrArg (fun u => A.add u (A.neg z)) h
  rw [A.add_assoc, A.add_assoc, A.add_comm z, A.neg_add_cancel, az, az] at t
  exact t

lemma md (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (d A x y) = d B (f.toFun x) (f.toFun y) := by
  apply cancel (z := f.toFun y)
  rw [← f.map_add, restore, restore]

def dbl (A : AbGrp) := AbHom.add (AbHom.id A) (AbHom.id A)

lemma da (x y u v : A.Carrier) :
    d A (A.add x y) (A.add u v) = A.add (d A x u) (d A y v) := by
  apply cancel (z := A.add u v)
  rw [restore, A.add_assoc (d A x u), ← A.add_assoc (d A y v),
    A.add_comm (d A y v) u, A.add_assoc u, restore, ← A.add_assoc, restore]

lemma inj (f : AbHom A B) (h : ∀ x, f.toFun x = B.zero → x = A.zero)
    (x y : A.Carrier) (e : f.toFun x = f.toFun y) : x = y :=
  dz.mp (h _ ((md f x y).trans (dz.mpr e)))

lemma splitK (p : AbHom A B) (s : AbHom B A)
    (h : ∀ b, p.toFun (s.toFun b) = b) :
    Nonempty (AbIso A (biproduct B (kerSubgrp p))) := by
  let k : AbHom A (kerSubgrp p) :=
    { toFun := fun x => ⟨d A x (s.toFun (p.toFun x)), by rw [md, h, dz]⟩
      map_add := fun x y => Subtype.ext (by
        change d A _ (s.toFun (p.toFun (A.add x y))) = A.add _ _
        rw [p.map_add, s.map_add, da]) }
  refine ⟨⟨⟨fun x => (p.toFun x, k.toFun x), fun x y => Prod.ext (p.map_add x y) (k.map_add x y)⟩,
    AbHom.add (show AbHom (biproduct B (kerSubgrp p)) A from
      ⟨fun x => x.2.1, fun _ _ => rfl⟩)
      ⟨fun x => s.toFun x.1, fun x y => s.map_add x.1 y.1⟩,
    fun x => restore _ _, ?_⟩⟩
  rintro ⟨b, x⟩
  have e : p.toFun (A.add x.1 (s.toFun b)) = b := by
    rw [p.map_add, x.2, B.zero_add, h]
  refine Prod.ext e (Subtype.ext ?_)
  change d A (A.add x.1 (s.toFun b)) (s.toFun (p.toFun (A.add x.1 (s.toFun b)))) = x.1
  rw [e]
  apply cancel (z := s.toFun b)
  rw [restore]

variable (F : ContraAbFunctor)
lemma mc (g : AbHom B C) (f : AbHom A B) (x : (F.obj C).Carrier) :
    (F.map f).toFun ((F.map g).toFun x) = (F.map (AbHom.comp g f)).toFun x := by
  rw [F.map_comp]; rfl

def l (A B : AbGrp) : AbHom (biproduct A B) A := ⟨fun x => x.1, fun _ _ => rfl⟩
def r (A B : AbGrp) : AbHom (biproduct A B) B := ⟨fun x => x.2, fun _ _ => rfl⟩

lemma sectionF (g : AbHom B A) (f : AbHom A B) (e : AbHom.comp g f = AbHom.id A)
    (x : (F.obj A).Carrier) : (F.map f).toFun ((F.map g).toFun x) = x := by
  rw [mc, e, F.map_id]; rfl

lemma direction (A B : AbGrp) :
    Nonempty (AbIso (dirDeriv F A B) (biproduct (cr1 F B) (cr2 F A B))) := by
  let p : AbHom (dirDeriv F A B) (cr1 F B) :=
    ⟨fun x => ⟨(F.map (biproductInr A B)).toFun x.1, by
      rw [mc]
      change (F.map (AbHom.comp (biproductInl A B) (AbHom.zero zeroGrp A))).toFun x.1 = _
      rw [← mc, x.2, mz]⟩, fun x y => Subtype.ext ((F.map _).map_add x.1 y.1)⟩
  let s : AbHom (cr1 F B) (dirDeriv F A B) :=
    ⟨fun x => ⟨(F.map (r A B)).toFun x.1, by
      rw [mc]
      change (F.map (AbHom.comp (AbHom.zero zeroGrp B) (AbHom.zero A zeroGrp))).toFun x.1 = _
      rw [← mc, x.2, mz]⟩, fun x y => Subtype.ext ((F.map _).map_add x.1 y.1)⟩
  obtain ⟨i⟩ := splitK p s (fun x => Subtype.ext (sectionF F (r A B) (biproductInr A B) rfl x.1))
  let u : AbHom (kerSubgrp p) (cr2 F A B) :=
    ⟨fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩, fun _ _ => rfl⟩
  let v : AbHom (cr2 F A B) (kerSubgrp p) :=
    ⟨fun x => ⟨⟨x.1, x.2.1⟩, Subtype.ext x.2.2⟩, fun _ _ => rfl⟩
  refine ⟨⟨AbHom.comp ⟨fun x : (biproduct (cr1 F B) (kerSubgrp p)).Carrier => (x.1, u.toFun x.2), fun _ _ => rfl⟩ i.toHom,
    AbHom.comp i.invHom ⟨fun x => (x.1, v.toFun x.2), fun _ _ => rfl⟩,
    i.left_inv, ?_⟩⟩
  intro x
  exact congrArg (fun y : (biproduct (cr1 F B) (kerSubgrp p)).Carrier =>
    (y.1, u.toFun y.2)) (i.right_inv (x.1, v.toFun x.2))

lemma constant : IsConstantContra F ↔ ∀ A, IsTrivialAb (cr1 F A) := by
  constructor
  · intro h A x
    apply Subtype.ext
    have e := h (AbHom.id A)
    rw [F.map_id] at e
    change x.1 = (F.obj A).zero
    have t := congrArg (fun f => AbHom.toFun f x.1) e
    change x.1 = (F.map (AbHom.zero A zeroGrp)).toFun
      ((F.map (AbHom.zero zeroGrp A)).toFun x.1) at t
    rw [x.2, mz] at t
    exact t
  · intro h A B f
    rw [← F.map_comp]
    apply extH
    intro x
    apply inj (F.map (AbHom.zero zeroGrp A))
      (fun y hy => congrArg Subtype.val (h A ⟨y, hy⟩))
    rw [mc, mc]
    have e : AbHom.comp f (AbHom.zero zeroGrp A) = AbHom.zero zeroGrp B :=
      extH (fun _ => mz f)
    rw [e]; rfl

lemma sumId (A B : AbGrp) :
    AbHom.add (AbHom.comp (biproductInl A B) (l A B))
      (AbHom.comp (biproductInr A B) (r A B)) = AbHom.id (biproduct A B) :=
  extH fun x => Prod.ext (az x.1) (B.zero_add x.2)

lemma addCriterion (hr : IsReducedContra F) :
    IsAdditiveContra F ↔ ∀ A B, IsTrivialAb (cr2 F A B) := by
  constructor
  · intro h A B x
    apply Subtype.ext
    have e := h (AbHom.comp (biproductInl A B) (l A B))
      (AbHom.comp (biproductInr A B) (r A B))
    rw [sumId, F.map_id, F.map_comp, F.map_comp] at e
    have t := congrArg (fun f => AbHom.toFun f x.1) e
    simp only [AbHom.id, AbHom.add, AbHom.comp, x.2.1, x.2.2, mz, AbGrp.zero_add] at t
    exact t
  · intro h A B f g
    have z (x : (F.obj B).Carrier) :
        (F.map (AbHom.zero B B)).toFun x = (F.obj B).zero := by
      change (F.map (AbHom.comp (AbHom.zero zeroGrp B) (AbHom.zero B zeroGrp))).toFun x = _
      rw [← mc, hr ((F.map (AbHom.zero zeroGrp B)).toFun x), mz]
    let m : AbHom (biproduct B B) B :=
      AbHom.add (l B B) (r B B)
    let j : AbHom A (biproduct B B) :=
      ⟨fun a => (f.toFun a, g.toFun a), fun a b => Prod.ext (f.map_add a b) (g.map_add a b)⟩
    apply extH
    intro x
    have e : (F.map m).toFun x = (F.obj (biproduct B B)).add
        ((F.map (l B B)).toFun x) ((F.map (r B B)).toFun x) := by
      apply dz.mp
      refine congrArg Subtype.val (h B B ⟨d _ ((F.map m).toFun x) ((F.obj (biproduct B B)).add ((F.map (l B B)).toFun x) ((F.map (r B B)).toFun x)), ?_, ?_⟩)
      · rw [md, dz, AbHom.map_add, sectionF F m (biproductInl B B) (extH (fun a => az a)),
          sectionF F (l B B) (biproductInl B B) rfl, mc]
        change x = (F.obj B).add x ((F.map (AbHom.zero B B)).toFun x)
        rw [z, az]
      · rw [md, dz, AbHom.map_add, sectionF F m (biproductInr B B) (extH (fun a => B.zero_add a)),
          sectionF F (r B B) (biproductInr B B) rfl, mc]
        change x = (F.obj B).add ((F.map (AbHom.zero B B)).toFun x) x
        rw [z, AbGrp.zero_add]
    have t := congrArg (F.map j).toFun e
    rw [AbHom.map_add, mc, mc, mc] at t
    exact t

lemma dual : ∀ A B, IsTrivialAb (cr2 dualIntFunctor A B) := by
  apply (addCriterion dualIntFunctor ?_).mp
  · intro A B f g
    exact extH fun x => extH fun a => x.map_add _ _
  · intro x
    exact extH fun _ => mz x

lemma bext {x y : BilinInt A} (h : ∀ a b, x.eval a b = y.eval a b) : x = y := by
  cases x
  cases y
  congr 1
  exact funext fun a => funext (h a)

lemma quad : IsNontrivialAb (cr2 bilinIntFunctor intGrp intGrp) := by
  let t : BilinInt (biproduct intGrp intGrp) :=
    ⟨fun x y => Int.mul x.1 y.2, fun _ _ _ => Int.add_mul _ _ _,
      fun _ _ _ => Int.mul_add _ _ _⟩
  refine ⟨⟨t, bext (fun _ _ => Int.mul_zero _), bext (fun _ _ => Int.zero_mul _)⟩, ?_⟩
  intro e
  have h := congrArg (fun x : (cr2 bilinIntFunctor intGrp intGrp).Carrier =>
    x.1.eval ((1 : Int), (0 : Int)) ((0 : Int), (1 : Int))) e
  exact absurd (show (1 : Int) = 0 from h) (by decide)

lemma cubic (A B C : AbGrp) : IsTrivialAb (cr3 bilinIntFunctor A B C) := by
  intro x
  apply Subtype.ext
  apply bext
  let G := biproduct (biproduct A B) C
  let t : BilinInt G := x.1
  have ab (a a' : A.Carrier) (b b' : B.Carrier) :
      t.eval ((a,b),C.zero) ((a',b'),C.zero) = 0 :=
    congrArg (fun y : BilinInt (biproduct A B) => y.eval (a,b) (a',b')) x.2.1
  have ac (a a' : A.Carrier) (c c' : C.Carrier) :
      t.eval ((a,B.zero),c) ((a',B.zero),c') = 0 :=
    congrArg (fun y : BilinInt (biproduct A C) => y.eval (a,c) (a',c')) x.2.2.1
  have bc (b b' : B.Carrier) (c c' : C.Carrier) :
      t.eval ((A.zero,b),c) ((A.zero,b'),c') = 0 :=
    congrArg (fun y : BilinInt (biproduct B C) => y.eval (b,c) (b',c')) x.2.2.2
  have dec (a : A.Carrier) (b : B.Carrier) (c : C.Carrier) :
      (((a,b),c) : G.Carrier) = G.add (G.add ((a,B.zero),C.zero) ((A.zero,b),C.zero)) ((A.zero,B.zero),c) := by
    simp [G, biproduct, az, AbGrp.zero_add]
  rintro ⟨⟨a,b⟩,c⟩ ⟨⟨u,v⟩,w⟩
  change t.eval ((a,b),c) ((u,v),w) = 0
  rw [dec a b c, dec u v w]
  have row (i j k y : G.Carrier) (hi : t.eval i y = 0)
      (hj : t.eval j y = 0) (hk : t.eval k y = 0) :
      t.eval (G.add (G.add i j) k) y = 0 := by
    rw [t.add_left, t.add_left, hi, hj, hk]
    rfl
  have col (i j k y : G.Carrier) (hi : t.eval y i = 0)
      (hj : t.eval y j = 0) (hk : t.eval y k = 0) :
      t.eval y (G.add (G.add i j) k) = 0 := by
    rw [t.add_right, t.add_right, hi, hj, hk]
    rfl
  exact row _ _ _ _
    (col _ _ _ _ (ab _ _ _ _) (ab _ _ _ _) (ac _ _ _ _))
    (col _ _ _ _ (ab _ _ _ _) (ab _ _ _ _) (bc _ _ _ _))
    (col _ _ _ _ (ac _ _ _ _) (bc _ _ _ _) (ac _ _ _ _))

def tm (f : AbHom A B) : AbHom (twoTorsionGrp A) (twoTorsionGrp B) :=
  ⟨fun x => ⟨f.toFun x.1, by
    change B.add (f.toFun x.1) (f.toFun x.1) = _
    rw [← f.map_add, show A.add x.1 x.1 = A.zero from x.2, mz]⟩,
    fun x y => Subtype.ext (f.map_add _ _)⟩

def tor : AddFunctor where
  obj := twoTorsionGrp
  map := tm
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add_hom _ _ := rfl

def q (A : AbGrp) : AbHom A (modTwoGrp A) :=
  ⟨Quotient.mk (modTwoSetoid A), fun _ _ => rfl⟩

lemma rep (x : (modTwoGrp A).Carrier) : ∃ a, (q A).toFun a = x :=
  Quotient.inductionOn x (fun a => ⟨a,rfl⟩)

lemma qeq (x y : A.Carrier) :
    (q A).toFun x = (q A).toFun y ↔ ∃ z, d A x y = A.add z z :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := modTwoSetoid A) h⟩

lemma qz (x : A.Carrier) :
    (q A).toFun x = (modTwoGrp A).zero ↔ ∃ z, x = A.add z z := by
  rw [← mz (q A), qeq, show d A x A.zero = x by
    have e := restore x A.zero
    rw [az] at e
    exact e]

def qm (f : AbHom A B) : AbHom (modTwoGrp A) (modTwoGrp B) where
  toFun := Quotient.lift (fun x => (q B).toFun (f.toFun x)) (by
    rintro x y ⟨z,h⟩
    apply (qeq _ _).mpr
    change d A x y = A.add z z at h
    exact ⟨f.toFun z, by rw [← md, h, f.map_add]⟩)
  map_add x y := by
    obtain ⟨a,rfl⟩ := rep x
    obtain ⟨b,rfl⟩ := rep y
    exact congrArg (q B).toFun (f.map_add a b)

def quo : AddFunctor where
  obj := modTwoGrp
  map := qm
  map_id A := by
    apply extH
    intro x
    obtain ⟨a,rfl⟩ := rep x
    rfl
  map_comp g f := by
    apply extH
    intro x
    obtain ⟨a,rfl⟩ := rep x
    rfl
  map_add_hom f g := by
    apply extH
    intro x
    obtain ⟨a,rfl⟩ := rep x
    rfl

variable (s : ShortExactSeq A B C)

lemma pi0 (a : A.Carrier) : s.p.toFun (s.i.toFun a) = C.zero :=
  (s.exact _).mpr ⟨a,rfl⟩

lemma midT (b : (twoTorsionGrp B).Carrier) :
    (tm s.p).toFun b = (twoTorsionGrp C).zero ↔ ∃ a, (tm s.i).toFun a = b := by
  constructor
  · intro h
    obtain ⟨a,e⟩ := (s.exact b.1).mp (congrArg Subtype.val h)
    refine ⟨⟨a, s.i_inj (A.add a a) A.zero ?_⟩, Subtype.ext e⟩
    rw [s.i.map_add, e, mz]
    exact b.2
  · rintro ⟨a,rfl⟩
    exact Subtype.ext (pi0 s a.1)

lemma midQ (x : (modTwoGrp B).Carrier) :
    (qm s.p).toFun x = (modTwoGrp C).zero ↔ ∃ a, (qm s.i).toFun a = x := by
  obtain ⟨b,rfl⟩ := rep x
  constructor
  · intro h
    obtain ⟨c,hc⟩ := (qz (s.p.toFun b)).mp h
    obtain ⟨y,rfl⟩ := s.p_surj c
    obtain ⟨a,ha⟩ := (s.exact (d B b (B.add y y))).mp (by rw [md, s.p.map_add, dz, hc])
    refine ⟨(q A).toFun a, Eq.symm ((qeq b (s.i.toFun a)).mpr ⟨y, ?_⟩)⟩
    apply cancel (z := s.i.toFun a)
    rw [restore, ha, B.add_comm, restore]
  · rintro ⟨a,ha⟩
    obtain ⟨u,rfl⟩ := rep a
    rw [← ha]
    change (q C).toFun (s.p.toFun (s.i.toFun u)) = _
    rw [pi0, mz]

lemma liftEx (c : (twoTorsionGrp C).Carrier) :
    ∃ a, ∃ b, s.p.toFun b = c.1 ∧ s.i.toFun a = B.add b b := by
  obtain ⟨b,h⟩ := s.p_surj c.1
  obtain ⟨a,e⟩ := (s.exact (B.add b b)).mp (by rw [s.p.map_add, h]; exact c.2)
  exact ⟨a,b,h,e⟩

noncomputable def pick (c : (twoTorsionGrp C).Carrier) := (liftEx s c).choose

lemma spec (c : (twoTorsionGrp C).Carrier) :
    ∃ b, s.p.toFun b = c.1 ∧ s.i.toFun (pick s c) = B.add b b :=
  (liftEx s c).choose_spec

lemma value (c : (twoTorsionGrp C).Carrier) (a : A.Carrier) (b : B.Carrier)
    (h : s.p.toFun b = c.1) (e : s.i.toFun a = B.add b b) :
    (q A).toFun (pick s c) = (q A).toFun a := by
  obtain ⟨y,hy,ey⟩ := spec s c
  obtain ⟨z,hz⟩ := (s.exact (d B y b)).mp (by rw [md, dz, hy,h])
  apply (qeq _ _).mpr
  refine ⟨z,s.i_inj _ _ ?_⟩
  rw [md, ey, e, da, s.i.map_add, hz]

noncomputable def conn : AbHom (twoTorsionGrp C) (modTwoGrp A) where
  toFun c := (q A).toFun (pick s c)
  map_add x y := by
    obtain ⟨b,h,e⟩ := spec s x
    obtain ⟨v,k,t⟩ := spec s y
    rw [← (q A).map_add]
    apply value s _ _ (B.add b v)
    · rw [s.p.map_add,h,k]; rfl
    · rw [s.i.map_add,e,t]
      exact ((dbl B).map_add b v).symm

lemma rightT (c : (twoTorsionGrp C).Carrier) :
    (conn s).toFun c = (modTwoGrp A).zero ↔ ∃ b, (tm s.p).toFun b = c := by
  change (q A).toFun (pick s c) = _ ↔ _
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (qz _).mp h
    obtain ⟨b,hb,e⟩ := spec s c
    rw [ha,s.i.map_add] at e
    refine ⟨⟨d B b (s.i.toFun a), ?_⟩, Subtype.ext ?_⟩
    · change B.add (d B b (s.i.toFun a)) (d B b (s.i.toFun a)) = B.zero
      rw [← da, dz, e]
    · change s.p.toFun (d B b (s.i.toFun a)) = c.1
      rw [md,pi0,hb]
      exact (az _).symm.trans (restore _ _)
  · rintro ⟨b,rfl⟩
    exact (value s _ A.zero b.1 rfl ((mz s.i).trans (Eq.symm b.2))).trans (mz _)

lemma leftQ (x : (modTwoGrp A).Carrier) :
    (qm s.i).toFun x = (modTwoGrp B).zero ↔ ∃ c, (conn s).toFun c = x := by
  constructor
  · obtain ⟨a,rfl⟩ := rep x
    intro h
    obtain ⟨b,e⟩ := (qz (s.i.toFun a)).mp h
    have t : C.add (s.p.toFun b) (s.p.toFun b) = C.zero := by
      rw [← s.p.map_add, ← e, pi0]
    exact ⟨⟨s.p.toFun b,t⟩, value s _ a b rfl e⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨b,_,e⟩ := spec s c
    exact (qz (s.i.toFun (pick s c))).mpr ⟨b,e⟩

def nilF : AddFunctor where
  obj _ := zeroGrp
  map _ := AbHom.id zeroGrp
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add_hom _ _ := rfl

def seqF : Nat → AddFunctor
  | 0 => tor
  | 1 => quo
  | _ + 2 => nilF

noncomputable def delta (n : Nat) :
    AbHom ((seqF n).obj C) ((seqF (n+1)).obj A) :=
  match n with
  | 0 => conn s
  | _ + 1 => AbHom.zero _ _

noncomputable def concrete : DeltaFunctor where
  obj := seqF
  delta n _ _ _ t := delta t n
  left_exact_zero t _ _ h := Subtype.ext (t.i_inj _ _ (congrArg Subtype.val h))
  exact_mid n _ _ _ t := by
    match n with
    | 0 => exact midT t
    | 1 => exact midQ t
    | _ + 2 => exact fun _ => ⟨fun _ => ⟨PUnit.unit,rfl⟩,fun _ => rfl⟩
  exact_right n _ _ _ t := by
    match n with
    | 0 => exact rightT t
    | 1 =>
      intro x
      constructor
      · intro _
        obtain ⟨c,rfl⟩ := rep x
        obtain ⟨b,rfl⟩ := t.p_surj c
        exact ⟨(q _).toFun b,rfl⟩
      · intro _; rfl
    | _ + 2 => exact fun _ => ⟨fun _ => ⟨PUnit.unit,rfl⟩,fun _ => rfl⟩
  exact_left n _ _ _ t := by
    match n with
    | 0 => exact leftQ t
    | 1 => exact fun _ => ⟨fun _ => ⟨(modTwoGrp _).zero,rfl⟩,fun _ => rfl⟩
    | _ + 2 => exact fun _ => ⟨fun _ => ⟨PUnit.unit,rfl⟩,fun _ => rfl⟩

lemma odd : ∃ c, (conn doubleIntSES).toFun c ≠ (modTwoGrp intGrp).zero := by
  refine ⟨⟨true,rfl⟩, ?_⟩
  intro h
  have e := (value doubleIntSES ⟨true,rfl⟩ (1 : Int) (1 : Int) rfl rfl).symm.trans h
  obtain ⟨(z : Int),hz⟩ := (qz _).mp e
  change (1 : Int) = z + z at hz
  omega

lemma three : IsTrivialAb (modTwoGrp zmod3Grp) := by
  intro x
  obtain ⟨a,rfl⟩ := rep x
  apply (qz _).mpr
  refine ⟨zmod3Grp.neg a, ?_⟩
  rcases a with ⟨n,hn⟩
  apply Fin.ext
  change n = ((3 - n) % 3 + (3 - n) % 3) % 3
  omega

end Calc311
open Calc311

theorem OMA.solution : type_of% @OMA.S_mo_311144.main := by
  refine ⟨?_, constant, direction, addCriterion, ?_, ⟨?_, dual⟩, ⟨quad,cubic⟩,
    ?_, ?_, ?_, ?_, concrete, fun _ => ⟨rfl,rfl⟩, odd, ⟨⟨(1 : Fin 3), by change (1 : Fin 3) ≠ 0; decide⟩,three⟩⟩
  · intro F A
    exact splitK (F.map (AbHom.zero zeroGrp A)) (F.map (AbHom.zero A zeroGrp))
      (sectionF F _ _ rfl)
  · intro K A x
    exact Subtype.ext x.2
  · refine ⟨⟨AbHom.id intGrp,rfl⟩, ?_⟩
    intro e
    have h := congrArg (fun x : (cr1 dualIntFunctor intGrp).Carrier =>
      x.1.toFun (1 : Int)) e
    exact absurd (show (1 : Int) = 0 from h) (by decide)
  · intro T A B C s
    exact ⟨fun h c => (T.exact_right 0 s c).mpr (h c),
      fun h c => (T.exact_right 0 s c).mp (h c)⟩
  · intro T A h B C s c
    exact (T.exact_right 0 s c).mp (h _)
  · intro T A I Q s h
    exact ⟨fun a => (T.exact_left 0 s a).mp (h _), T.exact_right 0 s⟩
  · intro T n A I Q s h k
    refine ⟨inj (T.delta n s) ?_, fun a => (T.exact_left n s a).mp (k _)⟩
    intro x e
    obtain ⟨y,rfl⟩ := (T.exact_right n s x).mp e
    rw [h y, mz]
