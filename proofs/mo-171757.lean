import OMAStatements.S_mo_171757
import Mathlib

open OMA.S_mo_171757
namespace PB
variable {G H : AbGrp} {A B : PicardBrauerSpectrum}

local instance (G : AbGrp) : Zero G.carrier := ⟨G.zero⟩
local instance (G : AbGrp) : Add G.carrier := ⟨G.add⟩
local instance (G : AbGrp) : Neg G.carrier := ⟨G.neg⟩
local instance grp (G : AbGrp) : AddCommGroup G.carrier where
  zero := G.zero
  add := G.add
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel := G.add_left_neg
  add_comm := G.add_comm
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma nz (G : AbGrp) : G.neg G.zero = G.zero := neg_zero
lemma nn (G : AbGrp) (a : G.carrier) : G.neg (G.neg a) = a := neg_neg a
lemma na (G : AbGrp) (a b : G.carrier) :
    G.neg (G.add a b) = G.add (G.neg a) (G.neg b) := neg_add a b
lemma ex (G : AbGrp) (a b c d : G.carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) :=
  add_add_add_comm a b c d
lemma cancel (G : AbGrp) (a b : G.carrier) :
    G.add a (G.neg (G.add a b)) = G.neg b := by
  rw [na, ← G.add_assoc, G.add_comm a, G.add_left_neg, G.zero_add]

def sub (G : AbGrp) (P : G.carrier → Prop) (z : P G.zero)
    (a : ∀ x y, P x → P y → P (G.add x y))
    (n : ∀ x, P x → P (G.neg x)) : AbGrp where
  carrier := Subtype P
  zero := ⟨_, z⟩
  add x y := ⟨_, a _ _ x.2 y.2⟩
  neg x := ⟨_, n _ x.2⟩
  add_assoc _ _ _ := Subtype.ext (G.add_assoc _ _ _)
  zero_add _ := Subtype.ext (G.zero_add _)
  add_zero _ := Subtype.ext (G.add_zero _)
  add_left_neg _ := Subtype.ext (G.add_left_neg _)
  add_comm _ _ := Subtype.ext (G.add_comm _ _)

def prod (G H : AbGrp) : AbGrp where
  carrier := G.carrier × H.carrier
  zero := (G.zero, H.zero)
  add x y := (G.add x.1 y.1, H.add x.2 y.2)
  neg x := (G.neg x.1, H.neg x.2)
  add_assoc _ _ _ := Prod.ext (G.add_assoc _ _ _) (H.add_assoc _ _ _)
  zero_add _ := Prod.ext (G.zero_add _) (H.zero_add _)
  add_zero _ := Prod.ext (G.add_zero _) (H.add_zero _)
  add_left_neg _ := Prod.ext (G.add_left_neg _) (H.add_left_neg _)
  add_comm _ _ := Prod.ext (G.add_comm _ _) (H.add_comm _ _)

structure Pres where
  C : AbGrp
  D : AbGrp
  d : AbHom D C
  R : C.carrier → C.carrier → Prop
  iffR : ∀ x y, R x y ↔ ∃ t, C.add x (C.neg y) = d.toFun t

namespace Pres
variable (P : Pres)
lemma eqv : Equivalence P.R := by
  constructor
  · intro x
    exact (P.iffR ..).mpr ⟨_, (P.C.add_comm ..).trans ((P.C.add_left_neg _).trans P.d.map_zero.symm)⟩
  · intro x y h
    obtain ⟨t, ht⟩ := (P.iffR ..).mp h
    refine (P.iffR ..).mpr ⟨P.D.neg t, ?_⟩
    rw [P.d.map_neg, ← ht, na, nn, P.C.add_comm]
  · intro x y z h k
    obtain ⟨t, ht⟩ := (P.iffR ..).mp h
    obtain ⟨u, hu⟩ := (P.iffR ..).mp k
    refine (P.iffR ..).mpr ⟨P.D.add t u, ?_⟩
    rw [P.d.map_add, ← ht, ← hu, P.C.add_assoc x, ← P.C.add_assoc (P.C.neg y),
      P.C.add_left_neg, P.C.zero_add]

lemma sound {x y : P.C.carrier} (h : Quot.mk P.R x = Quot.mk P.R y) : P.R x y :=
  @Quotient.exact _ ⟨P.R, P.eqv⟩ x y h

def Q : AbGrp where
  carrier := Quot P.R
  zero := Quot.mk _ P.C.zero
  add := Quot.map₂ P.C.add (by
    intro a b c h
    simp only [P.iffR] at *
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by rw [na, ex, P.C.add_comm _ (P.C.neg _), P.C.add_left_neg, P.C.zero_add, ht]⟩)
    (by
    intro a b c h
    simp only [P.iffR] at *
    obtain ⟨t, ht⟩ := h
    exact ⟨t, by rw [na, ex, P.C.add_comm c, P.C.add_left_neg, P.C.add_zero, ht]⟩)
  neg := Quot.map P.C.neg (by
    intro a b h
    obtain ⟨t, ht⟩ := (P.iffR ..).mp h
    exact (P.iffR ..).mpr ⟨P.D.neg t, by rw [P.d.map_neg, ← ht, na]⟩)
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; exact congrArg (Quot.mk P.R) (P.C.add_assoc x y z)
  zero_add := by rintro ⟨x⟩; exact congrArg (Quot.mk P.R) (P.C.zero_add x)
  add_zero := by rintro ⟨x⟩; exact congrArg (Quot.mk P.R) (P.C.add_zero x)
  add_left_neg := by rintro ⟨x⟩; exact congrArg (Quot.mk P.R) (P.C.add_left_neg x)
  add_comm := by rintro ⟨x⟩ ⟨y⟩; exact congrArg (Quot.mk P.R) (P.C.add_comm x y)

end Pres

def ker (g : AbHom G H) := sub G (fun x => g.toFun x = H.zero) g.map_zero
  (by intros; rw [g.map_add]; simp_all only [H.zero_add])
  (by intros; rw [g.map_neg]; simp_all only [nz])

def pic (A : PicardBrauerSpectrum) : Pres where
  C := ker A.d1
  D := A.deg2
  d := {
    toFun := fun x => ⟨_, A.d1_comp_d2 x⟩
    map_zero := Subtype.ext A.d2.map_zero
    map_add := fun x y => Subtype.ext (A.d2.map_add x y)
    map_neg := fun x => Subtype.ext (A.d2.map_neg x) }
  R := PicRel A
  iffR := by
    intro x y
    apply exists_congr; intro t; exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

def br (A : PicardBrauerSpectrum) : Pres :=
  ⟨_, _, A.d1, BrRel A, fun _ _ => Iff.rfl⟩

variable (f : SpectrumMor A B)

def ru := sub A.deg2 (fun x => A.d2.toFun x = A.deg1.zero ∧ f.f2.toFun x = B.deg2.zero)
  ⟨A.d2.map_zero, f.f2.map_zero⟩
  (by rintro x y ⟨a,b⟩ ⟨c,d⟩; rw [A.d2.map_add, f.f2.map_add, a,b,c,d,
    A.deg1.zero_add, B.deg2.zero_add]; exact ⟨rfl,rfl⟩)
  (by rintro x ⟨a,b⟩; rw [A.d2.map_neg, f.f2.map_neg,a,b,nz,nz]; exact ⟨rfl,rfl⟩)

def rpc := sub (prod A.deg1 B.deg2)
  (fun p => A.d1.toFun p.1 = A.deg0.zero ∧
    B.deg1.add (f.f1.toFun p.1) (B.d2.toFun p.2) = B.deg1.zero)
  (connUPicCycle f ⟨_, B.d2.map_zero⟩).2
  (by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    simp only [prod, AbHom.map_add, a,c,AbGrp.zero_add]
    rw [ex,b,d,B.deg1.zero_add]
    simp)
  (by
    rintro x ⟨a,b⟩
    simp only [prod, AbHom.map_neg,a,nz, ← na,b,and_self])

def rp : Pres where
  C := rpc f
  D := A.deg2
  d := {
    toFun := fun x => ⟨(A.d2.toFun x, B.deg2.neg (f.f2.toFun x)), A.d1_comp_d2 x, by
      rw [B.d2.map_neg, f.comm2, B.deg1.add_comm, B.deg1.add_left_neg]⟩
    map_zero := Subtype.ext (Prod.ext A.d2.map_zero (by simp only [rpc,sub,prod,f.f2.map_zero,nz]))
    map_add := fun x y => Subtype.ext (Prod.ext (A.d2.map_add x y)
      (by simp only [rpc,sub,prod,f.f2.map_add,na]))
    map_neg := fun x => Subtype.ext (Prod.ext (A.d2.map_neg x)
      (by simp only [rpc,sub,prod,f.f2.map_neg])) }
  R := RelPicRel f
  iffR := by
    intro x y
    apply exists_congr; intro t; exact ⟨fun h => Subtype.ext (Prod.ext h.1 h.2), fun h => Prod.ext_iff.mp (Subtype.ext_iff.mp h)⟩

def rbc := sub (prod A.deg0 B.deg1)
  (fun p => B.deg0.add (f.f0.toFun p.1) (B.deg0.neg (B.d1.toFun p.2)) = B.deg0.zero)
  (connPicBrCycle f ⟨_, B.d1.map_zero⟩).2
  (by
    intro x y h k
    simp only [prod, AbHom.map_add, na]
    rw [ex,h,k,B.deg0.zero_add])
  (by
    intro x h
    simp only [prod, AbHom.map_neg]
    rw [← na,h,nz])

def rb : Pres where
  C := rbc f
  D := prod A.deg1 B.deg2
  d := {
    toFun := fun x => ⟨(A.d1.toFun x.1, B.deg1.add (f.f1.toFun x.1) (B.d2.toFun x.2)), by
      rw [B.d1.map_add, B.d1_comp_d2, B.deg0.add_zero,f.comm1,B.deg0.add_comm,B.deg0.add_left_neg]⟩
    map_zero := by
      apply Subtype.ext
      simp only [rbc,sub,prod,AbHom.map_zero,AbGrp.zero_add]
    map_add := by
      intro x y
      apply Subtype.ext
      simp only [rbc,sub,prod,AbHom.map_add]
      rw [ex]
    map_neg := by
      intro x
      apply Subtype.ext
      simp only [rbc,sub,prod,AbHom.map_neg,na] }
  R := RelBrRel f
  iffR := by
    intro x y
    constructor
    · rintro ⟨a,b,h,k⟩
      exact ⟨(a,b), Subtype.ext (Prod.ext h k)⟩
    · rintro ⟨⟨a,b⟩,h⟩
      exact ⟨a,b, Prod.ext_iff.mp (Subtype.ext_iff.mp h)⟩

def liftQ (P T : Pres) (g : AbHom P.C T.C)
    (h : ∀ x y, P.R x y → T.R (g.toFun x) (g.toFun y)) : AbHom P.Q T.Q where
  toFun := Quot.map g.toFun h
  map_zero := congrArg (Quot.mk T.R) g.map_zero
  map_add := by rintro ⟨x⟩ ⟨y⟩; exact congrArg (Quot.mk T.R) (g.map_add x y)
  map_neg := by rintro ⟨x⟩; exact congrArg (Quot.mk T.R) (g.map_neg x)

def inc : AbHom (ru f) (ker A.d2) where
  toFun x := ⟨_, x.2.1⟩
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

def mu : AbHom (ker A.d2) (ker B.d2) where
  toFun x := ⟨f.f2.toFun x.1, by rw [← f.comm2, x.2, f.f1.map_zero]⟩
  map_zero := Subtype.ext f.f2.map_zero
  map_add x y := Subtype.ext (f.f2.map_add x.1 y.1)
  map_neg x := Subtype.ext (f.f2.map_neg x.1)

def cu : AbHom (ker B.d2) (rp f).Q where
  toFun y := Quot.mk _ (connUPicCycle f y)
  map_zero := rfl
  map_add _ _ := congrArg (Quot.mk (RelPicRel f))
    (Subtype.ext (Prod.ext (A.deg1.zero_add _).symm rfl))
  map_neg _ := congrArg (Quot.mk (RelPicRel f))
    (Subtype.ext (Prod.ext (nz _).symm rfl))

def fp := liftQ (rp f) (pic A)
  ⟨fun p => ⟨_,p.2.1⟩, rfl, fun _ _ => rfl, fun _ => rfl⟩
  (by rintro x y ⟨t,h,_⟩; exact ⟨t,h⟩)

def mp := liftQ (pic A) (pic B)
  ⟨pushPicCycle f, Subtype.ext f.f1.map_zero,
    fun x y => Subtype.ext (f.f1.map_add x.1 y.1),
    fun x => Subtype.ext (f.f1.map_neg x.1)⟩
  (by
    rintro x y ⟨t,h⟩
    refine ⟨f.f2.toFun t, ?_⟩
    exact (by rw [← f.comm2, ← h, f.f1.map_add, f.f1.map_neg]; rfl))

def cp := liftQ (pic B) (rb f)
  ⟨connPicBrCycle f, rfl,
    fun _ _ => Subtype.ext (Prod.ext (A.deg0.zero_add _).symm rfl),
    fun _ => Subtype.ext (Prod.ext (nz _).symm rfl)⟩
  (by
    rintro x y ⟨t,h⟩
    refine ⟨A.deg1.zero,t,?_,?_⟩
    · change A.deg0.add A.deg0.zero (A.deg0.neg A.deg0.zero) = _
      rw [nz,A.deg0.zero_add,A.d1.map_zero]
    · rw [f.f1.map_zero,B.deg1.zero_add]; exact h)

def fb := liftQ (rb f) (br A)
  ⟨fun p => p.1.1,rfl,fun _ _ => rfl,fun _ => rfl⟩
  (by rintro x y ⟨a,b,h,_⟩; exact ⟨a,h⟩)

def mb := liftQ (br A) (br B) f.f0
  (by
    rintro x y ⟨t,h⟩
    refine ⟨f.f1.toFun t, ?_⟩
    erw [← f.comm1, ← h, f.f0.map_add, f.f0.map_neg])

lemma exactOf {K : AbGrp} {g : AbHom G H} {h : AbHom H K}
    (lift : ∀ y, h.toFun y = K.zero → ∃ x, g.toFun x = y)
    (comp : ∀ x, h.toFun (g.toFun x) = K.zero) : IsExactAt g h :=
  fun y => ⟨lift y, by rintro ⟨x,rfl⟩; exact comp x⟩

lemma eqZ (P : Pres) (x : P.C.carrier) :
    Quot.mk P.R x = P.Q.zero ↔ ∃ t, x = P.d.toFun t := by
  have e : Quot.mk P.R x = P.Q.zero ↔ P.R x P.C.zero :=
    ⟨fun h => P.sound h, Quot.sound⟩
  rw [e,P.iffR,nz,P.C.add_zero]

lemma eu : IsExactAt (mu f) (cu f) := by
  apply exactOf
  · intro y h
    obtain ⟨t,e⟩ := (eqZ (rp f) (connUPicCycle f y)).mp h
    have a : A.deg1.zero = A.d2.toFun t := congrArg (fun p : RelPicCycle f => p.1.1) e
    have b : y.1 = B.deg2.neg (f.f2.toFun t) := congrArg (fun p : RelPicCycle f => p.1.2) e
    exact ⟨⟨A.deg2.neg t, by erw [A.d2.map_neg,← a,nz]⟩,
      Subtype.ext ((f.f2.map_neg t).trans b.symm)⟩
  · intro x
    apply (eqZ (rp f) (connUPicCycle f ((mu f).toFun x))).mpr
    refine ⟨A.deg2.neg x.1, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change A.deg1.zero = A.d2.toFun (A.deg2.neg x.1)
      erw [A.d2.map_neg,x.2,nz]
    · change f.f2.toFun x.1 = B.deg2.neg (f.f2.toFun (A.deg2.neg x.1))
      erw [f.f2.map_neg,nn]

lemma ep : IsExactAt (cu f) (fp f) := by
  apply exactOf
  · rintro ⟨p⟩ h
    obtain ⟨t,e⟩ := (eqZ (pic A) ⟨p.1.1,p.2.1⟩).mp h
    have a : p.1.1 = A.d2.toFun t := congrArg (fun x : PicCycle A => x.1) e
    have c := p.2.2
    let y : UnitCarrier B := ⟨B.deg2.add p.1.2 (f.f2.toFun t), by
      erw [B.d2.map_add,← f.comm2,← a,B.deg1.add_comm]; exact c⟩
    refine ⟨y, Eq.symm (Quot.sound (r := RelPicRel f) ?_)⟩
    refine ⟨t,?_,?_⟩
    · change A.deg1.add p.1.1 (A.deg1.neg A.deg1.zero) = _
      erw [nz,A.deg1.add_zero,a]
    · exact cancel _ _ _
  · intro y
    rfl

lemma ea : IsExactAt (fp f) (mp f) := by
  apply exactOf
  · rintro ⟨p⟩ h
    obtain ⟨t,e⟩ := (eqZ (pic B) (pushPicCycle f p)).mp h
    have a : f.f1.toFun p.1 = B.d2.toFun t := congrArg (fun x : PicCycle B => x.1) e
    exact ⟨Quot.mk (RelPicRel f) ⟨(p.1,B.deg2.neg t),p.2,by
      erw [B.d2.map_neg,a,B.deg1.add_comm,B.deg1.add_left_neg]⟩,rfl⟩
  · rintro ⟨p⟩
    apply (eqZ (pic B) (pushPicCycle f ⟨p.1.1,p.2.1⟩)).mpr
    refine ⟨B.deg2.neg p.1.2, Subtype.ext ?_⟩
    change f.f1.toFun p.1.1 = B.d2.toFun (B.deg2.neg p.1.2)
    erw [B.d2.map_neg]
    exact eq_neg_of_add_eq_zero_left p.2.2

lemma eb : IsExactAt (mp f) (cp f) := by
  apply exactOf
  · rintro ⟨p⟩ h
    obtain ⟨⟨a,b⟩,e⟩ := (eqZ (rb f) (connPicBrCycle f p)).mp h
    have u : A.deg0.zero = A.d1.toFun a := congrArg (fun x : RelBrCycle f => x.1.1) e
    have v : p.1 = B.deg1.add (f.f1.toFun a) (B.d2.toFun b) :=
      congrArg (fun x : RelBrCycle f => x.1.2) e
    refine ⟨Quot.mk (PicRel A) ⟨a,u.symm⟩, Eq.symm (Quot.sound (r := PicRel B) ?_)⟩
    refine ⟨b,?_⟩
    change B.deg1.add p.1 (B.deg1.neg (f.f1.toFun a)) = B.d2.toFun b
    erw [v,B.deg1.add_comm,← B.deg1.add_assoc,B.deg1.add_left_neg,B.deg1.zero_add]
  · rintro ⟨x⟩
    apply (eqZ (rb f) (connPicBrCycle f (pushPicCycle f x))).mpr
    refine ⟨(x.1,B.deg2.zero),Subtype.ext (Prod.ext x.2.symm ?_)⟩
    change f.f1.toFun x.1 = B.deg1.add (f.f1.toFun x.1) (B.d2.toFun B.deg2.zero)
    erw [B.d2.map_zero,B.deg1.add_zero]

lemma er : IsExactAt (cp f) (fb f) := by
  apply exactOf
  · rintro ⟨p⟩ h
    obtain ⟨a,e⟩ := (eqZ (br A) p.1.1).mp h
    change p.1.1 = A.d1.toFun a at e
    have c := p.2
    erw [e,f.comm1] at c
    let q : PicCycle B := ⟨B.deg1.add p.1.2 (B.deg1.neg (f.f1.toFun a)),by
      erw [B.d1.map_add,B.d1.map_neg]
      exact (show B.d1.toFun p.1.2 - B.d1.toFun (f.f1.toFun a) = 0 from
        sub_eq_zero.mpr (sub_eq_zero.mp c).symm)⟩
    refine ⟨Quot.mk (PicRel B) q, Eq.symm (Quot.sound (r := RelBrRel f) ?_)⟩
    refine ⟨a,B.deg2.zero,?_,?_⟩
    · change A.deg0.add p.1.1 (A.deg0.neg A.deg0.zero) = _
      erw [nz,A.deg0.add_zero,e]
    · change B.deg1.add p.1.2 (B.deg1.neg (B.deg1.add p.1.2 (B.deg1.neg (f.f1.toFun a)))) = _
      erw [cancel,nn,B.d2.map_zero,B.deg1.add_zero]
  · rintro ⟨x⟩
    rfl

lemma ez : IsExactAt (fb f) (mb f) := by
  apply exactOf
  · rintro ⟨x⟩ h
    obtain ⟨a,e⟩ := (eqZ (br B) (f.f0.toFun x)).mp h
    change f.f0.toFun x = B.d1.toFun a at e
    exact ⟨Quot.mk (RelBrRel f) ⟨(x,a),by
      erw [e,B.deg0.add_comm,B.deg0.add_left_neg]⟩,rfl⟩
  · rintro ⟨p⟩
    exact (eqZ (br B) _).mpr ⟨p.1.2, sub_eq_zero.mp p.2⟩

def seq : PicardBrauerSequence f where
  gRelU := ru f
  gUA := ker A.d2
  gUB := ker B.d2
  gRelPic := (rp f).Q
  gPicA := (pic A).Q
  gPicB := (pic B).Q
  gRelBr := (rb f).Q
  gBrA := (br A).Q
  gBrB := (br B).Q
  hcRelU := rfl
  hcUA := rfl
  hcUB := rfl
  hcRelPic := rfl
  hcPicA := rfl
  hcPicB := rfl
  hcRelBr := rfl
  hcBrA := rfl
  hcBrB := rfl
  iRelU := inc f
  mapU := mu f
  connUPic := cu f
  forgetPic := fp f
  mapPic := mp f
  connPicBr := cp f
  forgetBr := fb f
  mapBr := mb f
  add_UB_val _ _ := rfl
  zero_RelPic := rfl
  zero_RelBr := rfl
  zero_BrA := rfl
  iRelU_val _ := rfl
  mapU_val _ := rfl
  connUPic_val _ := rfl
  forgetPic_val _ := rfl
  mapPic_val _ := rfl
  connPicBr_val _ := rfl
  forgetBr_val _ := rfl
  mapBr_val _ := rfl
  exact_RelU := fun _ h => Subtype.ext (congrArg (fun x : UnitCarrier A => x.1) h)
  exact_UA := exactOf (fun y h => ⟨⟨y.1,y.2,congrArg (fun x : UnitCarrier B => x.1) h⟩,rfl⟩)
    (fun x => Subtype.ext x.2.2)
  exact_UB := eu f
  exact_RelPic := ep f
  exact_PicA := ea f
  exact_PicB := eb f
  exact_RelBr := er f
  exact_BrA := ez f

variable {A' B' : PicardBrauerSpectrum} {f} {f' : SpectrumMor A' B'}
    (sq : SpectrumSquare f f')

def sp : RelPicCarrier f → RelPicCarrier f' :=
  Quot.map (sqRelPicCycle sq) (by
    rintro p q ⟨a,h,k⟩
    refine ⟨sq.alpha.f2.toFun a, ?_, ?_⟩
    · simp only [sqRelPicCycle, ← AbHom.map_neg, ← AbHom.map_add,h,sq.alpha.comm2]
    · simp only [sqRelPicCycle, ← sq.beta.f2.map_neg, ← sq.beta.f2.map_add,k,
        ← sq.sq2])

def sb : RelBrCarrier f → RelBrCarrier f' :=
  Quot.map (sqRelBrCycle sq) (by
    rintro p q ⟨a,b,h,k⟩
    refine ⟨sq.alpha.f1.toFun a, sq.beta.f2.toFun b, ?_, ?_⟩
    · simp only [sqRelBrCycle, ← AbHom.map_neg, ← AbHom.map_add,h,sq.alpha.comm1]
    · simp only [sqRelBrCycle]
      rw [← sq.beta.f1.map_neg, ← sq.beta.f1.map_add,k,sq.beta.f1.map_add,
        sq.sq1,sq.beta.comm2])

def tr {X Y : Type} (e : X = Y) (x : X) : Y := Eq.rec (motive := fun T _ => T) x e

lemma inj {X Y : Type} (e : X = Y) {x y : X} (h : tr e x = tr e y) : x = y := by
  cases e
  exact h

lemma back {X Y : Type} (e : X = Y) (x : X) : tr e.symm (tr e x) = x := by
  cases e
  rfl

end PB

open PB

theorem OMA.solution : type_of% @OMA.S_mo_171757.main := by
  refine ⟨fun _ _ f => ⟨PB.seq f⟩, ?_, ?_⟩
  · intro A B A' B' f f' sq s s'
    refine ⟨sp sq,sb sq,fun _ => rfl,fun _ => rfl,?_,?_⟩
    · intro y
      erw [s.connUPic_val,s'.connUPic_val]
      exact congrArg (Quot.mk (RelPicRel f'))
        (Subtype.ext (Prod.ext sq.alpha.f1.map_zero rfl))
    · intro q
      rw [s.connPicBr_val,s'.connPicBr_val]
      exact congrArg (Quot.mk (RelBrRel f'))
        (Subtype.ext (Prod.ext sq.alpha.f0.map_zero rfl))
  · intro s
    let u : UnitCarrier witnessB := ⟨(1 : Int),rfl⟩
    let p : PicCycle witnessB := ⟨(1 : Int),rfl⟩
    intro u1 p1
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      have e := s.connUPic_val u
      change tr s.hcRelPic (s.connUPic.toFun u1) = _ at e
      rw [h] at e
      obtain ⟨a,ha⟩ := (eqZ (rp witnessMor) (connUPicCycle witnessMor u)).mp
        (e.symm.trans s.zero_RelPic)
      have k := congrArg (fun x : RelPicCycle witnessMor => x.1.2) ha
      change Int at a
      change (1 : Int) = -(a + a) at k
      omega
    · rw [← s.connUPic.map_add]
      let v := s.gUB.add u1 u1
      have hv : tr s.hcUB v = (⟨(2 : Int),rfl⟩ : UnitCarrier witnessB) :=
        Subtype.ext (s.add_UB_val u u)
      have e := s.connUPic_val (tr s.hcUB v)
      change tr s.hcRelPic (s.connUPic.toFun (tr s.hcUB.symm (tr s.hcUB v))) = _ at e
      rw [back,hv] at e
      apply PB.inj s.hcRelPic
      exact e.trans (((eqZ (rp witnessMor) (connUPicCycle witnessMor ⟨(2 : Int),rfl⟩)).mpr
        ⟨(-1 : Int),rfl⟩).trans s.zero_RelPic.symm)
    · intro h
      have e := s.connPicBr_val p
      change tr s.hcRelBr (s.connPicBr.toFun p1) = _ at e
      rw [h] at e
      obtain ⟨⟨a,b⟩,ha⟩ := (eqZ (rb witnessMor) (connPicBrCycle witnessMor p)).mp
        (e.symm.trans s.zero_RelBr)
      have k := congrArg (fun x : RelBrCycle witnessMor => x.1.2) ha
      change Int at a
      change (1 : Int) = (a + a) + 0 at k
      omega
    · let r : RelBrCycle witnessMor := ⟨((1 : Int),(0 : Int)),rfl⟩
      refine ⟨tr s.hcRelBr.symm (Quot.mk (RelBrRel witnessMor) r),s.forgetBr_val r,?_⟩
      intro h
      obtain ⟨a,ha⟩ := (eqZ (br witnessA) (1 : Int)).mp (h.trans s.zero_BrA)
      change Int at a
      change (1 : Int) = a + a at ha
      omega
