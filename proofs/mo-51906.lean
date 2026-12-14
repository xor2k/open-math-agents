import OMAStatements.S_mo_51906
import Mathlib.Tactic.Ring

open OMA.S_mo_51906
namespace BundleProof

variable {R : Type} [CommRing R]

lemma swap (M : RMod R) (a b c d : M.carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc]

lemma az {M N : RMod R} {f : M.carrier → N.carrier}
    (h : ∀ a b, f (M.add a b) = N.add (f a) (f b)) : f M.zero = N.zero := by
  have e := h M.zero M.zero
  rw [M.zero_add] at e
  have k := congrArg (fun x => N.add x (N.neg (f M.zero))) e
  rw [N.add_assoc, N.add_neg_cancel, N.add_zero] at k
  exact k.symm

lemma closed {B : BigradedAlg R} (P : B.alg.toMod.carrier → Prop)
    (z : P B.alg.toMod.zero)
    (ad : ∀ x y, P x → P y → P (B.alg.toMod.add x y))
    (pr : ∀ x y, B.H 1 0 x → B.H 0 1 y → P (B.alg.mul x y))
    {x} (hx : Decomp11 B x) : P x := by
  obtain ⟨l,h,rfl⟩ := hx
  induction l with
  | nil => exact z
  | cons p l ih =>
    have hp := h p (by simp)
    exact ad _ _ (pr _ _ hp.1 hp.2) (ih fun q hq => h q (by simp [hq]))

lemma hom11 {B : BigradedAlg R} {x} (hx : Decomp11 B x) : B.H 1 1 x :=
  closed (B.H 1 1) (B.H_zero 1 1) (B.H_add 1 1) (B.H_mul 1 0 0 1) hx

abbrev V := Int × Int × Int × Int × Int

abbrev m : RMod Int where
  carrier := V
  zero := (0,0,0,0,0)
  add := fun x y => (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2.1+y.2.2.2.1,x.2.2.2.2+y.2.2.2.2)
  neg := fun x => (-x.1,-x.2.1,-x.2.2.1,-x.2.2.2.1,-x.2.2.2.2)
  smul := fun r x => (r*x.1,r*x.2.1,r*x.2.2.1,r*x.2.2.2.1,r*x.2.2.2.2)
  add_assoc := by intros; simp [add_assoc]
  add_comm := by intros; simp [add_comm]
  zero_add := by intros; simp
  add_zero := by intros; simp
  add_neg_cancel := by intros; simp
  smul_add := by intros; simp [mul_add]
  add_smul := by intros; simp [add_mul]
  mul_smul := by intros; simp [mul_assoc]
  one_smul := by intros; simp

abbrev alg : CAlg Int where
  toMod := m
  one := (1,0,0,0,0)
  mul := fun x y => (x.1*y.1,x.1*y.2.1+x.2.1*y.1,x.1*y.2.2.1+x.2.2.1*y.1,x.1*y.2.2.2.1+x.2.2.2.1*y.1+x.2.1*y.2.2.1+x.2.2.1*y.2.1,x.1*y.2.2.2.2+x.2.2.2.2*y.1)
  mul_assoc := by intros; simp [m]; (repeat' apply And.intro) <;> ring
  mul_comm := by intros; simp [m]; (repeat' apply And.intro) <;> ring
  one_mul := by intros; simp [m]
  left_distrib := by intros; simp [m]; (repeat' apply And.intro) <;> ring
  smul_mul_assoc := by intros; simp [m]; (repeat' apply And.intro) <;> ring

def u : V → V := fun x => (0,x.2.1,0,x.2.2.2.1,x.2.2.2.2)
def v : V → V := fun x => (0,0,x.2.2.1,x.2.2.2.1,x.2.2.2.2)

lemma du : IsAlgDer alg u := by
  simp [IsAlgDer, IsRLinear, alg, m, u]; intros; (repeat' apply And.intro) <;> ring

lemma dv : IsAlgDer alg v := by
  simp [IsAlgDer, IsRLinear, alg, m, v]; intros; (repeat' apply And.intro) <;> ring

lemma prod {D} (h : IsAlgDer alg D) (p q : Nat) (x y : V)
    (a : D x = m.smul p x) (b : D y = m.smul q y) :
    D (alg.mul x y) = m.smul (↑(p+q) : Int) (alg.mul x y) := by
  rw [h.2, a, b, Nat.cast_add, m.add_smul, alg.smul_mul_assoc,
    alg.mul_comm x (m.smul q y), alg.smul_mul_assoc, alg.mul_comm y]

def model : BigradedAlg Int where
  alg := alg
  E1 := u
  E2 := v
  H := fun p q x => u x = m.smul p x ∧ v x = m.smul q x
  E1_der := du
  E2_der := dv
  E1_E2_comm := by intros; rfl
  H_zero := by simp [u,v]
  H_add := by
    rintro p q x y ⟨a,b⟩ ⟨c,d⟩
    change u (m.add x y) = _ ∧ v (m.add x y) = _
    rw [show u (m.add x y) = m.add (u x) (u y) from du.1.1 x y,
      show v (m.add x y) = m.add (v x) (v y) from dv.1.1 x y,
      a,b,c,d,m.smul_add,m.smul_add]
    exact ⟨rfl,rfl⟩
  H_neg := by
    rintro p q x ⟨a,b⟩
    simp [u,v] at *
    grind
  H_smul := by
    rintro p q r x ⟨a,b⟩
    change u (m.smul r x) = _ ∧ v (m.smul r x) = _
    rw [show u (m.smul r x) = m.smul r (u x) from du.1.2 r x,
      show v (m.smul r x) = m.smul r (v x) from dv.1.2 r x,
      a,b, ← m.mul_smul, ← m.mul_smul, ← m.mul_smul, ← m.mul_smul,
      mul_comm r (p : Int), mul_comm r (q : Int)]
    exact ⟨rfl,rfl⟩
  H_one := by simp [u,v]
  H_mul := fun p q i j x y a b => ⟨prod du p i x y a.1 b.1, prod dv q j x y a.2 b.2⟩
  H_E1 := fun _ _ _ a => a.1
  H_E2 := fun _ _ _ a => a.2

def proj (x : V) := x.2.2.2.2

lemma dec (n : Int) : Decomp11 model (0,0,0,n,0) := by
  refine ⟨[((0,n,0,0,0),(0,0,1,0,0))], ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst p
    simp [model,alg,m,u,v]
  · simp [modSum,model,alg,m]

lemma core : IsCoreProj model intMod proj := by
  refine ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  rintro ⟨a,b,c,d,e⟩ h
  constructor
  · intro k
    change e = 0 at k
    simp [model,alg,m,u,v] at h
    have ha : a = 0 := by grind
    have hb : b = 0 := by grind
    have hc : c = 0 := by grind
    subst a b c e
    exact dec d
  · apply closed (B := model) (fun x => proj x = 0) rfl
    · intro x y hx hy
      change proj x + proj y = 0
      rw [hx,hy,add_zero]
    · rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩ hx hy
      simp [model,alg,m,u,v,proj] at *
      grind

def sec (n t : Int) : V := (0,0,0,t*n,t)

lemma splitCore (n : Int) : IsCoreSection model intMod proj (sec n) := by
  simp [IsCoreSection,IsRLinear,model,alg,m,intMod,proj,sec,u,v,add_mul,mul_assoc]

lemma classify (A B C D E G : RMod R) (f : A.carrier → D.carrier)
    (g : B.carrier → E.carrier)
    (F : A.carrier × B.carrier × C.carrier → D.carrier × E.carrier × G.carrier) :
    IsDVBMorph A B C D E G f g F ↔
      ∃ d : DVBMorphData A B C D E G,
        d.fA = f ∧ d.fB = g ∧ ∀ x, F x = evalDVBMorph d x := by
  constructor
  · rintro ⟨fa,fb,za,va,vs,zb,ha,hs⟩
    let k := fun a b c => (F (a,b,c)).2.2
    have Vadd (a b c y z) :
        k a (B.add b y) (C.add c z) = G.add (k a b c) (k a y z) :=
      congrArg (fun x => x.2.2) (va (a,b,c) (a,y,z) rfl)
    have Hadd (a b c y z) :
        k (A.add a y) b (C.add c z) = G.add (k a b c) (k y b z) :=
      congrArg (fun x => x.2.2) (ha (a,b,c) (y,b,z) rfl)
    have Vs (r a b c) : k a (B.smul r b) (C.smul r c) = G.smul r (k a b c) :=
      congrArg (fun x => x.2.2) (vs r (a,b,c))
    have Hs (r a b c) : k (A.smul r a) b (C.smul r c) = G.smul r (k a b c) :=
      congrArg (fun x => x.2.2) (hs r (a,b,c))
    have sz (M : RMod R) (r : R) : M.smul r M.zero = M.zero :=
      az (M := M) (N := M) (f := M.smul r) (M.smul_add r)
    refine ⟨⟨f,g,k A.zero B.zero,fun a b => k a b C.zero,?_,?_,?_,?_⟩,rfl,rfl,?_⟩
    · constructor
      · intro a y
        simpa only [ha,fa,hAdd] using
          congrArg Prod.fst (ha (a,B.zero,C.zero) (y,B.zero,C.zero) rfl)
      · intro r a
        simpa only [fa,hSmul] using congrArg Prod.fst (hs r (a,B.zero,C.zero))
    · constructor
      · intro b y
        simpa only [fb,vAdd] using
          congrArg (fun x => x.2.1) (va (A.zero,b,C.zero) (A.zero,y,C.zero) rfl)
      · intro r b
        simpa only [fb,vSmul] using congrArg (fun x => x.2.1) (vs r (A.zero,b,C.zero))
    · exact ⟨fun c z => by simpa only [B.zero_add] using Vadd A.zero B.zero c B.zero z,
        fun r c => by simpa only [sz] using Vs r A.zero B.zero c⟩
    · exact ⟨fun a y b => by simpa only [C.zero_add] using Hadd a b C.zero y C.zero,
        fun r a b => by simpa only [sz] using Hs r a b C.zero,
        fun a b y => by simpa only [C.zero_add] using Vadd a b C.zero y C.zero,
        fun r a b => by simpa only [sz] using Vs r a b C.zero⟩
    · rintro ⟨a,b,c⟩
      refine Prod.ext (fa _) (Prod.ext (fb _) ?_)
      change k a b c = G.add (k A.zero B.zero c) (k a b C.zero)
      have z : k a B.zero C.zero = G.zero := congrArg (fun x => x.2.2) (za a)
      have e := Hadd A.zero B.zero c a C.zero
      rw [A.zero_add,C.add_zero,z,G.add_zero] at e
      simpa only [B.zero_add,C.add_zero,e] using Vadd a B.zero c b C.zero
  · rintro ⟨d,rfl,rfl,h⟩
    have z {M N : RMod R} {l : M.carrier → N.carrier} (hl : IsRLinear M N l) :
        l M.zero = N.zero := az (M := M) (N := N) hl.1
    have zl (b) : d.twist A.zero b = G.zero :=
      az (M := A) (N := G) (f := fun a => d.twist a b) (fun a y => d.twist_bilin.1 a y b)
    have zr (a) : d.twist a B.zero = G.zero :=
      az (M := B) (N := G) (f := d.twist a) (d.twist_bilin.2.2.1 a)
    refine ⟨fun x => by rw [h]; rfl, fun x => by rw [h]; rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [h,evalDVBMorph,vZero,z d.fB_lin,z d.fC_lin,zr,G.add_zero]
    · intro x y e
      simp only [h,evalDVBMorph,vAdd,e,d.fB_lin.1,d.fC_lin.1,d.twist_bilin.2.2.1]
      rw [swap G]
    · simp [h,evalDVBMorph,vSmul,d.fB_lin.2,d.fC_lin.2,d.twist_bilin.2.2.2,G.smul_add]
    · simp [h,evalDVBMorph,hZero,z d.fA_lin,z d.fC_lin,zl,G.add_zero]
    · intro x y e
      simp only [h,evalDVBMorph,hAdd,e,d.fA_lin.1,d.fC_lin.1,d.twist_bilin.1]
      rw [swap G]
    · simp [h,evalDVBMorph,hSmul,d.fA_lin.2,d.fC_lin.2,d.twist_bilin.2.1,G.smul_add]

end BundleProof

open BundleProof

theorem OMA.solution : type_of% @OMA.S_mo_51906.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro R _ B C π hp
    have ker {x} (h : Decomp11 B x) := (hp.2 x (hom11 h)).mpr h
    have z := az (M := B.alg.toMod) (N := C) (f := π) hp.1.1
    refine ⟨?_,?_,?_,?_⟩
    · intro x y hx hy
      apply (hp.2 _ (B.H_add 1 1 x y (hom11 hx) (hom11 hy))).mp
      rw [hp.1.1,ker hx,ker hy,C.zero_add]
    · intro r x hx
      apply (hp.2 _ (B.H_smul 1 1 r x (hom11 hx))).mp
      rw [hp.1.2,ker hx]
      exact az (M := C) (N := C) (f := C.smul r) (C.smul_add r)
    · intro s t hs ht c
      have h := B.H_add 1 1 _ _ (ht.2.1 c) (B.H_neg 1 1 _ (hs.2.1 c))
      refine ⟨h,(hp.2 _ h).mp ?_⟩
      rw [hp.1.1,ht.2.2]
      have e := hp.1.1 (s c) (B.alg.toMod.neg (s c))
      rw [B.alg.toMod.add_neg_cancel,z] at e
      rw [hs.2.2] at e
      exact e.symm
    · intro s d hs hd h
      refine ⟨⟨?_,?_⟩,fun c => B.H_add 1 1 _ _ (hs.2.1 c) (h c).1,?_⟩
      · intro a b
        dsimp only
        rw [hs.1.1,hd.1,BundleProof.swap]
      · intro r a
        dsimp only
        rw [hs.1.2,hd.2,B.alg.toMod.smul_add]
      · intro c
        rw [hp.1.1,hs.2.2,ker (h c).2,C.add_zero]
  · intro R _ A B C
    constructor
    · intro x y z w _ _ _ _
      simp only [hAdd,vAdd]
      rw [BundleProof.swap C]
    · intro t s x
      simp only [biScale,hSmul,vSmul,← C.mul_smul,mul_comm s t,and_self]
  · intro R _ A B C D E G f g F
    exact classify A B C D E G f g F
  · intro R _ A B C D E G I J K f g x
    simp only [evalDVBMorph,compDVBMorph,g.fC_lin.1,K.add_assoc]
  · refine ⟨model,proj,sec 0,sec 1,core,splitCore 0,splitCore 1,?_,?_⟩
    · intro h
      have e := congrArg (fun x : V => x.2.2.2.1) h
      simp [sec] at e
    · convert dec 1 using 1
      simp [model,alg,m,sec]
  · intro R _ A B C P Q T _ _ ht _ _ _ d a b c e x i j k
    simp only [evalDVBMorph,a,b,ht.1,c,e,i,j,k, and_self]
