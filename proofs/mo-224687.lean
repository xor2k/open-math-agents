import OMAStatements.S_mo_224687
import Mathlib

open OMA.S_mo_224687
namespace Approx

variable {C : AbCat} {M N D W : C.Obj}

lemma selfAdd (C : AbCat) (M : C.Obj) : InAdd C M M :=
  ⟨1, C.inl M _, C.fst M _, C.fst_inl M _⟩

lemma retract {X Y : C.Obj} (h : InAdd C M Y) (s : C.Hom X Y) (r : C.Hom Y X)
    (e : C.comp r s = C.id X) : InAdd C M X := by
  obtain ⟨d,i,p,hp⟩ := h
  exact ⟨d, C.comp i s, C.comp r p, by
    rw [C.comp_assoc, ← C.comp_assoc p, hp, C.id_comp, e]⟩

lemma expand (f : C.Hom D N) (h : ∀ g : C.Hom M N, ∃ t, C.comp f t = g)
    (d : ℕ) (g : C.Hom (finPow C M d) N) : ∃ t, C.comp f t = g := by
  induction d with
  | zero => exact ⟨C.zero _ _, by rw [C.comp_zero]; exact (C.from_zeroObj_unique g).symm⟩
  | succ d ih =>
    let T := finPow C M d
    revert g
    rw [finPow]
    intro g
    obtain ⟨a,ha⟩ := h (C.comp g (C.inl M T))
    obtain ⟨b,hb⟩ := ih (C.comp g (C.inr M T))
    refine ⟨C.add (C.comp a (C.fst M T)) (C.comp b (C.snd M T)), ?_⟩
    rw [C.comp_add, ← C.comp_assoc, ha, ← C.comp_assoc f, hb,
      C.comp_assoc, C.comp_assoc, ← C.comp_add, C.biproduct_id, C.comp_id]

lemma approx (f : C.Hom D N) (hd : InAdd C M D)
    (h : ∀ g : C.Hom M N, ∃ t, C.comp f t = g) : IsRightApprox C (InAdd C M) f := by
  refine ⟨hd, ?_⟩
  rintro X g ⟨d,i,p,hp⟩
  obtain ⟨a,ha⟩ := expand f h d (C.comp g p)
  exact ⟨C.comp a i, by rw [← C.comp_assoc, ha, C.comp_assoc, hp, C.comp_id]⟩

lemma eval {d : ℕ} (φ : Fin d → C.Hom M N) (c : Fin d → C.Hom M M) :
    ∃ t, C.comp (evalMor C φ) t = homSum C (fun i => C.comp (φ i) (c i)) := by
  induction d with
  | zero => exact ⟨C.zero _ _, C.comp_zero _⟩
  | succ d ih =>
    obtain ⟨a,ha⟩ := ih (fun i => φ i.succ) (fun i => c i.succ)
    refine ⟨C.add (C.comp (C.inl M (finPow C M d)) (c 0))
      (C.comp (C.inr M _) a), ?_⟩
    simp only [evalMor, finPow, homSum, C.add_comp, C.comp_assoc]
    simp only [C.comp_add, ← C.comp_assoc (C.fst _ _), ← C.comp_assoc (C.snd _ _), C.fst_inl, C.snd_inr, C.fst_inr,
      C.snd_inl, C.zero_comp, C.id_comp, C.zero_add, ha]
    rw [C.comp_zero, C.add_comm _ (C.zero _ _), C.zero_add]
    rfl

lemma extend {K E X : C.Obj} {u : C.Hom K E} {v : C.Hom E W}
    (h : C.IsSES u v) (g : C.Hom K X) (hx : Ext1Vanishes C W X) :
    ∃ t, C.comp t u = g := by
  obtain ⟨P,j,q,a,hj,ha,_,_⟩ := C.pushout_ses g h
  obtain ⟨r,hr⟩ := hx hj
  exact ⟨C.comp r a, by rw [C.comp_assoc, ha, ← C.comp_assoc, hr, C.id_comp]⟩

lemma power (h : Ext1Vanishes C M M) (d : ℕ) : Ext1Vanishes C M (finPow C M d) := by
  induction d with
  | zero =>
    intro E u v _
    exact ⟨C.zero _ _, by rw [C.zero_comp]; exact (C.to_zeroObj_unique _).symm⟩
  | succ d ih =>
    rw [finPow]
    intro E u v hu
    obtain ⟨a,ha⟩ := extend hu (C.fst _ _) h
    obtain ⟨b,hb⟩ := extend hu (C.snd _ _) ih
    exact ⟨C.add (C.comp (C.inl _ _) a) (C.comp (C.inr _ _) b), by
      rw [C.add_comp, C.comp_assoc, ha, C.comp_assoc, hb, C.biproduct_id]⟩

lemma rigid (C : AbCat) (M D : C.Obj) (h : Ext1Vanishes C M M)
    (hd : InAdd C M D) : Ext1Vanishes C M D := by
  obtain ⟨d,i,p,hp⟩ := hd
  intro E u v hu
  obtain ⟨t,ht⟩ := extend hu i (power h d)
  exact ⟨C.comp p t, by rw [C.comp_assoc, ht, hp]⟩

lemma kernel {K : C.Obj} {i : C.Hom K D} {f : C.Hom D N}
    (hi : C.IsSES i f) (X : C.Obj → Prop) (hf : IsRightApprox C X f)
    (hw : X W) (alt : Ext1Vanishes C W D ∨ (ExtClosed C X ∧ IsRightMinimal f)) :
    Ext1Vanishes C W K := by
  intro E u v hu
  obtain ⟨P,j,q,a,hj,ha,hq,hp⟩ := C.pushout_ses i hu
  obtain ⟨p,hpj,hpa⟩ := hp f (C.ses_comp_zero hi)
  have ex : ∃ r, C.comp r j = C.id D ∧ C.comp f r = p := by
    rcases alt with hd | ⟨hc,hm⟩
    · obtain ⟨r,hr⟩ := hd hj
      obtain ⟨s,_,hs⟩ := C.ses_retract_to_split hj r hr
      obtain ⟨t,ht⟩ := hf.2 (C.comp p s) hw
      refine ⟨C.add r (C.comp t q), ?_, ?_⟩
      · rw [C.add_comp, hr, C.comp_assoc, C.ses_comp_zero hj, C.comp_zero,
          C.add_comm, C.zero_add]
      · rw [C.comp_add, ← C.comp_assoc f t, ht, ← hpj, C.comp_assoc,
          C.comp_assoc, ← C.comp_add, hs, C.comp_id]
    · obtain ⟨t,ht⟩ := hf.2 p (hc hj hf.1 hw)
      have e : C.comp f (C.comp t j) = f := by rw [← C.comp_assoc, ht, hpj]
      obtain ⟨b,hb,hb'⟩ := hm _ e
      have eb : C.comp f b = f := by
        calc
          _ = C.comp (C.comp f (C.comp t j)) b := by rw [e]
          _ = f := by rw [C.comp_assoc, hb', C.comp_id]
      exact ⟨C.comp b t, by rw [C.comp_assoc, hb], by rw [← C.comp_assoc, eb, ht]⟩
  obtain ⟨r,hr,fr⟩ := ex
  obtain ⟨z,hz⟩ := C.ses_ker_univ hi (C.comp r a) (by rw [← C.comp_assoc, fr, hpa])
  exact ⟨z, C.ses_mono hi _ _ (by
    rw [← C.comp_assoc, hz, C.comp_assoc, ha, ← C.comp_assoc, hr, C.id_comp, C.comp_id])⟩

lemma reduce (C : AbCat) (M B T N : C.Obj) (f : C.Hom (C.biproduct B T) N)
    (hf : IsRightApprox C (InAdd C M) f) (h : C.comp f (C.inr B T) = C.zero T N) :
    IsRightApprox C (InAdd C M) (C.comp f (C.inl B T)) ∧
    (IsRightMinimal f → IsIso (C.zero T C.zeroObj)) := by
  have e : C.comp f (C.comp (C.inl B T) (C.fst B T)) = f := by
    have a := congrArg (C.comp f) (C.biproduct_id B T)
    rw [C.comp_add, ← C.comp_assoc f (C.inr B T), h, C.zero_comp,
      C.add_comm, C.zero_add, C.comp_id] at a
    exact a
  constructor
  · refine ⟨retract hf.1 _ _ (C.fst_inl B T), ?_⟩
    intro W g hw
    obtain ⟨t,ht⟩ := hf.2 g hw
    exact ⟨C.comp (C.fst B T) t, by rw [← C.comp_assoc, C.comp_assoc f, e, ht]⟩
  · intro hm
    obtain ⟨b,hb,_⟩ := hm _ e
    have z := congrArg (fun x => C.comp x (C.inr B T)) hb
    rw [C.comp_assoc, C.comp_assoc, C.fst_inr, C.comp_zero, C.comp_zero, C.id_comp] at z
    exact ⟨C.zero _ _, by rw [C.zero_comp, ← C.snd_inr B T, ← z, C.comp_zero],
      by rw [C.zero_comp]; exact (C.to_zeroObj_unique _).symm⟩

open AddMonoidHom
section Groups
variable {A B E L T : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
  [AddCommGroup L] [AddCommGroup T]

def Seq (u : A →+ E) (v : E →+ B) :=
  Function.Injective u ∧ Function.Surjective v ∧ ∀ x, v x = 0 ↔ ∃ y, u y = x

variable {u : A →+ E} {v : E →+ B}

lemma liftKer (h : Seq u v) (g : T →+ E) (hg : v.comp g = 0) :
    ∃ t : T →+ A, u.comp t = g := by
  choose t ht using fun x => (h.2.2 (g x)).mp (DFunLike.congr_fun hg x)
  exact ⟨{ toFun := t
           map_zero' := h.1 (by rw [ht, map_zero, map_zero])
           map_add' := fun x y => h.1 (by rw [ht, map_add, map_add, ht, ht]) },
    AddMonoidHom.ext ht⟩

lemma sectionOf (h : Seq u v) (r : E →+ A) (hr : r.comp u = AddMonoidHom.id A) :
    ∃ s : B →+ E, v.comp s = AddMonoidHom.id B ∧
      u.comp r + s.comp v = AddMonoidHom.id E := by
  have vu (x) : v (u x) = 0 := (h.2.2 _).mpr ⟨x,rfl⟩
  have ru (x) : r (u x) = x := DFunLike.congr_fun hr x
  have inj (x y) (a : v x = v y) (b : r x = r y) : x = y := by
    obtain ⟨z,hz⟩ := (h.2.2 (x-y)).mp (by rw [map_sub,a,sub_self])
    have e : z = 0 := by rw [← ru z, hz, map_sub, b, sub_self]
    rw [e,map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  have ex (b : B) : ∃ x, v x = b ∧ r x = 0 := by
    obtain ⟨x,rfl⟩ := h.2.1 b
    exact ⟨x - u (r x), by rw [map_sub,vu,sub_zero], by rw [map_sub,ru,sub_self]⟩
  choose s vs rs using ex
  refine ⟨{ toFun := s
            map_zero' := inj _ _ (by rw [vs,map_zero]) (by rw [rs,map_zero])
            map_add' := fun x y => inj _ _ (by rw [vs,map_add,vs,vs])
              (by rw [rs,map_add,rs,rs,add_zero]) }, AddMonoidHom.ext vs, ?_⟩
  apply AddMonoidHom.ext
  intro x
  change u (r x) + s (v x) = x
  exact inj _ _ (by rw [map_add,vu,vs,zero_add]) (by rw [map_add,ru,rs,add_zero])

lemma push (g : A →+ L) (h : Seq u v) :
    ∃ (P : Type) (_inst : AddCommGroup P), ∃ (j : L →+ P) (q : P →+ B) (a : E →+ P),
      Seq j q ∧ a.comp u = j.comp g ∧ q.comp a = v ∧
      ∀ {T : Type} [AddCommGroup T] (f : L →+ T), f.comp g = 0 →
        ∃ p : P →+ T, p.comp j = f ∧ p.comp a = 0 := by
  let R := (u.prod (-g)).range
  let m := QuotientAddGroup.mk' R
  let j := m.comp ((0 : L →+ E).prod (AddMonoidHom.id L))
  let a := m.comp ((AddMonoidHom.id E).prod (0 : E →+ L))
  have rel (x : E × L) : m x = 0 ↔ ∃ y, (u y, -g y) = x :=
    QuotientAddGroup.eq_zero_iff x
  have lift {T : Type} [AddCommGroup T] (F : E × L →+ T) (hf : ∀ y, F (u y, -g y) = 0) :
      ∃ p : (E × L) ⧸ R →+ T, ∀ x, p (m x) = F x := by
    have le : R ≤ F.ker := by
      rintro _ ⟨y,rfl⟩
      exact hf y
    exact ⟨QuotientAddGroup.lift R F le, fun _ => rfl⟩
  have vu (x) : v (u x) = 0 := (h.2.2 _).mpr ⟨x,rfl⟩
  obtain ⟨q,hq⟩ := lift (T := B) (v.comp (AddMonoidHom.fst E L)) vu
  have qm (x : E) (l : L) : q (m (x,l)) = v x := hq _
  refine ⟨(E × L) ⧸ R, inferInstance, j,q,a, ⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro x y e
    have z : m (0,x-y) = 0 := show j (x-y) = 0 by rw [map_sub,e,sub_self]
    obtain ⟨t,ht⟩ := (rel _).mp z
    obtain ⟨h1,h2⟩ := Prod.mk.inj ht
    have t0 := h.1 (h1.trans (map_zero u).symm)
    rw [t0,map_zero,neg_zero] at h2
    exact sub_eq_zero.mp h2.symm
  · intro b
    obtain ⟨x,rfl⟩ := h.2.1 b
    exact ⟨m (x,0),qm _ _⟩
  · intro z
    obtain ⟨⟨x,l⟩,rfl⟩ := QuotientAddGroup.mk'_surjective R z
    change q (m (x,l)) = 0 ↔ _
    rw [qm,h.2.2]
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨l + g y, Eq.symm (sub_eq_zero.mp ?_)⟩
      change m (u y,l) - m (0,l + g y) = 0
      rw [← map_sub,rel]
      exact ⟨y, by simp⟩
    · rintro ⟨t,ht⟩
      have e : q (m (0,t)) = q (m (x,l)) := congrArg q ht
      rw [qm,qm,map_zero] at e
      exact (h.2.2 x).mp e.symm
  · apply AddMonoidHom.ext
    intro x
    change m (u x,0) = m (0,g x)
    rw [← sub_eq_zero, ← map_sub, rel]
    exact ⟨x, by simp⟩
  · exact AddMonoidHom.ext fun x => qm x 0
  · intro T' inst f hf
    obtain ⟨p,hp⟩ := lift (T := T') (f.comp (AddMonoidHom.snd E L)) (fun y => by
      change f (-g y) = 0
      rw [map_neg, show f (g y) = 0 from DFunLike.congr_fun hf y, neg_zero])
    exact ⟨p, AddMonoidHom.ext fun x => hp (0,x),
      AddMonoidHom.ext fun x => (hp (x,0)).trans (map_zero f)⟩
end Groups

structure GroupObj where
  carrier : Type
  str : AddCommGroup carrier

instance (X : GroupObj) : AddCommGroup X.carrier := X.str

def obj (X : Type) [AddCommGroup X] : GroupObj := ⟨X,inferInstance⟩

def groups : AbCat where
  Obj := GroupObj
  Hom X Y := X.carrier →+ Y.carrier
  id X := AddMonoidHom.id _
  comp := AddMonoidHom.comp
  zero _ _ := 0
  add := (· + ·)
  neg := (- ·)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  comp_zero f := AddMonoidHom.ext fun _ => map_zero f
  zero_comp _ := rfl
  comp_add h f g := AddMonoidHom.ext fun x => map_add h (f x) (g x)
  add_comp _ _ _ := rfl
  zeroObj := obj (ZMod 1)
  to_zeroObj_unique f := AddMonoidHom.ext fun _ => Subsingleton.elim (α := ZMod 1) _ _
  from_zeroObj_unique f := AddMonoidHom.ext fun x => by
    rw [show x = 0 from Subsingleton.elim (α := ZMod 1) _ _, map_zero]; rfl
  biproduct X Y := obj (X.carrier × Y.carrier)
  inl X Y := (AddMonoidHom.id _).prod 0
  inr X Y := (0 : Y.carrier →+ X.carrier).prod (AddMonoidHom.id _)
  fst X Y := AddMonoidHom.fst _ _
  snd X Y := AddMonoidHom.snd _ _
  fst_inl _ _ := rfl
  snd_inr _ _ := rfl
  fst_inr _ _ := rfl
  snd_inl _ _ := rfl
  biproduct_id X Y := by
    apply AddMonoidHom.ext
    intro x
    change (x.1, (0 : Y.carrier)) + ((0 : X.carrier), x.2) = x
    simp
    rfl
  IsSES := Seq
  ses_mono h _ a b e := AddMonoidHom.ext fun x => h.1 (DFunLike.congr_fun e x)
  ses_epi h _ a b e := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨y,rfl⟩ := h.2.1 x
    exact DFunLike.congr_fun e y
  ses_comp_zero h := AddMonoidHom.ext fun x => (h.2.2 _).mpr ⟨x,rfl⟩
  ses_ker_univ h _ g e := liftKer h g e
  pushout_ses g h := by
    obtain ⟨P,inst,j,q,a,hj,ha,hq,hp⟩ := push g h
    exact ⟨⟨P,inst⟩,j,q,a,hj,ha,hq,fun {_} f e => hp f e⟩
  ses_retract_to_split h r hr := sectionOf h r hr

def Z := obj ℤ
def S := obj (ZMod 2)

lemma freeLift {E B : Type} [AddCommGroup E] [AddCommGroup B] (v : E →+ B)
    (hv : Function.Surjective v) (g : ℤ →+ B) : ∃ t : ℤ →+ E, v.comp t = g := by
  obtain ⟨x,hx⟩ := hv (g 1)
  refine ⟨{ toFun := fun n => n • x
            map_zero' := zero_smul _ _
            map_add' := fun a b => add_smul a b x }, ?_⟩
  apply AddMonoidHom.ext
  intro n
  change v (n • x) = g n
  rw [map_zsmul,hx,← map_zsmul,smul_eq_mul,mul_one]

lemma freeVan (K : GroupObj) : Ext1Vanishes groups Z K := by
  intro E u v h
  change GroupObj at E
  change K.carrier →+ E.carrier at u
  change E.carrier →+ ℤ at v
  change Seq u v at h
  obtain ⟨s,hs⟩ := freeLift v h.2.1 (AddMonoidHom.id ℤ)
  obtain ⟨r,hr⟩ := liftKer h (AddMonoidHom.id _ - s.comp v) (by
    apply AddMonoidHom.ext
    intro x
    change v (x - s (v x)) = 0
    rw [map_sub,show v (s (v x)) = v x from DFunLike.congr_fun hs _,sub_self])
  refine ⟨r, ?_⟩
  change r.comp u = AddMonoidHom.id _
  apply AddMonoidHom.ext
  intro x
  apply h.1
  change u (r (u x)) = u x
  have e : u (r (u x)) = u x - s (v (u x)) := DFunLike.congr_fun hr _
  rw [e,(h.2.2 _).mpr ⟨x,rfl⟩,map_zero,sub_zero]

def twice : ℤ →+ ℤ := { toFun := fun n => 2 * n,
                         map_zero' := mul_zero _,
                         map_add' := mul_add 2 }

def modTwo : ℤ →+ ZMod 2 := (Int.castRingHom _).toAddMonoidHom

lemma seqTwo : Seq twice modTwo := by
  refine ⟨fun x y e => ?_, ZMod.intCast_surjective, fun x => ?_⟩
  · change 2*x = 2*y at e
    omega
  · change (x : ZMod 2) = 0 ↔ ∃ y : ℤ, 2*y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact exists_congr fun y => eq_comm

lemma nonRigid : ¬ Ext1Vanishes groups S S := by
  intro h
  have hs : groups.IsSES (K := Z) (E := Z) (N := S) twice modTwo := seqTwo
  obtain ⟨t,ht⟩ := extend hs (show groups.Hom Z S from modTwo) h
  change ℤ →+ ZMod 2 at t
  change t.comp twice = modTwo at ht
  have e : t (1+1) = 1 := by
    rw [show (1:ℤ)+1 = twice 1 by rfl]
    exact (DFunLike.congr_fun ht 1).trans (map_one (Int.castRingHom (ZMod 2)))
  rw [map_add] at e
  exact (by decide : ∀ x : ZMod 2, x+x ≠ 1) _ e

def F : ℤ × ℤ →+ ZMod 2 := modTwo.comp (AddMonoidHom.fst _ _)
def I : ℤ × ℤ →+ ℤ × ℤ := (twice.comp (AddMonoidHom.fst _ _)).prod (AddMonoidHom.snd _ _)

lemma seqF : Seq I F := by
  constructor
  · intro x y e
    exact Prod.ext (seqTwo.1 (congrArg Prod.fst e)) (show (I x).2 = (I y).2 from congrArg Prod.snd e)
  constructor
  · intro b
    obtain ⟨x,hx⟩ := seqTwo.2.1 b
    exact ⟨(x,0),hx⟩
  · intro x
    change modTwo x.1 = 0 ↔ _
    rw [seqTwo.2.2]
    exact ⟨fun ⟨y,e⟩ => ⟨(y,x.2),Prod.ext e rfl⟩,
      fun ⟨y,e⟩ => ⟨y.1, congrArg Prod.fst e⟩⟩

lemma inDouble : InAdd groups Z (groups.biproduct Z Z) := by
  let s : ℤ × ℤ →+ ℤ × ℤ × ZMod 1 :=
    (AddMonoidHom.fst _ _).prod ((AddMonoidHom.snd _ _).prod 0)
  let r : ℤ × ℤ × ZMod 1 →+ ℤ × ℤ :=
    (AddMonoidHom.fst _ _).prod ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
  exact ⟨2,s,r,rfl⟩

lemma cover : IsRightApprox groups (InAdd groups Z)
    (M₁ := groups.biproduct Z Z) (N := S) F := by
  apply approx _ inDouble
  intro g
  exact freeLift F seqF.2.1 g

lemma notMin : ¬ IsRightMinimal (C := groups) (M₁ := groups.biproduct Z Z) (N := S) F := by
  intro hm
  have e : groups.comp (X := Z) (Y := groups.biproduct Z Z) (Z := S) F
      (groups.inr Z Z) = groups.zero Z S := by
    change F.comp _ = 0
    exact AddMonoidHom.ext fun _ => map_zero modTwo
  obtain ⟨b,hb,_⟩ := (reduce groups Z Z Z S F cover e).2 hm
  have hb := (groups.comp_zero (X := Z) b).symm.trans hb
  change (0 : ℤ →+ ℤ) = AddMonoidHom.id ℤ at hb
  exact zero_ne_one (DFunLike.congr_fun hb 1 : (0 : ℤ) = 1)

end Approx
open Approx

theorem OMA.solution : type_of% @OMA.S_mo_224687.main := by
  refine ⟨?_, ?_, rigid, ?_, ?_, reduce, ?_⟩
  · intro C M N d φ h
    apply approx
    · exact ⟨d,C.id _,C.id _,C.id_comp _⟩
    · intro g
      obtain ⟨c,rfl⟩ := h g
      exact Approx.eval φ c
  · intro C M D N f gen hf W a b e
    obtain ⟨X,p,hx,hp⟩ := gen N
    obtain ⟨t,rfl⟩ := hf.2 p hx
    apply hp
    rw [← C.comp_assoc,e,C.comp_assoc]
  · intro C M K D N i f h hi hf
    exact kernel hi _ hf (selfAdd C M) (.inl (rigid C M D h hf.1))
  · intro C X K D N i f hc hi hf hm W hw
    exact kernel hi X hf hw (.inr ⟨hc,hm⟩)
  · have h : groups.IsSES (K := groups.biproduct Z Z) (E := groups.biproduct Z Z)
        (N := S) I F := seqF
    refine ⟨groups,Z,S,groups.biproduct Z Z,I,F,S,groups.id S,groups.zero S groups.zeroObj,
      freeVan _,h,cover,notMin,?_,freeVan _,nonRigid,?_,?_,nonRigid⟩
    · intro W a b e
      exact groups.ses_epi h a b e
    · change Seq (AddMonoidHom.id (ZMod 2)) (0 : ZMod 2 →+ ZMod 1)
      exact ⟨Function.injective_id, fun x => ⟨0,Subsingleton.elim _ _⟩,
        fun x => ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩⟩
    · refine ⟨selfAdd groups S, ?_⟩
      intro W g _
      exact ⟨groups.zero _ _, (groups.zero_comp (Z := groups.zeroObj) (groups.zero W S)).trans (groups.to_zeroObj_unique g).symm⟩
