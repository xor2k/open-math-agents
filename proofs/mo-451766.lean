import OMAStatements.S_mo_451766
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_451766
namespace Work
noncomputable section


instance (G : AbGrp) : Zero G.Carrier := ⟨G.zero⟩
instance (G : AbGrp) : Add G.Carrier := ⟨G.add⟩
instance (G : AbGrp) : Neg G.Carrier := ⟨G.neg⟩
instance (G : AbGrp) : AddCommGroup G.Carrier where
  add := G.add
  zero := G.zero
  neg := G.neg
  add_assoc := G.add_assoc
  zero_add := G.zero_add
  add_zero a := (G.add_comm _ _).trans (G.zero_add a)
  add_comm := G.add_comm
  neg_add_cancel := G.add_left_neg
  nsmul := nsmulRec
  zsmul := zsmulRec

def box (V : Type) [AddCommGroup V] : AbGrp :=
  ⟨V, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, neg_add_cancel⟩

section
variable {G H K : AbGrp}

def ah (f : AbHom G H) : G.Carrier →+ H.Carrier :=
  AddMonoidHom.mk' f.toFun f.map_add

def pack (f : G.Carrier →+ H.Carrier) : AbHom G H := ⟨f, map_add f⟩

lemma hext {f g : AbHom G H} (e : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext e

lemma ev {f g : AbHom G H} (e : f = g) (x : G.Carrier) : f.toFun x = g.toFun x :=
  congrArg (fun h => h.toFun x) e

lemma descend (p : AbHom G H) (u : AbHom G K) (hp : Function.Surjective p.toFun)
    (hu : ∀ x, p.toFun x = H.zero → u.toFun x = K.zero) :
    ∃ v : AbHom H K, ∀ x, v.toFun (p.toFun x) = u.toFun x := by
  choose s hs using fun y => hp y
  have E (x) : u.toFun (s (p.toFun x)) = u.toFun x := by
    apply sub_eq_zero.mp
    change ah u _ - ah u _ = 0
    rw [← map_sub]
    apply hu
    change ah p _ = 0
    rw [map_sub]
    exact sub_eq_zero.mpr (hs _)
  refine ⟨⟨fun y => u.toFun (s y), ?_⟩, E⟩
  intro a b
  obtain ⟨x, rfl⟩ := hp a
  obtain ⟨y, rfl⟩ := hp b
  rw [← p.map_add, E, E, E, u.map_add]

lemma splitiff {f : AbHom G H} {g : AbHom H K} (ex : IsExactAt f g) :
    IsWeakCokernel f g ↔ ImageSplits g := by
  let p : AbHom H (imageSubgroup g) :=
    ⟨fun x => ⟨g.toFun x, x, rfl⟩, fun x y => Subtype.ext (g.map_add x y)⟩
  have z (x) := (ex (f.toFun x)).2 ⟨x,rfl⟩
  constructor
  · intro w
    obtain ⟨v,hv⟩ := w.2 _ p (hext fun x => Subtype.ext (z x))
    refine ⟨v, hext ?_⟩
    rintro ⟨_,x,rfl⟩
    exact ev hv x
  · rintro ⟨r,hr⟩
    refine ⟨hext z, fun T u hu => ?_⟩
    have sur : Function.Surjective p.toFun := by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩
    obtain ⟨v,hv⟩ := descend p u sur (by
      intro x hx
      obtain ⟨a,rfl⟩ := (ex x).1 (congrArg (imageIncl g).toFun hx)
      exact ev hu a)
    exact ⟨v.comp r, hext fun x => (congrArg v.toFun (ev hr (p.toFun x))).trans (hv x)⟩

lemma split2 (g : AbHom H K) (h : ∀ x : K.Carrier, x + x = 0) : ImageSplits g := by
  let _ := AddCommMonoid.zmodModule (n := 2) (M := K.Carrier) (by simpa only [two_smul] using h)
  let _ := AddCommMonoid.zmodModule (n := 2) (M := (imageSubgroup g).Carrier)
    (fun x => by rw [two_smul]; exact Subtype.ext (h x.val))
  let L := (ah (imageIncl g)).toZModLinearMap 2
  have inj : Function.Injective L := fun _ _ e => Subtype.ext e
  have hh : LinearMap.ker L = ⊥ := by rw [LinearMap.ker_eq_bot]; exact inj
  obtain ⟨r,hr⟩ := L.exists_leftInverse_of_injective hh
  exact ⟨pack r.toAddMonoidHom, hext fun x => DFunLike.congr_fun hr x⟩
end

abbrev CC := OMA.S_mo_451766.ChainComplex
abbrev M := OMA.S_mo_451766.ChainMap
abbrev V (A : CC) (i : ℤ) := (A.grp i).Carrier
abbrev d (A : CC) (i : ℤ) := ah (A.d i)
abbrev F {A B : CC} (f : M A B) (i : ℤ) := ah (f.fn i)

variable {A B C X : CC}
abbrev S (A B : CC) := ∀ n : ℤ, V A (n-1) →+ V B n
abbrev R (A B : CC) := ∀ n : ℤ, AbHom (A.grp n) (B.grp (n+1))

def tr (B : CC) {i j : ℤ} (e : i = j) : V B i →+ V B j := by
  subst j
  exact AddMonoidHom.id _

def low (s : R A B) : S A B := fun n =>
  (tr B (Int.sub_add_cancel n 1)).comp (ah (s (n-1)))

lemma dc {i j : ℤ} (e : i = j) (p : i-1 = j-1) (y : V B i) :
    (p ▸ (B.d i).toFun y : V B (j-1)) = d B j (tr B e y) := by
  subst j
  rfl

lemma low_sur (s : S A B) : ∃ t : R A B, low t = s := by
  refine ⟨fun i => pack ((s (i+1)).comp (tr A (Int.add_sub_cancel i 1).symm)), ?_⟩
  funext n
  have E (k : ℤ) (e : k = n) (p : n-1 = k-1) :
      (tr B e).comp ((s k).comp (tr A p)) = s n := by subst k; rfl
  exact E _ (Int.sub_add_cancel n 1) _

def Rel (f g : M A B) : Prop :=
  ∃ s : S A B, ∀ n x, F f (n-1) x - F g (n-1) x =
    d B n (s n x) + s (n-1) (d A (n-1) x)

lemma tc {i j : ℤ} (e : i = j) (y : V B i) :
    (e ▸ y : V B j) = tr B e y := by subst j; rfl

lemma predAll {P : ℤ → Prop} (h : ∀ n, P (n-1)) (i : ℤ) : P i := by
  simpa using h (i+1)

lemma rel (f g : M A B) : ChainHomotopy f g ↔ Rel f g := by
  have E (s : R A B) (n : ℤ) (x : V A (n-1)) :
      ((Int.add_sub_cancel (n-1) 1) ▸
        (B.d (n-1+1)).toFun ((s (n-1)).toFun x) : V B (n-1)) =
        d B n (low s n x) :=
    dc (B := B) (Int.sub_add_cancel n 1) (Int.add_sub_cancel (n-1) 1) _
  constructor
  · rintro ⟨s,h⟩
    refine ⟨low s, fun n x => ?_⟩
    have H := h (n-1) x
    rw [E, tc (B := B) (Int.sub_add_cancel (n-1) 1)] at H
    exact H
  · rintro ⟨s,h⟩
    obtain ⟨t,rfl⟩ := low_sur s
    refine ⟨t, ?_⟩
    apply predAll
    intro n x
    rw [E, tc (B := B) (Int.sub_add_cancel (n-1) 1)]
    exact h n x

lemma comm (f : M A B) (n x) : d B n (F f n x) = F f (n-1) (d A n x) := f.comm n x

lemma reflR (f : M A B) : Rel f f :=
  ⟨0, by intros; simp⟩

lemma symR {f g : M A B} : Rel f g → Rel g f := by
  rintro ⟨s,h⟩
  refine ⟨-s, fun n x => ?_⟩
  simp only [Pi.neg_apply, AddMonoidHom.neg_apply, map_neg, ← neg_add, ← h, neg_sub]

lemma transR {f g l : M A B} : Rel f g → Rel g l → Rel f l := by
  rintro ⟨s,h⟩ ⟨t,k⟩
  refine ⟨s+t, fun n x => ?_⟩
  rw [← sub_add_sub_cancel _ (F g (n-1) x), h, k]
  simp only [Pi.add_apply, AddMonoidHom.add_apply, map_add]
  abel

abbrev q (f : M A B) : ChainHoHom A B := Quot.mk _ f

lemma qe {f g : M A B} : q f = q g ↔ Rel f g := by
  refine ⟨fun h => ?_, fun h => Quot.sound ((rel _ _).2 h)⟩
  let P : ChainHoHom A B → Prop := Quot.lift (Rel f) (by
    intro a b e
    have r := (rel _ _).1 e
    exact propext ⟨fun h => transR h r, fun h => transR h (symR r)⟩)
  exact (show P (q g) from h ▸ (show P (q f) from reflR f))

def mul (g : ChainHoHom B C) (f : ChainHoHom A B) : ChainHoHom A C :=
  Quot.liftOn₂ g f (fun b a => q (b.comp a)) (by
    intro b a a' ea
    obtain ⟨t,k⟩ := (rel _ _).1 ea
    refine qe.mpr ⟨fun n => (F b n).comp (t n), fun n x => ?_⟩
    simp only [AddMonoidHom.comp_apply, comm]
    exact (map_sub (F b _) _ _).symm.trans
      ((congrArg (F b _) (k n x)).trans (map_add _ _ _))) (by
    intro b b' a eb
    obtain ⟨s,h⟩ := (rel _ _).1 eb
    refine qe.mpr ⟨fun n => (s n).comp (F a (n-1)), fun n x => ?_⟩
    have H := h n (F a (n-1) x)
    rw [comm] at H
    exact H)

lemma mext {f g : M A B} (h : ∀ i x, F f i x = F g i x) : f = g := by
  cases f
  cases g
  congr
  exact funext fun i => hext (h i)

def seq (f : ChainHoHom A X) (g : ChainHoHom X B) : Prop :=
  ∃ (a : M A X) (e : B = mappingCone a), f = q a ∧ e ▸ g = q (mappingConeIncl a)

lemma coneW (a : M A X) :
    mul (q (mappingConeIncl a)) (q a) = q (ChainMap.zero A (mappingCone a)) ∧
    ∀ T (u : ChainHoHom X T), mul u (q a) = q (ChainMap.zero A T) →
      ∃ v : ChainHoHom (mappingCone a) T, mul v (q (mappingConeIncl a)) = u := by
  constructor
  · apply (qe (f := (mappingConeIncl a).comp a)).mpr
    refine ⟨fun n => AddMonoidHom.mk' (fun x => (0,x)) (fun _ _ =>
      Prod.ext (zero_add _).symm rfl), fun n x => ?_⟩
    rw [show F (ChainMap.zero A (mappingCone a)) (n-1) x = 0 from rfl, sub_zero]
    apply Prod.ext
    · change F a (n-1) x = d X n 0 + F a (n-1) x + 0
      simp
    · change (0 : V A (n-1-1)) = -d A (n-1) x + d A (n-1) x
      simp
  · intro T u
    induction u using Quot.ind with
    | _ b =>
      intro e
      obtain ⟨s,h⟩ := (qe (f := b.comp a)).mp e
      let v : M (mappingCone a) T := {
        fn := fun n => ⟨fun p => F b n p.1 + s n p.2, by
          intro p r
          change F b n (p.1 + r.1) + s n (p.2 + r.2) = _ + (_ : V T n)
          rw [map_add, map_add, add_add_add_comm]⟩
        comm := by
          intro n p
          have E : F b (n-1) (F a (n-1) p.2) - 0 =
            d T n (s n p.2) + s (n-1) (d A (n-1) p.2) := h n p.2
          rw [sub_zero] at E
          change d T n (F b n p.1 + s n p.2) =
            F b (n-1) (d X n p.1 + F a (n-1) p.2) + s (n-1) (-d A (n-1) p.2)
          rw [map_add, comm, map_add, E, map_neg]
          abel }
      refine ⟨q v, congrArg q (mext (f := v.comp (mappingConeIncl a)) ?_)⟩
      intro i x
      change F b i x + s i 0 = F b i x
      simp

def cat : CofiberCategory CC ChainHoHom where
  id A := q (ChainMap.id A)
  comp := mul
  id_comp f := by induction f using Quot.ind; rfl
  comp_id f := by induction f using Quot.ind; rfl
  comp_assoc h g f := by
    induction h using Quot.ind
    induction g using Quot.ind
    induction f using Quot.ind
    rfl
  zeroMor A B := q (ChainMap.zero A B)
  comp_zero f := by induction f using Quot.ind; rfl
  zero_comp := by
    intro A B C g
    induction g using Quot.ind with
    | _ b => exact congrArg q (mext (f := b.comp (ChainMap.zero A B)) (fun i _ => map_zero (F b i)))
  CofiberSeq := seq
  cofiber_is_weak_cokernel := by
    rintro A X B f g ⟨a,rfl,rfl,e⟩
    change g = _ at e
    subst g
    exact coneW a
  HasCoprod ι L Y j := ∀ T (u : ∀ i, ChainHoHom (L i) T),
    ∃ h : ChainHoHom Y T, (∀ i, mul h (j i) = u i) ∧
    ∀ h', (∀ i, mul h' (j i) = u i) → h' = h

abbrev D (A : CC) : V A 1 →+ V A 0 := d A 1
variable (k : ℕ)

def Z (A : CC) : AddSubgroup (V A 0) where
  carrier := {x | d A 0 x = 0 ∧ k • x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    exact ⟨by rw [map_add,ha,hb,add_zero], by rw [smul_add,ea,eb,add_zero]⟩
  neg_mem' := by
    rintro a ⟨ha,ea⟩
    exact ⟨by rw [map_neg,ha,neg_zero], by rw [smul_neg,ea,neg_zero]⟩

def bd (A : CC) : AddSubgroup (Z k A) where
  carrier := {x | ∃ y : V A 1, k • y = 0 ∧ d A 1 y = x.val}
  zero_mem' := ⟨0, smul_zero _, map_zero _⟩
  add_mem' := by
    rintro a b ⟨y,e,h⟩ ⟨z,l,m⟩
    exact ⟨y+z, by rw [smul_add,e,l,add_zero], by rw [map_add,h,m]; rfl⟩
  neg_mem' := by
    rintro a ⟨y,e,h⟩
    exact ⟨-y, by rw [smul_neg,e,neg_zero], by rw [map_neg,h]; rfl⟩

def H (A : CC) := box ((Z k A) ⧸ bd k A)
def cl (A : CC) : Z k A →+ (H k A).Carrier := QuotientAddGroup.mk' _
lemma onto (A : CC) : Function.Surjective (cl k A) := QuotientAddGroup.mk'_surjective _
lemma cz (x : Z k A) : cl k A x = 0 ↔ ∃ y : V A 1, k • y = 0 ∧ d A 1 y = x.val :=
  QuotientAddGroup.eq_zero_iff _

def zm (f : M A B) : Z k A →+ Z k B :=
  AddMonoidHom.mk' (fun x => ⟨F f 0 x, by
    exact ⟨by rw [comm,x.property.1,map_zero],
      by rw [← map_nsmul,x.property.2,map_zero]⟩⟩)
    (fun x y => Subtype.ext (map_add (F f 0) x.val y.val))

def hm (f : M A B) : AbHom (H k A) (H k B) :=
  pack (QuotientAddGroup.map (bd k A) (bd k B) (zm k f) (by
    rintro x ⟨y,e,h⟩
    refine ⟨F f 1 y, by rw [← map_nsmul,e,map_zero], ?_⟩
    rw [comm,h]
    rfl))

lemma hc (f : M A B) (x : Z k A) :
    (hm k f).toFun (cl k A x) = cl k B (zm k f x) := rfl

lemma he {G : AbGrp} {u v : AbHom (H k A) G}
    (h : ∀ x, u.toFun (cl k A x) = v.toFun (cl k A x)) : u = v := by
  apply hext
  intro y
  obtain ⟨x,rfl⟩ := onto k A y
  exact h x

def act (f : ChainHoHom A B) : AbHom (H k A) (H k B) :=
  Quot.liftOn f (hm k) (by
    intro a b e
    obtain ⟨s,h⟩ := (rel _ _).mp e
    apply he
    intro x
    rw [hc,hc,← sub_eq_zero,← map_sub,cz]
    refine ⟨s 1 x.val, by rw [← map_nsmul,x.property.2,map_zero], ?_⟩
    have E : F a 0 x.val - F b 0 x.val = D B (s 1 x.val) + s 0 (d A 0 x.val) := h 1 _
    rw [x.property.1,map_zero,add_zero] at E
    exact E.symm)

lemma aid (A : CC) : act k (cat.id A) = AbHom.id _ := he k fun _ => rfl
lemma acomp (g : ChainHoHom B C) (f : ChainHoHom A B) :
    act k (mul g f) = (act k g).comp (act k f) := by
  induction g using Quot.ind
  induction f using Quot.ind
  exact he k fun _ => rfl

lemma az (A B : CC) : act k (cat.zeroMor A B) = AbHom.zero _ _ :=
  he k fun _ => map_zero (cl k B)

lemma exactH (f : ChainHoHom A X) (g : ChainHoHom X B) (e : cat.CofiberSeq f g) :
    IsExactAt (act k f) (act k g) := by
  intro y
  constructor
  · rcases e with ⟨a,rfl,rfl,E⟩
    change g = _ at E
    subst g
    obtain ⟨x,rfl⟩ := onto k X y
    change cl k _ (zm k (mappingConeIncl a) x) = 0 → _
    rw [cz]
    rintro ⟨⟨u,v⟩,h,w⟩
    have sm (i : ℕ) : i • (show V (mappingCone a) 1 from (u,v)) =
        (i • u, i • v) := by
      induction i with
      | zero => rw [zero_smul,zero_smul,zero_smul]; rfl
      | succ i ih => rw [succ_nsmul,ih,succ_nsmul,succ_nsmul]; rfl
    rw [sm] at h
    have l : D X u + F a 0 v = x.val := congrArg Prod.fst w
    have m : -d A 0 v = 0 := congrArg Prod.snd w
    let z : Z k A := ⟨v, neg_eq_zero.mp m, congrArg Prod.snd h⟩
    refine ⟨cl k A z, ?_⟩
    change cl k X (zm k a z) = cl k X x
    rw [eq_comm,← sub_eq_zero,← map_sub,cz]
    exact ⟨u,congrArg Prod.fst h,eq_sub_of_add_eq l⟩
  · rintro ⟨x,rfl⟩
    have E : mul g f = cat.zeroMor A B := (cat.cofiber_is_weak_cokernel e).1
    exact ev ((acomp k g f).symm.trans (by rw [E,az])) x

open scoped Classical
variable {I : Type}
section
variable (G : I → AbGrp)

def DS := box (DirectSum I fun i => (G i).Carrier)
def inc (i : I) : (G i).Carrier →+ (DS G).Carrier := DirectSum.of (fun i => (G i).Carrier) i
def pr (i : I) : (DS G).Carrier →+ (G i).Carrier :=
  AddMonoidHom.mk' (fun x => (show DirectSum I _ from x) i) (fun _ _ => rfl)

lemma piEq (i : I) (x) : pr G i (inc G i x) = x := DirectSum.of_eq_same (β := fun i => (G i).Carrier) i x
lemma piNe {i j : I} (h : i ≠ j) (x) : pr G i (inc G j x) = 0 :=
  DirectSum.of_eq_of_ne (β := fun i => (G i).Carrier) j i x h

def total {T : AbGrp} (f : ∀ i, (G i).Carrier →+ T.Carrier) :
    (DS G).Carrier →+ T.Carrier := DirectSum.toAddMonoid f

lemma ti {T : AbGrp} (f : ∀ i, (G i).Carrier →+ T.Carrier) (i x) :
    total G f (inc G i x) = f i x := DirectSum.toAddMonoid_of f i x

lemma dext {T : AbGrp} (f g : (DS G).Carrier →+ T.Carrier)
    (h : ∀ i x, f (inc G i x) = g (inc G i x)) (x) : f x = g x := by
  refine DirectSum.induction_on (motive := fun y => f y = g y) x
    ((map_zero f).trans (map_zero g).symm) h ?_
  intro a b ha hb
  exact (map_add f a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add g a b).symm)

lemma pext {x y : (DS G).Carrier} (h : ∀ i, pr G i x = pr G i y) : x = y :=
  DirectSum.ext h

end

variable (L : I → CC)
abbrev gr (n : ℤ) := fun i => (L i).grp n

def delta (n : ℤ) := total (gr L n) (fun i => (inc (gr L (n-1)) i).comp (d (L i) n))

lemma di (n i x) : delta L n (inc (gr L n) i x) = inc (gr L (n-1)) i (d (L i) n x) :=
  ti _ _ _ _

lemma pd (n i x) : pr (gr L (n-1)) i (delta L n x) = d (L i) n (pr (gr L n) i x) := by
  apply dext (gr L n) ((pr _ i).comp (delta L n)) ((d (L i) n).comp (pr _ i)) _ x
  intro j y
  simp only [AddMonoidHom.comp_apply,di]
  by_cases h : i = j
  · subst j; rw [piEq,piEq]
  · rw [piNe _ h,piNe _ h,map_zero]

def sumC : CC where
  grp n := DS (gr L n)
  d n := pack (delta L n)
  d_sq n x := by
    apply pext
    intro i
    change pr _ i (delta L _ (delta L n x)) = pr (gr L (n-1-1)) i 0
    rw [pd,pd,map_zero]
    exact (L i).d_sq _ _

def ins (i : I) : M (L i) (sumC L) where
  fn n := pack (inc (gr L n) i)
  comm n x := di L n i x

def proj (i : I) : M (sumC L) (L i) where
  fn n := pack (pr (gr L n) i)
  comm n x := (pd L n i x).symm

lemma extend (u : ∀ i, ChainHoHom (L i) B) :
    ∃ b : ChainHoHom (sumC L) B, ∀ i, mul b (q (ins L i)) = u i := by
  choose a ha using (show ∀ i, ∃ f : M (L i) B, q f = u i from
    fun i => Quot.exists_rep (u i))
  let t (n : ℤ) := total (gr L n) (fun i => F (a i) n)
  let b : M (sumC L) B := {
    fn n := pack (t n)
    comm n x := by
      refine dext (gr L n) ((d B n).comp (t n)) ((t (n-1)).comp (delta L n)) ?_ x
      intro i y
      simp only [AddMonoidHom.comp_apply,t,di,ti,comm] }
  refine ⟨q b, fun i => (congrArg q (mext (f := b.comp (ins L i)) (g := a i) ?_)).trans (ha i)⟩
  exact fun n x => ti _ (fun j => F (a j) n) i x

lemma ind (G : I → AbGrp) (P : (DS G).Carrier → Prop) (z : P 0)
    (a : ∀ i x y, pr G i y = 0 → P y → P (inc G i x + y)) (x) : P x :=
  DirectSum.induction_on' (motive := P) x z (fun i b y e _ => a i b y e)

lemma gen (P : (H k (sumC L)).Carrier → Prop) (z : P 0)
    (a : ∀ x y, P x → P y → P (x+y))
    (h : ∀ i x, P ((act k (q (ins L i))).toFun x)) (x) : P x := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := onto k _ x
  revert hx
  refine ind (gr L 0) (fun y => ∀ e : y ∈ Z k (sumC L), P (cl k _ ⟨y,e⟩)) ?_ ?_ x
  · intro _
    change P (cl k _ 0)
    rwa [map_zero]
  intro i b y hy ih e
  let w : Z k (sumC L) := ⟨_,e⟩
  have E : pr (gr L 0) i (inc (gr L 0) i b + y) = b := by rw [map_add,hy,piEq,add_zero]
  have hb : b ∈ Z k (L i) := by
    rw [← E]
    exact (zm k (proj L i) w).property
  let u := zm k (ins L i) ⟨b,hb⟩
  have ey : y ∈ Z k (sumC L) := by
    have r : w.val - u.val = y := add_sub_cancel_left _ _
    rw [← r]
    exact (w-u).property
  have r : w = u + (⟨y,ey⟩ : Z k (sumC L)) := rfl
  change P (cl k _ w)
  rw [r,map_add]
  exact a _ _ (h i (cl k _ ⟨b,hb⟩)) (ih ey)

abbrev hs := fun i => H k (L i)

lemma cop {j : ∀ i, ChainHoHom (L i) B} (E : cat.HasCoprod I L B j) :
    IsAbCoproduct I (hs k L) (H k B) (fun i => act k (j i)) := by
  let p := total (hs k L) (fun i => ah (act k (j i)))
  have pi (i x) : p (inc (hs k L) i x) = (act k (j i)).toFun x := ti _ _ _ _
  obtain ⟨b,hb⟩ := extend L j
  obtain ⟨c,hc',_⟩ := E _ (fun i => q (ins L i))
  have bc : mul b c = cat.id B := by
    obtain ⟨t,_,ht⟩ := E B j
    refine (ht (mul b c) ?_).trans (ht (cat.id B) (fun i => cat.id_comp (j i))).symm
    intro i
    exact (cat.comp_assoc b c (j i)).trans ((congrArg (mul b) (hc' i)).trans (hb i))
  have sur : Function.Surjective p := by
    intro x
    have Hx : (act k b).toFun ((act k c).toFun x) = x :=
      ev ((acomp k b c).symm.trans ((congrArg (act k) bc).trans (aid k B))) x
    rw [← Hx]
    refine gen k L (fun y => ∃ a, p a = ah (act k b) y) ?_ ?_ ?_ _
    · exact ⟨0,by rw [map_zero,map_zero]⟩
    · rintro u v ⟨r,hr⟩ ⟨s,hs'⟩
      exact ⟨r+s,by rw [map_add,hr,hs',map_add]⟩
    · intro i y
      exact ⟨inc _ i y, (pi i y).trans (ev ((congrArg (act k) (hb i).symm).trans (acomp k b _)) y)⟩
  have ker (x) (hx : p x = 0) : x = 0 := by
    apply pext
    intro i
    let l := ah (act k (mul (q (proj L i)) c))
    have R : pr (hs k L) i x = l (p x) := by
      refine dext _ _ (l.comp p) ?_ x
      intro m y
      rw [AddMonoidHom.comp_apply,pi]
      have r : mul (mul (q (proj L i)) c) (j m) = q ((proj L i).comp (ins L m)) :=
        (cat.comp_assoc (q (proj L i)) c (j m)).trans (congrArg (mul (q (proj L i))) (hc' m))
      change _ = ((act k (mul (q (proj L i)) c)).comp (act k (j m))).toFun y
      rw [← acomp,r]
      by_cases e : i = m
      · subst m
        rw [piEq,show (proj L i).comp (ins L i) = ChainMap.id _ from
          mext fun n z => piEq (gr L n) i z]
        exact (ev (aid k _) y).symm
      · rw [piNe _ e,show (proj L i).comp (ins L m) = ChainMap.zero _ _ from
          mext fun n z => piNe (gr L n) e z]
        exact (ev (az k _ _) y).symm
    rw [R,hx,map_zero,map_zero]
  intro T u
  let t := total (hs k L) (fun i => ah (u i))
  obtain ⟨v,hv⟩ := descend (pack p) (pack t) sur (fun x hx => by
    rw [ker x hx]; exact map_zero t)
  refine ⟨v,fun i => hext fun x => ?_,fun w hw => ?_⟩
  · exact (congrArg v.toFun (pi i x).symm).trans
      ((hv _).trans (ti _ (fun i => ah (u i)) i x))
  apply hext
  intro x
  obtain ⟨y,rfl⟩ := sur x
  refine (dext _ ((ah w).comp p) t ?_ y).trans (hv y).symm
  intro i z
  rw [AddMonoidHom.comp_apply,pi]
  exact (ev (hw i) z).trans (ti _ (fun i => ah (u i)) i z).symm

def functorH : KainenHomologyFunctor cat where
  obj := H k
  map := act k
  map_id := aid k
  map_comp := acomp k
  map_zero := az k
  exact_on_cofiber := exactH k _ _
  preserves_coprod := cop k _

lemma two : IsF2Valued (functorH 2) := by
  intro Y x
  obtain ⟨z,rfl⟩ := onto 2 Y x
  change cl 2 Y z + cl 2 Y z = 0
  rw [← map_add,← two_smul ℕ,show (2 : ℕ) • z = 0 from Subtype.ext z.property.2,map_zero]

def flat (G : AbGrp) : CC where
  grp _ := G
  d _ := AbHom.zero _ _
  d_sq _ _ := rfl

lemma nontriv : ∃ Y, ∃ x : (H 2 Y).Carrier, x ≠ 0 := by
  let Y := flat (box (ZMod 2))
  let z : Z 2 Y := ⟨(1 : ZMod 2),rfl,by exact (by decide : (2 : ℕ) • (1 : ZMod 2) = 0)⟩
  refine ⟨Y,cl 2 Y z,fun h => ?_⟩
  obtain ⟨_,_,e⟩ := (cz 2 z).mp h
  exact zero_ne_one (α := ZMod 2) e

def U : CC where
  grp _ := box (ℤ × ℤ)
  d _ := ⟨fun p => (0,p.1+p.1),fun p r => Prod.ext (zero_add _).symm
    (add_add_add_comm p.1 r.1 p.1 r.1)⟩
  d_sq _ _ := rfl

def Y := flat (box ℤ)
def a : M U Y where
  fn _ := ⟨Prod.fst, fun _ _ => rfl⟩
  comm _ _ := rfl

def readZ : AbHom (H 0 Y) (box ℤ) :=
  pack (QuotientAddGroup.lift (bd 0 Y) (Z 0 Y).subtype (by
    rintro z ⟨y,_,e⟩
    exact e.symm))

lemma bad : ¬ IsWeakCokernel (hm 0 a) (hm 0 (mappingConeIncl a)) := by
  intro w
  obtain ⟨v,hv⟩ := w.2 _ readZ (by
    apply he
    intro x
    have e : x.val.1 + x.val.1 = (0 : ℤ) := congrArg Prod.snd x.property.1
    change x.val.1 = (0 : ℤ)
    omega)
  let z : Z 0 Y := ⟨(1 : ℤ),rfl,zero_smul _ _⟩
  let t : Z 0 (mappingCone a) := ⟨((0 : ℤ),((0 : ℤ),(1 : ℤ))),rfl,zero_smul _ _⟩
  have E : cl 0 _ (zm 0 (mappingConeIncl a) z) = cl 0 _ t + cl 0 _ t := by
    rw [← map_add,← sub_eq_zero,← map_sub,cz]
    exact ⟨((0 : ℤ),((1 : ℤ),(0 : ℤ))),zero_smul _ _,rfl⟩
  have e : ah v (cl 0 _ (zm 0 (mappingConeIncl a) z)) = (1 : ℤ) := ev hv (cl 0 Y z)
  rw [E,map_add] at e
  let b : ℤ := v.toFun (cl 0 _ t)
  change b + b = (1 : ℤ) at e
  omega

lemma good {O : Type 1} {J : O → O → Type} (D : CofiberCategory O J)
    (h : KainenHomologyFunctor D) (e : IsF2Valued h)
    {A X B} (f : J A X) (g : J X B) (s : D.CofiberSeq f g) :
    ImageSplits (h.map g) ∧ IsWeakCokernel (h.map f) (h.map g) := by
  have r := split2 (h.map g) (e B)
  exact ⟨r,(splitiff (h.exact_on_cofiber s)).mpr r⟩

end
end Work
open Work

theorem OMA.solution : type_of% @OMA.S_mo_451766.main := by
  refine ⟨?_,fun D h e => good D h e,cat,?_,⟨functorH 2,nontriv,good cat _ two⟩,?_⟩
  · intro O J D h A X B f g s
    exact splitiff (h.exact_on_cofiber s)
  · exact ⟨fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl,
      fun _ _ _ _ => Iff.rfl⟩
  · have s : cat.CofiberSeq (q a) (q (mappingConeIncl a)) := ⟨a,rfl,rfl,rfl⟩
    exact ⟨functorH 0,U,Y,mappingCone a,q a,q (mappingConeIncl a),s,
      fun r => bad ((splitiff (exactH 0 _ _ s)).mpr r),bad⟩
