import OMAStatements.S_mo_56197
import Mathlib.Tactic.Basic

open OMA.S_mo_56197
namespace Internal
variable {C : CartClosedEqCat} {W X Y Z : C.Obj}

lemma pc (f : C.Hom X Y) (g : C.Hom X Z) (t : C.Hom W X) :
    C.comp (C.pair f g) t = C.pair (C.comp f t) (C.comp g t) := by
  rw [← C.pair_unique (C.comp (C.pair f g) t)]
  simp only [← C.comp_assoc, C.fst_pair, C.snd_pair]

lemma tc (t : C.Hom W X) : C.comp (C.toTerm X) t = C.toTerm W :=
  C.toTerm_unique _ _

lemma beta (f : C.Hom (C.prod X Y) Z) (t : C.Hom W X) (x : C.Hom W Y) :
    C.comp C.eval (C.pair (C.comp (C.curry f) t) x) = C.comp f (C.pair t x) := by
  simpa only [C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp, C.comp_id] using
    congrArg (fun k => C.comp k (C.pair t x)) (C.eval_curry f)

lemma exponential {f g : C.Hom X (C.exp Y Z)}
    (h : ∀ {T : C.Obj} (t : C.Hom T X) (x : C.Hom T Y),
      C.comp C.eval (C.pair (C.comp f t) x) =
      C.comp C.eval (C.pair (C.comp g t) x)) : f = g := by
  exact (C.curry_unique f).symm.trans
    ((congrArg C.curry (h C.fst C.snd)).trans (C.curry_unique g))

variable (B : AbObj C)
def e : C.Hom X B.carrier := C.comp B.unit (C.toTerm X)
def i (x : C.Hom X B.carrier) := C.comp B.inv x

variable (x y z w : C.Hom X B.carrier)
lemma ass : convMor B (convMor B x y) z = convMor B x (convMor B y z) := by
  simpa only [prodMap, assocProd, convMor, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp, C.comp_id] using
    congrArg (fun k => C.comp k (C.pair (C.pair x y) z)) B.mul_assoc

lemma comm : convMor B x y = convMor B y x := by
  simpa only [swap, convMor, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp, C.comp_id] using
    congrArg (fun k => C.comp k (C.pair y x)) B.mul_comm

lemma one : convMor B (e B) x = x := by
  simpa only [e, convMor, tc, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp, C.comp_id] using
    congrArg (fun k => C.comp k x) B.mul_unit_left

lemma neg : convMor B (i B x) x = e B := by
  simpa only [i, e, convMor, tc, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp, C.comp_id] using
    congrArg (fun k => C.comp k x) B.mul_inv_left

lemma interchange : convMor B (convMor B x y) (convMor B z w) =
    convMor B (convMor B x z) (convMor B y w) := by
  rw [ass, ← ass B y, comm B y z, ass, ass B x z]

lemma inverse : i B (convMor B x y) = convMor B (i B x) (i B y) := by
  have aux (a b : C.Hom X B.carrier) (h : convMor B b a = e B) : i B a = b := by
    calc
      _ = convMor B (convMor B b a) (i B a) := by rw [h, one]
      _ = b := by rw [ass, comm B a, neg, comm, one]
  apply aux
  rw [interchange, neg, neg, one]

variable (A : AbObj C)
variable (B : AbObj C)
abbrev K := C.eqObj (mulPresLhs A B) (mulPresRhs A B)
abbrev inc := C.eqIncl (mulPresLhs A B) (mulPresRhs A B)

def E (h : C.Hom X (K A B)) (a : C.Hom X A.carrier) :=
  C.comp C.eval (C.pair (C.comp (inc A B) h) a)

lemma extK {f g : C.Hom X (K A B)}
    (h : ∀ {T : C.Obj} (t : C.Hom T X) (a : C.Hom T A.carrier),
      E A B (C.comp f t) a = E A B (C.comp g t) a) : f = g := by
  apply C.eqLift_unique
  apply exponential
  intro T t a
  simp only [C.comp_assoc]
  exact h t a

lemma ec (h : C.Hom X (K A B)) (a : C.Hom X A.carrier) (t : C.Hom W X) :
    C.comp (E A B h a) t = E A B (C.comp h t) (C.comp a t) := by
  simp only [E, C.comp_assoc, pc]

lemma em (h : C.Hom X (K A B)) (a b : C.Hom X A.carrier) :
    E A B h (convMor A a b) = convMor B (E A B h a) (E A B h b) := by
  have q := congrArg (fun k => C.comp C.eval (C.pair (C.comp k h) (C.pair a b)))
    (C.eq_cond (mulPresLhs A B) (mulPresRhs A B))
  rw [C.comp_assoc, C.comp_assoc] at q
  simpa only [E, inc, mulPresLhs, mulPresRhs, beta, prodMap, convMor,
    C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp, C.comp_id] using! q

def Right (f : C.Hom (C.prod X A.carrier) B.carrier) : Prop :=
  ∀ {T : C.Obj} (t : C.Hom T X) (a b : C.Hom T A.carrier),
    C.comp f (C.pair t (convMor A a b)) =
      convMor B (C.comp f (C.pair t a)) (C.comp f (C.pair t b))

variable (f : C.Hom (C.prod X A.carrier) B.carrier) (hf : Right A B f)

include hf in
lemma cond : C.comp (mulPresLhs A B) (C.curry f) =
    C.comp (mulPresRhs A B) (C.curry f) := by
  apply exponential
  intro T t u
  simpa only [mulPresLhs, mulPresRhs, beta, convMor, prodMap, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp, C.comp_id,
    C.pair_unique] using hf t (C.comp C.fst u) (C.comp C.snd u)

def pack (proof : Right A B f) : C.Hom X (K A B) :=
  C.eqLift _ _ (C.curry f) (cond A B f proof)

lemma ep (t : C.Hom W X) (a : C.Hom W A.carrier) :
    E A B (C.comp (pack A B f hf) t) a = C.comp f (C.pair t a) := by
  unfold E inc pack
  rw [← C.comp_assoc, C.eqIncl_eqLift, beta]

lemma cc (u v : C.Hom X B.carrier) (t : C.Hom W X) :
    C.comp (convMor B u v) t = convMor B (C.comp u t) (C.comp v t) := by
  simp only [convMor, C.comp_assoc, pc]

def M : C.Hom (C.prod (K A B) (K A B)) (K A B) :=
  pack A B (convMor B (E A B (C.comp C.fst C.fst) C.snd)
    (E A B (C.comp C.snd C.fst) C.snd)) (by
      intro T t a b
      simp only [cc, ec, C.comp_assoc, C.fst_pair, C.snd_pair, em]
      apply interchange)

lemma mval (u v : C.Hom X (K A B)) (a : C.Hom X A.carrier) :
    E A B (C.comp (M A B) (C.pair u v)) a =
      convMor B (E A B u a) (E A B v a) := by
  unfold M E inc pack
  rw [← C.comp_assoc, C.eqIncl_eqLift, beta]
  simp only [cc, pc, C.comp_assoc, C.fst_pair, C.snd_pair]

def I : C.Hom (K A B) (K A B) :=
  pack A B (i B (E A B C.fst C.snd)) (by
    intro T t a b
    simp only [i, C.comp_assoc, ec, C.fst_pair, C.snd_pair, em]
    apply inverse)

lemma ival (u : C.Hom X (K A B)) (a : C.Hom X A.carrier) :
    E A B (C.comp (I A B) u) a = i B (E A B u a) := by
  unfold I E inc pack
  rw [← C.comp_assoc, C.eqIncl_eqLift, beta]
  simp only [i, C.comp_assoc, pc, C.fst_pair, C.snd_pair]

def U : C.Hom C.term (K A B) :=
  pack A B (e B) (by
    intro T t a b
    simp only [e, C.comp_assoc, tc]
    exact (one B (e B)).symm)

lemma uval (u : C.Hom X C.term) (a : C.Hom X A.carrier) :
    E A B (C.comp (U A B) u) a = e B := by
  unfold U E inc pack
  rw [← C.comp_assoc, C.eqIncl_eqLift, beta]
  simp only [e, C.comp_assoc, tc]

abbrev H : AbObj C where
  carrier := K A B
  mul := M A B
  unit := U A B
  inv := I A B
  mul_assoc := by
    apply extK
    intro T t a
    simp only [prodMap, assocProd, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp, mval]
    have q := mval A B (C.comp C.fst (C.comp C.fst t)) (C.comp C.snd (C.comp C.fst t)) a
    rw [C.pair_unique] at q
    rw [q, ass]
  mul_comm := by
    apply extK
    intro T t a
    have q := mval A B (C.comp C.fst t) (C.comp C.snd t) a
    rw [C.pair_unique] at q
    simp only [swap, C.comp_assoc, pc, mval, q]
    apply comm
  mul_unit_left := by
    apply extK
    intro T t a
    simp only [C.comp_assoc, pc, C.id_comp, mval, uval, one]
  mul_inv_left := by
    apply extK
    intro T t a
    simp only [C.comp_assoc, pc, C.id_comp, mval, ival, uval, neg]

def un (h : C.Hom X (K A B)) : C.Hom (C.prod X A.carrier) B.carrier :=
  E A B (C.comp h C.fst) C.snd

lemma evalUn (h : C.Hom X (K A B)) (t : C.Hom W X) (a : C.Hom W A.carrier) :
    C.comp (un A B h) (C.pair t a) = E A B (C.comp h t) a := by
  simp only [un, ec, C.comp_assoc, C.fst_pair, C.snd_pair]

lemma inj {h k : C.Hom X (K A B)} (q : un A B h = un A B k) : h = k := by
  apply extK
  intro T t a
  rw [← evalUn, ← evalUn, q]

lemma unpack : un A B (pack A B f hf) = f := by
  unfold un
  rw [ep A B f hf]
  have q := C.pair_unique (C.id (C.prod X A.carrier))
  simp only [C.comp_id] at q
  rw [q, C.comp_id]

lemma um (h k : C.Hom X (K A B)) :
    un A B (convMor (H A B) h k) = convMor B (un A B h) (un A B k) := by
  unfold un convMor
  rw [C.comp_assoc, pc]
  exact mval A B _ _ _

variable {D : AbObj C}
def toB (g : AbHom D (H A B)) : BilinMap D A B where
  toHom := un A B g.toHom
  bilin_left := by
    unfold prodMap
    rw [evalUn, C.id_comp, ← C.comp_assoc, g.map_mul, C.comp_assoc]
    simp only [prodMap, pc, C.comp_assoc, evalUn]
    exact mval A B _ _ _
  bilin_right := by
    simp only [prodMap, C.id_comp, evalUn]
    have q := em A B (C.comp g.toHom (C.fst (Y := C.prod A.carrier A.carrier)))
      (C.comp C.fst C.snd) (C.comp C.snd C.snd)
    simpa only [convMor, C.pair_unique] using q

lemma right (b : BilinMap D A B) : Right A B b.toHom := by
  intro T t a d
  have q := congrArg (fun k => C.comp k (C.pair t (C.pair a d))) b.bilin_right
  simpa only [prodMap, cc, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp] using! q

def ofB (b : BilinMap D A B) : AbHom D (H A B) where
  toHom := pack A B b.toHom (right A B b)
  map_mul := by
    apply inj A B
    change un A B _ = un A B (convMor (H A B) _ _)
    rw [um]
    have aux {X : C.Obj} (t : C.Hom X D.carrier) :
        un A B (C.comp (pack A B b.toHom (right A B b)) t) =
        C.comp b.toHom (C.pair (C.comp t C.fst) C.snd) := by
      unfold un
      rw [C.comp_assoc, ep A B _ (right A B b)]
    rw [aux, aux, aux]
    simpa only [prodMap, C.id_comp] using b.bilin_left

lemma ae {P Q : AbObj C} {g h : AbHom P Q} (q : g.toHom = h.toHom) :
    g = h := by cases g; cases h; congr

lemma be {b c : BilinMap D A B} (q : b.toHom = c.toHom) : b = c := by
  cases b; cases c; congr

lemma back (g : AbHom D (H A B)) : ofB A B (toB A B g) = g := by
  apply ae
  apply inj A B
  exact unpack A B _ (right A B (toB A B g))

lemma forth (b : BilinMap D A B) : toB A B (ofB A B b) = b := by
  apply be
  exact unpack A B _ (right A B b)

def gl (g : Grouplike (H A B)) : AbHom A B where
  toHom := E A B (C.comp g (C.toTerm A.carrier)) (C.id A.carrier)
  map_mul := by
    simp only [prodMap, ec, C.comp_assoc, tc, C.id_comp]
    have q := em A B (C.comp g (C.toTerm (C.prod A.carrier A.carrier))) C.fst C.snd
    have r := C.pair_unique (C.id (C.prod A.carrier A.carrier))
    simp only [C.comp_id] at r
    simpa only [convMor, r, C.comp_id] using q

lemma gr (g : AbHom A B) :
    Right A B (X := C.term) (C.comp g.toHom C.snd) := by
  intro T t a b
  simp only [C.comp_assoc, C.snd_pair]
  unfold convMor
  rw [← C.comp_assoc, g.map_mul]
  simp only [prodMap, C.comp_assoc, pc, C.fst_pair, C.snd_pair]

def point (g : AbHom A B) : Grouplike (H A B) :=
  pack A B _ (gr A B g)

lemma gp (g : AbHom A B) : gl A B (point A B g) = g := by
  apply ae
  change E A B (C.comp (point A B g) _) _ = _
  rw [point, ep A B _ (gr A B g), C.comp_assoc, C.snd_pair, C.comp_id]

lemma pg (g : Grouplike (H A B)) : point A B (gl A B g) = g := by
  apply extK
  intro T t a
  rw [point, ep A B _ (gr A B _), C.comp_assoc, C.snd_pair]
  change C.comp (E A B (C.comp g _) _) a = _
  rw [ec, C.comp_assoc, C.id_comp, C.toTerm_unique (C.comp (C.toTerm _) a) t]

lemma gm (g h : Grouplike (H A B)) :
    (gl A B (grouplikeMul (H A B) g h)).toHom =
    convMor B (gl A B g).toHom (gl A B h).toHom := by
  change E A B (C.comp (convMor (H A B) g h) _) _ = _
  rw [cc]
  exact mval A B _ _ _

variable (R : GroupRingUnit C)
def fromU (u : AbHom R.obj (H A B)) := gl A B (R.toGrouplike u)
def intoU (g : AbHom A B) : AbHom R.obj (H A B) := R.fromGrouplike (point A B g)

lemma fu (u : AbHom R.obj (H A B)) : intoU A B R (fromU A B R u) = u := by
  rw [fromU, intoU, pg, R.left_inv]

lemma uf (g : AbHom A B) : fromU A B R (intoU A B R g) = g := by
  rw [fromU, intoU, R.right_inv, gp]

lemma restrictGen (b : BilinMap R.obj A B) :
    (fromU A B R (ofB A B b)).toHom =
    C.comp b.toHom (C.pair (C.comp R.gen (C.toTerm _)) (C.id _)) := by
  rw [fromU, R.toGrouplike_def]
  change E A B (C.comp (C.comp (pack A B _ (right A B b)) R.gen) _) _ = _
  rw [C.comp_assoc, ep A B _ (right A B b)]

end Internal
open Internal

theorem OMA.solution : type_of% @OMA.S_mo_56197.main := by
  intro C A B
  refine ⟨H A B, rfl, ?_, ⟨gl A B, point A B, pg A B, gp A B, gm A B⟩, ?_⟩
  · intro D
    refine ⟨toB A B, ofB A B, back A B, forth A B, ?_⟩
    intro g h k q
    exact (congrArg (un A B) q).trans (um A B _ _)
  · intro R
    constructor
    · refine ⟨fun b => fromU A B R (ofB A B b),
        fun g => toB A B (intoU A B R g), ?_, ?_, ?_⟩
      · intro b
        simp only [fu, forth]
      · intro g
        simp only [back, uf]
      · intro b c d q
        rw [restrictGen, restrictGen, restrictGen, q, cc]
    · refine ⟨fromU A B R, intoU A B R, fu A B R, uf A B R, ?_⟩
      intro g h k q
      unfold fromU
      rw [R.toGrouplike_def, R.toGrouplike_def, R.toGrouplike_def, q, cc]
      exact gm A B _ _
