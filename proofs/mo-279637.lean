import OMAStatements.S_mo_279637
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group

namespace OMA.Mo279637
open OMA.S_mo_279637

noncomputable section

local instance asGroup (G : Grp) : Group G.Carrier where
  mul := G.mul
  one := G.one
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.inv_mul_cancel

def comp {F G H : Grp} (f : GrpHom G H) (g : GrpHom F G) : GrpHom F H where
  toFun x := f.toFun (g.toFun x)
  map_one := (congrArg f.toFun g.map_one).trans f.map_one
  map_mul x y := (congrArg f.toFun (g.map_mul x y)).trans (f.map_mul _ _)

theorem hom_inv {G H : Grp} (f : GrpHom G H) (x : G.Carrier) :
    f.toFun (G.inv x) = H.inv (f.toFun x) := by
  symm
  apply inv_eq_of_mul_eq_one_left
  change H.mul (f.toFun (G.inv x)) (f.toFun x) = H.one
  rw [← f.map_mul, G.inv_mul_cancel, f.map_one]

def powers (G : Grp) (g : G.Carrier) : GrpHom intAddGrp G where
  toFun n := g ^ (show Int from n)
  map_one := zpow_zero g
  map_mul m n := zpow_add g m n

theorem int_hom_ext {G : Grp} (f g : GrpHom intAddGrp G)
    (h : f.toFun (1 : Int) = g.toFun (1 : Int)) (n : Int) : f.toFun n = g.toFun n := by
  have step (a b : Int) (ha : f.toFun a = g.toFun a)
      (hb : f.toFun b = g.toFun b) : f.toFun (a + b) = g.toFun (a + b) := by
    exact (f.map_mul a b).trans ((congrArg₂ G.mul ha hb).trans (g.map_mul a b).symm)
  have hn : f.toFun (-1 : Int) = g.toFun (-1 : Int) :=
    (hom_inv f (1 : Int)).trans ((congrArg G.inv h).trans (hom_inv g (1 : Int)).symm)
  induction n using Int.induction_on with
  | zero => exact f.map_one.trans g.map_one.symm
  | succ n ih => exact step _ _ ih h
  | pred n ih => exact step _ _ ih hn

section QuotWords
variable {A : Type} {R : List A → List A → Prop}

def Stable (R : List A → List A → Prop) : Prop :=
  ∀ ⦃s t⦄, R s t → ∀ u v, R (u ++ s ++ v) (u ++ t ++ v)

def qmul (hr : Stable R) : Quot R → Quot R → Quot R :=
  Quot.lift
    (fun s => Quot.lift (fun t => Quot.mk R (s ++ t)) (by
      intro a b h
      exact Quot.sound (by simpa using hr h s [])))
    (by
      intro a b h
      funext q
      refine Quot.inductionOn q ?_
      intro t
      exact Quot.sound (by simpa using hr h [] t))

theorem qassoc (hr : Stable R) (a b c : Quot R) :
    qmul hr (qmul hr a b) c = qmul hr a (qmul hr b c) := by
  induction a using Quot.inductionOn with | _ a =>
  induction b using Quot.inductionOn with | _ b =>
  induction c using Quot.inductionOn with | _ c =>
  exact congrArg (Quot.mk R) (List.append_assoc a b c)

abbrev wordGrp (hr : Stable R) (neg : A → A)
    (hc : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v))
    (hn : ∀ x, neg (neg x) = x) : Grp := by
  let e := Quot.mk R []
  have hl (q : Quot R) : qmul hr e q = q := by
    induction q using Quot.inductionOn with | _ w => rfl
  have hh (q : Quot R) : qmul hr q e = q := by
    induction q using Quot.inductionOn with | _ w =>
    exact congrArg (Quot.mk R) (List.append_nil w)
  have cancel (w : List A) : Quot.mk R (w ++ w.reverse.map neg) = e := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      have he := congrArg (fun q => qmul hr (qmul hr (Quot.mk R [x]) q)
        (Quot.mk R [neg x])) ih
      change Quot.mk R (([x] ++ (w ++ w.reverse.map neg)) ++ [neg x]) =
        Quot.mk R [x, neg x] at he
      rw [List.reverse_cons, List.map_append]
      exact (by simpa only [List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_assoc] using he.trans (Quot.sound (hc [] [] x)))
  have both (q : Quot R) : ∃ p, qmul hr p q = e ∧ qmul hr q p = e := by
    induction q using Quot.inductionOn with | _ w =>
    refine ⟨Quot.mk R (w.reverse.map neg), ?_, cancel w⟩
    have hback : (w.reverse.map neg).reverse.map neg = w := by
      simp [← List.map_reverse, List.map_map, Function.comp_def, hn]
    change Quot.mk R (w.reverse.map neg ++ w) = e
    simpa only [hback] using cancel (w.reverse.map neg)
  exact {
    Carrier := Quot R
    mul := qmul hr
    one := e
    inv := fun q => (both q).choose
    mul_assoc := qassoc hr
    one_mul := hl
    mul_one := hh
    inv_mul_cancel := fun q => (both q).choose_spec.1
    mul_inv_cancel := fun q => (both q).choose_spec.2 }

variable (hr : Stable R) (neg : A → A)
variable (hc : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v))
variable (hn : ∀ x, neg (neg x) = x)

theorem loopSpec : LoopGrp A R (wordGrp hr neg hc hn) where
  carrier_eq := rfl
  one_eq := by intro h; cases h; rfl
  mul_eq := by intro h; cases h; intros; rfl

variable {G : Grp}

def eval (f : A → G.Carrier) : List A → G.Carrier
  | [] => G.one
  | x :: w => G.mul (f x) (eval f w)

theorem eval_single (f : A → G.Carrier) (x : A) : eval f [x] = f x :=
  G.mul_one _

theorem eval_append (f : A → G.Carrier) (s t : List A) :
    eval f (s ++ t) = G.mul (eval f s) (eval f t) := by
  induction s with
  | nil => exact (G.one_mul _).symm
  | cons x s ih =>
    change G.mul (f x) (eval f (s ++ t)) = G.mul (G.mul (f x) (eval f s)) (eval f t)
    rw [ih, G.mul_assoc]

theorem eval_ctx (f : A → G.Carrier) {s t : List A} (h : eval f s = eval f t)
    (u v : List A) : eval f (u ++ s ++ v) = eval f (u ++ t ++ v) := by
  simp only [eval_append, h]

theorem eval_cancel (f : A → G.Carrier) (x y : A) (h : f y = G.inv (f x))
    (u v : List A) : eval f (u ++ [x,y] ++ v) = eval f (u ++ v) := by
  have hh : eval f [x,y] = eval f [] := by
    change G.mul (f x) (G.mul (f y) G.one) = G.one
    rw [G.mul_one, h, G.mul_inv_cancel]
  simpa using eval_ctx f hh u v

def evalHom (f : A → G.Carrier) (hf : ∀ s t, R s t → eval f s = eval f t) :
    GrpHom (wordGrp hr neg hc hn) G where
  toFun := Quot.lift (eval f) hf
  map_one := rfl
  map_mul x y := by
    induction x using Quot.inductionOn with | _ s =>
    induction y using Quot.inductionOn with | _ t =>
    exact eval_append f s t

theorem word_ext (f g : GrpHom (wordGrp hr neg hc hn) G)
    (h : ∀ x, f.toFun (Quot.mk R [x]) = g.toFun (Quot.mk R [x]))
    (q : Quot R) : f.toFun q = g.toFun q := by
  induction q using Quot.inductionOn with | _ w =>
  induction w with
  | nil => exact f.map_one.trans g.map_one.symm
  | cons x w ih =>
    exact (f.map_mul (Quot.mk R [x]) (Quot.mk R w)).trans
      ((congrArg₂ G.mul (h x) ih).trans (g.map_mul (Quot.mk R [x]) (Quot.mk R w)).symm)

theorem qneg (x : A) :
    Quot.mk R [neg x] = (wordGrp hr neg hc hn).inv (Quot.mk R [x]) := by
  let G := wordGrp hr neg hc hn
  let a : G.Carrier := Quot.mk R [x]
  let b : G.Carrier := Quot.mk R [neg x]
  have h : G.mul b a = G.one := by
    change Quot.mk R [neg x, x] = Quot.mk R []
    simpa only [hn, List.nil_append, List.append_nil] using Quot.sound (hc [] [] (neg x))
  change b = G.inv a
  calc
    b = G.mul b G.one := (G.mul_one b).symm
    _ = G.mul b (G.mul a (G.inv a)) := congrArg (G.mul b) (G.mul_inv_cancel a).symm
    _ = G.mul (G.mul b a) (G.inv a) := (G.mul_assoc _ _ _).symm
    _ = G.inv a := (congrArg (fun q => G.mul q (G.inv a)) h).trans (G.one_mul _)

end QuotWords

theorem signed_neg_neg (x : SignedGen) : x.neg.neg = x := by
  rcases x with ⟨g, s⟩
  cases s <;> rfl

theorem punc_neg_neg (x : SignedPuncGen) : x.neg.neg = x := by
  rcases x with ⟨g, s⟩
  cases s <;> rfl

theorem wedgeStable : Stable WedgeRel := by
  intro s t h u v
  cases h with
  | cancel l r x =>
    simpa only [List.append_assoc] using WedgeRel.cancel (u ++ l) (r ++ v) x

theorem puncStable : Stable PuncTorusRel := by
  intro s t h u v
  cases h with
  | cancel l r x =>
    simpa only [List.append_assoc] using PuncTorusRel.cancel (u ++ l) (r ++ v) x
  | attach l r =>
    simpa only [List.append_assoc] using PuncTorusRel.attach (u ++ l) (r ++ v)

theorem torusStable : Stable TorusRel := by
  intro s t h u v
  cases h with
  | cancel l r x =>
    simpa only [List.append_assoc] using TorusRel.cancel (u ++ l) (r ++ v) x
  | attach l r =>
    simpa only [List.append_assoc] using TorusRel.attach (u ++ l) (r ++ v)
  | fillPuncture l r =>
    simpa only [List.append_assoc] using TorusRel.fillPuncture (u ++ l) (r ++ v)

abbrev W := wordGrp wedgeStable SignedGen.neg WedgeRel.cancel signed_neg_neg
abbrev P := wordGrp puncStable SignedPuncGen.neg PuncTorusRel.cancel punc_neg_neg
abbrev T := wordGrp torusStable SignedPuncGen.neg TorusRel.cancel punc_neg_neg

def sa : SignedGen := ⟨.a, true⟩
def sb : SignedGen := ⟨.b, true⟩
def pa : SignedPuncGen := ⟨.a, true⟩
def pb : SignedPuncGen := ⟨.b, true⟩
def pc : SignedPuncGen := ⟨.c, true⟩

theorem inverse_pair (x y : SignedGen) :
    isInversePair x y = true ↔ y = x.neg := by
  rcases x with ⟨g, a⟩
  rcases y with ⟨h, b⟩
  cases g <;> cases h <;> cases a <;> cases b <;> decide

theorem reduced_tail (x : SignedGen) (w : List SignedGen) :
    IsReduced (x :: w) → IsReduced w := by
  cases w with
  | nil => exact fun _ => trivial
  | cons y w => exact And.right

theorem cons_reduced (x : SignedGen) (w : List SignedGen) (h : IsReduced w) :
    IsReduced (consRed x w) := by
  cases w with
  | nil => trivial
  | cons y w =>
    cases he : isInversePair x y with
    | false => simpa only [consRed, he, Bool.false_eq_true, if_false] using
        (show S_mo_279637.IsReduced (x :: y :: w) from ⟨he, h⟩)
    | true => simpa [consRed, he] using reduced_tail y w h

theorem cons_fixed (x : SignedGen) (w : List SignedGen) (h : IsReduced (x :: w)) :
    consRed x w = x :: w := by
  cases w with
  | nil => rfl
  | cons y w => simp only [consRed, h.1, Bool.false_eq_true, if_false]

theorem cons_cancel (x : SignedGen) (w : List SignedGen) (h : IsReduced w) :
    consRed x (consRed x.neg w) = w := by
  have hx := (inverse_pair x x.neg).2 rfl
  cases w with
  | nil => simp [consRed, hx]
  | cons y w =>
    cases he : isInversePair x.neg y with
    | false => simp [consRed, he, hx]
    | true =>
      have hy : y = x := ((inverse_pair _ _).1 he).trans (signed_neg_neg x)
      subst y
      simpa only [consRed, he, if_true] using cons_fixed x w h

def red (w : List SignedGen) : List SignedGen := mulRed w []

theorem red_cons (x : SignedGen) (w : List SignedGen) :
    red (x :: w) = consRed x (red w) := rfl

theorem red_reduced (w : List SignedGen) : IsReduced (red w) := by
  induction w with
  | nil => trivial
  | cons x w ih => exact cons_reduced x _ ih

theorem red_fixed (w : List SignedGen) (h : IsReduced w) : red w = w := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [red_cons, ih (reduced_tail x w h), cons_fixed x w h]

theorem red_append (s t : List SignedGen) : red (s ++ t) = mulRed s (red t) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change consRed x (red (s ++ t)) = consRed x (mulRed s (red t))
    rw [ih]

theorem red_respects (u v : List SignedGen) (h : WedgeRel u v) : red u = red v := by
  cases h with
  | cancel s t x =>
    rw [List.append_assoc, red_append s, red_append s]
    change mulRed s (consRed x (consRed x.neg (red t))) = mulRed s (red t)
    rw [cons_cancel x _ (red_reduced t)]

theorem quot_cons_red (x : SignedGen) (w : List SignedGen) :
    Quot.mk WedgeRel (x :: w) = Quot.mk WedgeRel (consRed x w) := by
  cases w with
  | nil => rfl
  | cons y w =>
    cases he : isInversePair x y with
    | false => simp [consRed, he]
    | true =>
      obtain rfl := (inverse_pair x y).1 he
      simp only [consRed, he, if_true]
      exact Quot.sound (WedgeRel.cancel [] w x)

theorem quot_red (w : List SignedGen) : Quot.mk WedgeRel (red w) = Quot.mk WedgeRel w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    exact (quot_cons_red x (red w)).symm.trans (congrArg (W.mul (Quot.mk WedgeRel [x])) ih)

def reducedEquiv : W.Carrier ≃ FreeWord where
  toFun := Quot.lift (fun w => ⟨red w, red_reduced w⟩)
    (fun u v h => Subtype.ext (red_respects u v h))
  invFun x := Quot.mk WedgeRel x.1
  left_inv := by
    intro q
    induction q using Quot.inductionOn with | _ w => exact quot_red w
  right_inv := fun w => Subtype.ext (red_fixed w.1 w.2)

def transfer {G : Grp} {B : Type} (e : G.Carrier ≃ B) : Grp where
  Carrier := B
  one := e G.one
  mul x y := e (G.mul (e.symm x) (e.symm y))
  inv x := e (G.inv (e.symm x))
  mul_assoc := by intros; simp only [e.symm_apply_apply, G.mul_assoc]
  one_mul := by intros; simp only [e.symm_apply_apply, G.one_mul, e.apply_symm_apply]
  mul_one := by intros; simp only [e.symm_apply_apply, G.mul_one, e.apply_symm_apply]
  inv_mul_cancel := by intros; simp only [e.symm_apply_apply, G.inv_mul_cancel]
  mul_inv_cancel := by intros; simp only [e.symm_apply_apply, G.mul_inv_cancel]

def transferIso {G : Grp} {B : Type} (e : G.Carrier ≃ B) : GrpIso G (transfer e) where
  toHom := {
    toFun := e
    map_one := rfl
    map_mul := by intros; simp only [transfer, e.symm_apply_apply] }
  invHom := {
    toFun := e.symm
    map_one := e.symm_apply_apply _
    map_mul := fun _ _ => e.symm_apply_apply _ }
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply

abbrev F := transfer reducedEquiv

theorem freeSpec : FreeWordGrp F where
  carrier_eq := rfl
  one_eq := by intro h; cases h; rfl
  mul_eq := by
    intro h
    cases h
    intro u v
    exact (red_append _ _).trans (congrArg (mulRed u.1) (red_fixed v.1 v.2))

def idHom (G : Grp) : GrpHom G G := ⟨id, rfl, fun _ _ => rfl⟩

def sign (G : Grp) (a : G.Carrier) (s : Bool) : G.Carrier :=
  if s then a else G.inv a

theorem sign_flip (G : Grp) (a : G.Carrier) (s : Bool) :
    sign G a (!s) = G.inv (sign G a s) := by
  cases s
  · exact (inv_inv a).symm
  · rfl

def comm (G : Grp) (a b : G.Carrier) : G.Carrier :=
  G.mul a (G.mul b (G.mul (G.inv a) (G.inv b)))

def wLetter (G : Grp) (a b : G.Carrier) (x : SignedGen) : G.Carrier :=
  sign G (match x.gen with | .a => a | .b => b) x.sign

def pLetter (G : Grp) (a b c : G.Carrier) (x : SignedPuncGen) : G.Carrier :=
  sign G (match x.gen with | .a => a | .b => b | .c => c) x.sign

theorem wLetter_neg (G : Grp) (a b : G.Carrier) (x : SignedGen) :
    wLetter G a b x.neg = G.inv (wLetter G a b x) := sign_flip G _ _

theorem pLetter_neg (G : Grp) (a b c : G.Carrier) (x : SignedPuncGen) :
    pLetter G a b c x.neg = G.inv (pLetter G a b c x) := sign_flip G _ _

theorem p_eval_comm (G : Grp) (a b c : G.Carrier) :
    eval (pLetter G a b c) puncCommWord = comm G a b := by
  change G.mul a (G.mul b (G.mul (G.inv a) (G.mul (G.inv b) G.one))) = comm G a b
  rw [G.mul_one]
  rfl

def fromW (G : Grp) (a b : G.Carrier) : GrpHom W G :=
  evalHom wedgeStable SignedGen.neg WedgeRel.cancel signed_neg_neg (wLetter G a b) (by
    intro s t h
    cases h with
    | cancel u v x => exact eval_cancel _ x x.neg (wLetter_neg G a b x) u v)

def fromP (G : Grp) (a b : G.Carrier) : GrpHom P G :=
  evalHom puncStable SignedPuncGen.neg PuncTorusRel.cancel punc_neg_neg
    (pLetter G a b (comm G a b)) (by
      intro s t h
      cases h with
      | cancel u v x => exact eval_cancel _ x x.neg (pLetter_neg G a b _ x) u v
      | attach u v =>
        apply eval_ctx _ _ u v
        rw [eval_single, p_eval_comm]
        rfl)

def fromT (G : Grp) (a b : G.Carrier) (h : comm G a b = G.one) : GrpHom T G :=
  evalHom torusStable SignedPuncGen.neg TorusRel.cancel punc_neg_neg
    (pLetter G a b G.one) (by
      intro s t hr
      cases hr with
      | cancel u v x => exact eval_cancel _ x x.neg (pLetter_neg G a b _ x) u v
      | attach u v =>
        apply eval_ctx _ _ u v
        rw [eval_single, p_eval_comm, h]
        rfl
      | fillPuncture u v =>
        simpa only [pc, List.append_nil] using eval_ctx (pLetter G a b G.one)
          (show eval (pLetter G a b G.one) [pc] = eval (pLetter G a b G.one) [] from
            eval_single _ pc) u v)

theorem fromW_a (G : Grp) (a b : G.Carrier) :
    (fromW G a b).toFun (Quot.mk WedgeRel [sa]) = a := eval_single _ sa

theorem fromW_b (G : Grp) (a b : G.Carrier) :
    (fromW G a b).toFun (Quot.mk WedgeRel [sb]) = b := eval_single _ sb

theorem fromP_a (G : Grp) (a b : G.Carrier) :
    (fromP G a b).toFun (Quot.mk PuncTorusRel [pa]) = a := eval_single _ pa

theorem fromP_b (G : Grp) (a b : G.Carrier) :
    (fromP G a b).toFun (Quot.mk PuncTorusRel [pb]) = b := eval_single _ pb

theorem fromP_c (G : Grp) (a b : G.Carrier) :
    (fromP G a b).toFun (Quot.mk PuncTorusRel [pc]) = comm G a b := eval_single _ pc

theorem fromT_a (G : Grp) (a b : G.Carrier) (h : comm G a b = G.one) :
    (fromT G a b h).toFun (Quot.mk TorusRel [pa]) = a := eval_single _ pa

theorem fromT_b (G : Grp) (a b : G.Carrier) (h : comm G a b = G.one) :
    (fromT G a b h).toFun (Quot.mk TorusRel [pb]) = b := eval_single _ pb

theorem fromT_c (G : Grp) (a b : G.Carrier) (h : comm G a b = G.one) :
    (fromT G a b h).toFun (Quot.mk TorusRel [pc]) = G.one := eval_single _ pc

theorem maps_neg {A : Type} {R : List A → List A → Prop} (hr : Stable R) (neg : A → A)
    (hc : ∀ u v x, R (u ++ [x, neg x] ++ v) (u ++ v)) (hn : ∀ x, neg (neg x) = x)
    {G : Grp} (f g : GrpHom (wordGrp hr neg hc hn) G) (x : A)
    (h : f.toFun (Quot.mk R [x]) = g.toFun (Quot.mk R [x])) :
    f.toFun (Quot.mk R [neg x]) = g.toFun (Quot.mk R [neg x]) := by
  rw [qneg hr neg hc hn, hom_inv, hom_inv, h]

theorem wedge_ext {G : Grp} (f g : GrpHom W G)
    (ha : f.toFun (Quot.mk WedgeRel [sa]) = g.toFun (Quot.mk WedgeRel [sa]))
    (hb : f.toFun (Quot.mk WedgeRel [sb]) = g.toFun (Quot.mk WedgeRel [sb]))
    (q : W.Carrier) : f.toFun q = g.toFun q := by
  apply word_ext wedgeStable SignedGen.neg WedgeRel.cancel signed_neg_neg f g _ q
  rintro ⟨x, s⟩
  cases x <;> cases s
  · exact maps_neg wedgeStable SignedGen.neg WedgeRel.cancel signed_neg_neg f g sa ha
  · exact ha
  · exact maps_neg wedgeStable SignedGen.neg WedgeRel.cancel signed_neg_neg f g sb hb
  · exact hb

theorem three_ext {R : List SignedPuncGen → List SignedPuncGen → Prop} (hr : Stable R)
    (hc : ∀ u v x, R (u ++ [x, x.neg] ++ v) (u ++ v)) {G : Grp}
    (f g : GrpHom (wordGrp hr SignedPuncGen.neg hc punc_neg_neg) G)
    (ha : f.toFun (Quot.mk R [pa]) = g.toFun (Quot.mk R [pa]))
    (hb : f.toFun (Quot.mk R [pb]) = g.toFun (Quot.mk R [pb]))
    (hc' : f.toFun (Quot.mk R [pc]) = g.toFun (Quot.mk R [pc]))
    (q : Quot R) : f.toFun q = g.toFun q := by
  apply word_ext hr SignedPuncGen.neg hc punc_neg_neg f g _ q
  rintro ⟨x, s⟩
  cases x <;> cases s
  · exact maps_neg hr SignedPuncGen.neg hc punc_neg_neg f g pa ha
  · exact ha
  · exact maps_neg hr SignedPuncGen.neg hc punc_neg_neg f g pb hb
  · exact hb
  · exact maps_neg hr SignedPuncGen.neg hc punc_neg_neg f g pc hc'
  · exact hc'

theorem map_comm {G H : Grp} (f : GrpHom G H) (a b : G.Carrier) :
    f.toFun (comm G a b) = comm H (f.toFun a) (f.toFun b) := by
  simp only [comm, f.map_mul, hom_inv]

def wp : GrpHom W P := fromW P (Quot.mk PuncTorusRel [pa]) (Quot.mk PuncTorusRel [pb])
def pw : GrpHom P W := fromP W (Quot.mk WedgeRel [sa]) (Quot.mk WedgeRel [sb])

theorem p_comm : comm P (Quot.mk PuncTorusRel [pa]) (Quot.mk PuncTorusRel [pb]) =
    Quot.mk PuncTorusRel [pc] := by
  unfold comm
  rw [← qneg puncStable SignedPuncGen.neg PuncTorusRel.cancel punc_neg_neg,
    ← qneg puncStable SignedPuncGen.neg PuncTorusRel.cancel punc_neg_neg]
  exact (Quot.sound (PuncTorusRel.attach [] [])).symm

def pIso : GrpIso P W where
  toHom := pw
  invHom := wp
  left_inv := by
    apply three_ext puncStable PuncTorusRel.cancel (comp wp pw) (idHom P)
    · change wp.toFun (pw.toFun (Quot.mk PuncTorusRel [pa])) = _
      simp only [wp, pw, fromP_a, fromW_a, idHom, id]
    · change wp.toFun (pw.toFun (Quot.mk PuncTorusRel [pb])) = _
      simp only [wp, pw, fromP_b, fromW_b, idHom, id]
    · change wp.toFun (pw.toFun (Quot.mk PuncTorusRel [pc])) = Quot.mk PuncTorusRel [pc]
      rw [pw, fromP_c, map_comm, wp, fromW_a, fromW_b, p_comm]
  right_inv := by
    apply wedge_ext (comp pw wp) (idHom W)
    · change pw.toFun (wp.toFun (Quot.mk WedgeRel [sa])) = _
      simp only [wp, pw, fromW_a, fromP_a, idHom, id]
    · change pw.toFun (wp.toFun (Quot.mk WedgeRel [sb])) = _
      simp only [wp, pw, fromW_b, fromP_b, idHom, id]

abbrev ZZ := prodGrp intAddGrp intAddGrp

def za : ZZ.Carrier := ((1 : Int), (0 : Int))
def zb : ZZ.Carrier := ((0 : Int), (1 : Int))

def ta : T.Carrier := Quot.mk TorusRel [pa]
def tb : T.Carrier := Quot.mk TorusRel [pb]

theorem tc_one : Quot.mk TorusRel [pc] = T.one :=
  Quot.sound (TorusRel.fillPuncture [] [])

theorem torus_comm : comm T ta tb = T.one := by
  unfold comm ta tb
  rw [← qneg torusStable SignedPuncGen.neg TorusRel.cancel punc_neg_neg,
    ← qneg torusStable SignedPuncGen.neg TorusRel.cancel punc_neg_neg]
  exact (Quot.sound (TorusRel.attach [] [])).symm.trans tc_one

theorem commute_of_comm {G : Grp} {a b : G.Carrier} (h : comm G a b = G.one) :
    Commute a b := by
  show a * b = b * a
  change a * (b * (a⁻¹ * b⁻¹)) = 1 at h
  calc
    a * b = (a * (b * (a⁻¹ * b⁻¹))) * (b * a) := by group
    _ = b * a := by rw [h, one_mul]

def pairPowers (G : Grp) (a b : G.Carrier) (h : Commute a b) : GrpHom ZZ G where
  toFun x := G.mul ((powers G a).toFun x.1) ((powers G b).toFun x.2)
  map_one := by
    change a ^ (0 : Int) * b ^ (0 : Int) = 1
    simp
  map_mul x y := by
    obtain ⟨m, n⟩ := x
    obtain ⟨p, q⟩ := y
    change Int at m n p q
    change a ^ (m + p : Int) * b ^ (n + q : Int) = (a ^ (m : Int) * b ^ (n : Int)) *
      (a ^ (p : Int) * b ^ (q : Int))
    simp only [zpow_add, mul_assoc]
    rw [← mul_assoc (a ^ (p : Int)), (h.zpow_zpow p n).eq, mul_assoc]

theorem pair_a (G : Grp) (a b : G.Carrier) (h : Commute a b) :
    (pairPowers G a b h).toFun za = a := by
  change a ^ (1 : Int) * b ^ (0 : Int) = a
  simp

theorem pair_b (G : Grp) (a b : G.Carrier) (h : Commute a b) :
    (pairPowers G a b h).toFun zb = b := by
  change a ^ (0 : Int) * b ^ (1 : Int) = b
  simp

def first : GrpHom intAddGrp ZZ where
  toFun n := (n, (0 : Int))
  map_one := rfl
  map_mul _ _ := rfl

def second : GrpHom intAddGrp ZZ where
  toFun n := ((0 : Int), n)
  map_one := rfl
  map_mul _ _ := rfl

theorem pair_ext {G : Grp} (f g : GrpHom ZZ G)
    (ha : f.toFun za = g.toFun za)
    (hb : f.toFun zb = g.toFun zb)
    (x : ZZ.Carrier) : f.toFun x = g.toFun x := by
  obtain ⟨m, n⟩ := x
  change Int at m n
  have hh (f : GrpHom ZZ G) :
      f.toFun (m,n) = G.mul (f.toFun (first.toFun m)) (f.toFun (second.toFun n)) := by
    have e : ZZ.mul (first.toFun m) (second.toFun n) = (m,n) := by
      change ((m + (0 : Int)), ((0 : Int) + n)) = (m,n)
      simp
    exact (congrArg f.toFun e.symm).trans (f.map_mul _ _)
  rw [hh f, hh g]
  exact congrArg₂ G.mul (int_hom_ext (comp f first) (comp g first) ha m)
    (int_hom_ext (comp f second) (comp g second) hb n)

theorem zz_comm (x y : ZZ.Carrier) : ZZ.mul x y = ZZ.mul y x :=
  Prod.ext (Int.add_comm _ _) (Int.add_comm _ _)

theorem zz_rel : comm ZZ za zb = ZZ.one := by
  rfl

def tz : GrpHom T ZZ := fromT ZZ za zb zz_rel

def zt : GrpHom ZZ T := by
  exact pairPowers T ta tb (commute_of_comm torus_comm)

theorem tz_a : tz.toFun ta = za := fromT_a ..
theorem tz_b : tz.toFun tb = zb := fromT_b ..
theorem tz_c : tz.toFun (Quot.mk TorusRel [pc]) = ZZ.one := fromT_c ..
theorem zt_a : zt.toFun za = ta := pair_a ..
theorem zt_b : zt.toFun zb = tb := pair_b ..

def tIso : GrpIso T ZZ where
  toHom := tz
  invHom := zt
  left_inv := by
    apply three_ext torusStable TorusRel.cancel (comp zt tz) (idHom T)
    · change zt.toFun (tz.toFun ta) = ta
      rw [tz_a, zt_a]
    · change zt.toFun (tz.toFun tb) = tb
      rw [tz_b, zt_b]
    · change zt.toFun (tz.toFun (Quot.mk TorusRel [pc])) = Quot.mk TorusRel [pc]
      rw [tz_c, zt.map_one, tc_one]
  right_inv := by
    apply pair_ext (comp tz zt) (idHom ZZ)
    · change tz.toFun (zt.toFun za) = _
      rw [zt_a, tz_a]
      rfl
    · change tz.toFun (zt.toFun zb) = _
      rw [zt_b, tz_b]
      rfl

abbrev fIso := transferIso reducedEquiv

def iL : GrpHom intAddGrp F := powers F freeGenA
def iR : GrpHom intAddGrp F := powers F freeGenB

theorem iL_one : iL.toFun (1 : Int) = freeGenA := zpow_one _
theorem iR_one : iR.toFun (1 : Int) = freeGenB := zpow_one _

theorem free_universal : IsFreeProductZZ F iL iR := by
  intro G f g
  let phi := comp (fromW G (f.toFun (1 : Int)) (g.toFun (1 : Int))) fIso.invHom
  have ea : phi.toFun freeGenA = f.toFun (1 : Int) := fromW_a ..
  have eb : phi.toFun freeGenB = g.toFun (1 : Int) := fromW_b ..
  have ha : phi.toFun (iL.toFun (1 : Int)) = f.toFun (1 : Int) :=
    (congrArg phi.toFun iL_one).trans ea
  have hb : phi.toFun (iR.toFun (1 : Int)) = g.toFun (1 : Int) :=
    (congrArg phi.toFun iR_one).trans eb
  refine ⟨phi, ⟨int_hom_ext (comp phi iL) f ha, int_hom_ext (comp phi iR) g hb⟩, ?_⟩
  intro psi hL hR x
  have wa : psi.toFun freeGenA = phi.toFun freeGenA :=
    ((congrArg psi.toFun iL_one).symm.trans (hL (1 : Int))).trans ea.symm
  have wb : psi.toFun freeGenB = phi.toFun freeGenB :=
    ((congrArg psi.toFun iR_one).symm.trans (hR (1 : Int))).trans eb.symm
  have hh := wedge_ext (comp psi fIso.toHom) (comp phi fIso.toHom) wa wb
    (fIso.invHom.toFun x)
  change psi.toFun (fIso.toHom.toFun (fIso.invHom.toFun x)) =
    phi.toFun (fIso.toHom.toFun (fIso.invHom.toFun x)) at hh
  simpa only [fIso.right_inv] using hh

def isoComp {G H K : Grp} (f : GrpIso G H) (g : GrpIso H K) : GrpIso G K where
  toHom := comp g.toHom f.toHom
  invHom := comp f.invHom g.invHom
  left_inv x := (congrArg f.invHom.toFun (g.left_inv _)).trans (f.left_inv x)
  right_inv x := (congrArg g.toHom.toFun (f.right_inv _)).trans (g.right_inv x)

abbrev pfIso := isoComp pIso fIso

theorem pf_a : pfIso.toHom.toFun puncLoopA = freeGenA := by
  exact congrArg fIso.toHom.toFun (fromP_a ..)

theorem pf_b : pfIso.toHom.toFun puncLoopB = freeGenB := by
  exact congrArg fIso.toHom.toFun (fromP_b ..)

theorem w_comm : comm W (Quot.mk WedgeRel [sa]) (Quot.mk WedgeRel [sb]) =
    Quot.mk WedgeRel [sa, sb, sa.neg, sb.neg] := by
  unfold comm
  rw [← qneg wedgeStable SignedGen.neg WedgeRel.cancel signed_neg_neg,
    ← qneg wedgeStable SignedGen.neg WedgeRel.cancel signed_neg_neg]
  rfl

theorem pf_c : pfIso.toHom.toFun puncBoundaryLoop = freeCommAB := by
  exact congrArg fIso.toHom.toFun ((fromP_c ..).trans w_comm)

theorem comm_ne_one : freeCommAB ≠ F.one := by
  intro h
  have hl := congrArg Subtype.val h
  cases hl

theorem p_noncomm : P.mul puncLoopA puncLoopB ≠ P.mul puncLoopB puncLoopA := by
  intro h
  have hh := (pfIso.toHom.map_mul puncLoopA puncLoopB).symm.trans
    ((congrArg pfIso.toHom.toFun h).trans (pfIso.toHom.map_mul puncLoopB puncLoopA))
  rw [pf_a, pf_b] at hh
  have hl : [sa, sb] = [sb, sa] := congrArg Subtype.val hh
  have he := (List.cons.inj hl).1
  cases he

theorem no_pt_iso : ¬ Nonempty (GrpIso P T) := by
  rintro ⟨j⟩
  let k := isoComp j tIso
  apply p_noncomm
  have h : k.toHom.toFun (P.mul puncLoopA puncLoopB) =
      k.toHom.toFun (P.mul puncLoopB puncLoopA) := by
    exact (k.toHom.map_mul puncLoopA puncLoopB).trans
      ((zz_comm _ _).trans (k.toHom.map_mul puncLoopB puncLoopA).symm)
  exact (k.left_inv _).symm.trans ((congrArg k.invHom.toFun h).trans (k.left_inv _))

end
end OMA.Mo279637

open OMA.S_mo_279637 OMA.Mo279637 in
theorem OMA.solution : type_of% @OMA.S_mo_279637.main := by
  refine ⟨F, W, P, T, freeSpec, loopSpec .., loopSpec .., loopSpec .., ?_⟩
  exact ⟨⟨iL, iR, iL_one, iR_one, free_universal⟩, ⟨pIso⟩,
    ⟨pfIso, pf_a, pf_b, pf_c, comm_ne_one⟩, p_noncomm, ⟨tIso⟩, no_pt_iso⟩
