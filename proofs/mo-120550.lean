import OMAStatements.S_mo_120550
import Mathlib

open OMA.S_mo_120550
namespace Aux120550

variable {G : SimpleGroup} {X : GroupAction G} (S : SubAction G X)

lemma orb {x y : X.carrier} (h : Quot.mk (OrbitRel G X) x = Quot.mk _ y) :
    OrbitRel G X x y := by
  let s : Setoid X.carrier := ⟨OrbitRel G X,
    fun a => ⟨G.one, X.one_act a⟩,
    by
      rintro a b ⟨g, rfl⟩
      exact ⟨G.inv g, by rw [← X.mul_act, G.inv_mul_cancel, X.one_act]⟩,
    by
      rintro a b c ⟨g, rfl⟩ ⟨k, rfl⟩
      exact ⟨G.mul k g, X.mul_act _ _ _⟩⟩
  exact @Quotient.exact _ s x y h

lemma faithful (y z : S.Y.carrier) (a b : ActionHom S.N S.Y y z)
    (h : mapHom S a = mapHom S b) : a = b :=
  Subtype.ext (S.incG_inj _ _ (congrArg Subtype.val h))

lemma coarse : IsGroupoidEquiv S ↔ IsBijective (orbitMap S) ∧ InertiaIso S := by
  constructor
  · intro e
    refine ⟨⟨?_, ?_⟩, fun y => ⟨faithful S y y, e.2.1 y y⟩⟩
    · rintro ⟨y⟩ ⟨z⟩ h
      obtain ⟨g, hg⟩ := orb (x := S.incX y) (y := S.incX z) h
      obtain ⟨f, _⟩ := e.2.1 y z ⟨g, hg⟩
      exact Quot.sound ⟨f.val, f.property⟩
    · rintro ⟨x⟩
      obtain ⟨y, ⟨f⟩⟩ := e.2.2 x
      exact ⟨Quot.mk _ y, Quot.sound ⟨f.val, f.property⟩⟩
  · rintro ⟨⟨i, s⟩, t⟩
    refine ⟨faithful S, ?_, ?_⟩
    · intro y z g
      obtain ⟨n, hn⟩ := orb (x := y) (y := z)
        (i (Quot.mk _ y) (Quot.mk _ z) (Quot.sound ⟨g.val, g.property⟩))
      have a : X.act (G.mul (G.inv (S.incG n)) g.val) (S.incX y) = S.incX y := by
        rw [X.mul_act, g.property, ← hn, S.equivar, ← X.mul_act, G.inv_mul_cancel, X.one_act]
      obtain ⟨m, hm⟩ := (t y).2 ⟨_, a⟩
      have b : S.incG m.val = G.mul (G.inv (S.incG n)) g.val := congrArg Subtype.val hm
      refine ⟨⟨S.N.mul n m.val, by rw [S.Y.mul_act, m.property, hn]⟩, Subtype.ext ?_⟩
      change S.incG (S.N.mul n m.val) = g.val
      rw [S.incG_mul, b, ← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
    · intro x
      obtain ⟨⟨y⟩, h⟩ := s (Quot.mk _ x)
      obtain ⟨g, hg⟩ := orb (x := S.incX y) (y := x) h
      exact ⟨y, ⟨⟨g, hg⟩⟩⟩

def R (p q : G.carrier × S.Y.carrier) :=
  ∃ n, p.1 = G.mul q.1 (S.incG n) ∧ S.Y.act n p.2 = q.2

lemma rel (p q) : BalancedRel S p q ↔ R S p q := by
  constructor
  · rintro ⟨n, a, b⟩
    exact ⟨n, by rw [a, G.mul_assoc, ← S.incG_mul, S.N.inv_mul_cancel, S.incG_one, G.mul_one], b.symm⟩
  · rintro ⟨n, a, b⟩
    exact ⟨n, by rw [a, G.mul_assoc, ← S.incG_mul, S.N.mul_inv_cancel, S.incG_one, G.mul_one], b.symm⟩

lemma balExact {p q} (h : Quot.mk (BalancedRel S) p = Quot.mk _ q) : R S p q := by
  let s : Setoid (G.carrier × S.Y.carrier) := ⟨BalancedRel S, by
    refine ⟨fun a => (rel S a a).mpr ⟨S.N.one, by rw [S.incG_one, G.mul_one], S.Y.one_act _⟩, ?_, ?_⟩
    · rintro a b ⟨n, u, v⟩
      exact (rel S b a).mpr ⟨S.N.inv n, u, by rw [v, ← S.Y.mul_act, S.N.inv_mul_cancel, S.Y.one_act]⟩
    · intro a b c h k
      obtain ⟨n, u, v⟩ := (rel S a b).mp h
      obtain ⟨m, w, t⟩ := (rel S b c).mp k
      exact (rel S a c).mpr ⟨S.N.mul m n, by rw [u, w, G.mul_assoc, S.incG_mul],
        by rw [S.Y.mul_act, v, t]⟩⟩
  exact (rel S p q).mp (@Quotient.exact _ s p q h)

lemma bal : IsBijective (balActionMap S) ↔ IsGroupoidEquiv S := by
  constructor
  · rintro ⟨i, s⟩
    refine ⟨faithful S, ?_, ?_⟩
    · intro y z f
      obtain ⟨n, a, b⟩ := balExact S (i (Quot.mk _ (f.val, y)) (Quot.mk _ (G.one, z))
        (f.property.trans (X.one_act _).symm))
      change f.val = G.mul G.one (S.incG n) at a
      rw [G.one_mul] at a
      exact ⟨⟨n, b⟩, Subtype.ext a.symm⟩
    · intro x
      obtain ⟨⟨g, y⟩, h⟩ := s x
      exact ⟨y, ⟨⟨g, h⟩⟩⟩
  · intro e
    constructor
    · rintro ⟨g, y⟩ ⟨k, z⟩ h
      change X.act g (S.incX y) = X.act k (S.incX z) at h
      have a : X.act (G.mul (G.inv k) g) (S.incX y) = S.incX z := by
        rw [X.mul_act, h, ← X.mul_act, G.inv_mul_cancel, X.one_act]
      obtain ⟨f, hf⟩ := e.2.1 y z ⟨_, a⟩
      have b : S.incG f.val = G.mul (G.inv k) g := congrArg Subtype.val hf
      apply Quot.sound
      refine (rel S _ _).mpr ⟨f.val, ?_, f.property⟩
      change g = G.mul k (S.incG f.val)
      rw [b, ← G.mul_assoc, G.mul_inv_cancel, G.one_mul]
    · intro x
      obtain ⟨y, ⟨f⟩⟩ := e.2.2 x
      exact ⟨Quot.mk _ (f.val, y), f.property⟩

namespace M
variable (K : BaseField)

instance : Zero K.carrier := ⟨K.zero⟩
instance : One K.carrier := ⟨K.one⟩
instance : Add K.carrier := ⟨K.add⟩
instance : Neg K.carrier := ⟨K.neg⟩
instance : Mul K.carrier := ⟨K.mul⟩
instance ringK : CommRing K.carrier where
  zero := K.zero
  one := K.one
  add := K.add
  mul := K.mul
  neg := K.neg
  add_assoc := K.add_assoc
  add_comm := K.add_comm
  zero_add := K.zero_add
  add_zero a := (K.add_comm a K.zero).trans (K.zero_add a)
  neg_add_cancel := K.add_left_neg
  mul_assoc := K.mul_assoc
  mul_comm := K.mul_comm
  one_mul := K.one_mul
  mul_one a := (K.mul_comm a K.one).trans (K.one_mul a)
  left_distrib := K.left_distrib
  right_distrib a b c := by
    change K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  zero_mul a := by
    have h := K.left_distrib a K.zero K.zero
    rw [K.zero_add] at h
    have t := congrArg (K.add (K.neg (K.mul a K.zero))) h
    rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at t
    exact (K.mul_comm _ _).trans t.symm
  mul_zero a := by
    have h := K.left_distrib a K.zero K.zero
    rw [K.zero_add] at h
    have t := congrArg (K.add (K.neg (K.mul a K.zero))) h
    rw [K.add_left_neg, ← K.add_assoc, K.add_left_neg, K.zero_add] at t
    exact t.symm
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma mm (A B : Mat2 K) : matMul K A B =
    ⟨A.a * B.a + A.b * B.c, A.a * B.b + A.b * B.d,
     A.c * B.a + A.d * B.c, A.c * B.b + A.d * B.d⟩ := rfl
lemma det (A : Mat2 K) : matDet K A = A.a * A.d - A.b * A.c := sub_eq_add_neg _ _ |>.symm
lemma unitM : matOne K = ⟨1, 0, 0, 1⟩ := rfl
lemma diag (a b : K.carrier) : matDiag K a b = ⟨a, 0, 0, b⟩ := rfl
lemma ext {A B : Mat2 K} (a : A.a = B.a) (b : A.b = B.b)
    (c : A.c = B.c) (d : A.d = B.d) : A = B := by
  cases A; cases B; congr
lemma assoc (A B C : Mat2 K) :
    matMul K (matMul K A B) C = matMul K A (matMul K B C) := by
  apply ext <;> simp only [mm] <;> ring

lemma left (A : Mat2 K) : matMul K (matOne K) A = A := by
  apply ext <;> simp [mm, unitM]
lemma right (A : Mat2 K) : matMul K A (matOne K) = A := by
  apply ext <;> simp [mm, unitM]

abbrev U := { A : Mat2 K // matDet K A ≠ K.zero }
def I : U K := ⟨matOne K, by
  change matDet K (matOne K) ≠ 0
  simpa [det, unitM] using (show (1 : K.carrier) ≠ 0 from Ne.symm K.zero_ne_one)⟩

lemma cancel (a x y : K.carrier) (ha : a ≠ 0) (h : a * x = a * y) : x = y := by
  have t : a * K.inv a = 1 := K.mul_inv_cancel _ ha
  calc
    x = a * K.inv a * x := by rw [t, one_mul]
    _ = K.inv a * (a * x) := by ring
    _ = K.inv a * (a * y) := by rw [h]
    _ = a * K.inv a * y := by ring
    _ = y := by rw [t, one_mul]

lemma dm (A B : Mat2 K) : matDet K (matMul K A B) = matDet K A * matDet K B := by
  simp only [det, mm]
  ring

def prod (A B : U K) : U K := ⟨matMul K A.val B.val, by
  intro h
  rw [dm] at h
  exact B.property (cancel K _ _ 0 A.property (h.trans (mul_zero _).symm))⟩

def adj (A : U K) : Mat2 K :=
  let t := K.inv (matDet K A.val)
  ⟨A.val.d * t, -A.val.b * t, -A.val.c * t, A.val.a * t⟩

lemma inverses (A : U K) :
    matMul K (adj K A) A.val = matOne K ∧ matMul K A.val (adj K A) = matOne K := by
  have h : (A.val.a * A.val.d - A.val.b * A.val.c) *
      K.inv (A.val.a * A.val.d - A.val.b * A.val.c) = 1 := by
    rw [← det]
    exact K.mul_inv_cancel _ A.property
  constructor <;> apply ext <;> simp only [adj, mm, unitM, det] <;> first | ring1 | linear_combination h

def inverse (A : U K) : U K := ⟨adj K A, by
  intro h
  apply (I K).property
  change matDet K (matOne K) = 0
  rw [← (inverses K A).1, dm, h]
  exact zero_mul _⟩

def general : SimpleGroup where
  carrier := U K
  one := I K
  mul := prod K
  inv := inverse K
  mul_assoc _ _ _ := Subtype.ext (assoc K _ _ _)
  one_mul _ := Subtype.ext (left K _)
  mul_one _ := Subtype.ext (right K _)
  inv_mul_cancel A := Subtype.ext (inverses K A).1
  mul_inv_cancel A := Subtype.ext (inverses K A).2

abbrev N := { A : U K // IsMonomial K A.val }
lemma mono (A : Mat2 K) : IsMonomial K A ↔
    (A.b = 0 ∧ A.c = 0) ∨ (A.a = 0 ∧ A.d = 0) := Iff.rfl

def mon : SimpleGroup where
  carrier := N K
  one := ⟨I K, Or.inl ⟨rfl, rfl⟩⟩
  mul A B := ⟨prod K A.val B.val, by
    rw [mono]
    rcases (mono K _).mp A.property with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases (mono K _).mp B.property with ⟨c,d⟩|⟨c,d⟩ <;>
      simp [prod, mm, a,b,c,d]⟩
  inv A := ⟨inverse K A.val, by
    rw [mono]
    rcases (mono K _).mp A.property with ⟨a,b⟩|⟨a,b⟩ <;>
      simp [inverse, adj, a,b]⟩
  mul_assoc _ _ _ := Subtype.ext (Subtype.ext (assoc K _ _ _))
  one_mul _ := Subtype.ext (Subtype.ext (left K _))
  mul_one _ := Subtype.ext (Subtype.ext (right K _))
  inv_mul_cancel A := Subtype.ext (Subtype.ext (inverses K A.val).1)
  mul_inv_cancel A := Subtype.ext (Subtype.ext (inverses K A.val).2)

abbrev V := { M : Mat2 K // ∃ (P : U K) (a b : K.carrier),
  a ≠ b ∧ matMul K M P.val = matMul K P.val (matDiag K a b) }

lemma unique (P : U K) (A B : Mat2 K)
    (h : matMul K A P.val = matMul K B P.val) : A = B := by
  have t := congrArg (fun C => matMul K C (adj K P)) h
  change matMul K (matMul K A P.val) _ = matMul K (matMul K B P.val) _ at t
  rwa [assoc, assoc, (inverses K P).2, right, right] at t

def conjM (P : U K) (A : Mat2 K) := matMul K (matMul K P.val A) (adj K P)

lemma intertwine (P : U K) (A : Mat2 K) :
    matMul K (conjM K P A) P.val = matMul K P.val A := by
  rw [conjM, assoc, (inverses K P).1, right]

def act (P : U K) (A : V K) : V K := ⟨conjM K P A.val, by
  obtain ⟨Q,a,b,h,t⟩ := A.property
  refine ⟨prod K P Q,a,b,h,?_⟩
  simp only [prod]
  rw [← assoc, intertwine, assoc, t, assoc]⟩

def space : GroupAction (general K) where
  carrier := V K
  act := act K
  one_act A := by
    apply Subtype.ext
    apply unique K (I K)
    change matMul K (conjM K (I K) A.val) _ = _
    rw [intertwine]
    exact (left K _).trans (right K _).symm
  mul_act P Q A := by
    apply Subtype.ext
    apply unique K (prod K P Q)
    change matMul K (conjM K (prod K P Q) A.val) _ =
      matMul K (conjM K P (conjM K Q A.val)) _
    rw [intertwine]
    simp only [prod]
    rw [assoc, ← assoc K (conjM K P _) P.val, intertwine K P, assoc, intertwine K Q]

abbrev D := { p : K.carrier × K.carrier // p.1 ≠ p.2 }
def emb (p : D K) : V K :=
  ⟨matDiag K p.val.1 p.val.2, I K, _, _, p.property, (right K _).trans (left K _).symm⟩

lemma inj (p q : D K) (h : emb K p = emb K q) : p = q :=
  Subtype.ext (Prod.ext (congrArg (fun x : V K => x.val.a) h)
    (congrArg (fun x : V K => x.val.d) h))

lemma stable (P : N K) (p : D K) : ∃ q, emb K q = act K P.val (emb K p) := by
  rcases (mono K _).mp P.property with ⟨a,b⟩|⟨a,b⟩
  · refine ⟨p, Subtype.ext (unique K P.val _ _ ?_)⟩
    simp only [act, intertwine, emb]
    apply ext <;> simp [mm, diag, a,b, mul_comm]
  · refine ⟨⟨(p.val.2,p.val.1), Ne.symm p.property⟩, Subtype.ext (unique K P.val _ _ ?_)⟩
    simp only [act, intertwine, emb]
    apply ext <;> simp [mm, diag, a,b, mul_comm]

noncomputable def torus : GroupAction (mon K) where
  carrier := D K
  act P p := Classical.choose (stable K P p)
  one_act p := inj K _ _ ((Classical.choose_spec (stable K (mon K).one p)).trans
    ((space K).one_act (emb K p)))
  mul_act P Q p := by
    apply inj K
    rw [Classical.choose_spec (stable K ((mon K).mul P Q) p),
      Classical.choose_spec (stable K P _), Classical.choose_spec (stable K Q p)]
    exact (space K).mul_act P.val Q.val (emb K p)

noncomputable def sub : SubAction (general K) (space K) where
  N := mon K
  Y := torus K
  incG P := P.val
  incG_inj _ _ := Subtype.ext
  incG_one := rfl
  incG_mul _ _ := rfl
  incX := emb K
  incX_inj := inj K
  equivar P p := Classical.choose_spec (stable K P p)

lemma normal (P : U K) (p q : D K)
    (h : act K P (emb K p) = emb K q) : IsMonomial K P.val := by
  have t := intertwine K P (emb K p).val
  change matMul K (act K P (emb K p)).val _ = _ at t
  rw [h] at t
  have eqn (x u v : K.carrier) (e : u * x = x * v) (hx : x ≠ 0) : u = v :=
    cancel K x _ _ hx ((mul_comm _ _).trans e)
  have a := congrArg Mat2.a t
  have b := congrArg Mat2.b t
  have c := congrArg Mat2.c t
  have d := congrArg Mat2.d t
  simp [mm, emb, diag] at a b c d
  rw [mono]
  by_cases ha : P.val.a = 0
  · right
    refine ⟨ha, ?_⟩
    by_contra hd
    have hb : P.val.b ≠ 0 := by
      intro hb
      apply P.property
      change matDet K P.val = 0
      simp [det, ha, hb]
    exact q.property ((eqn _ _ _ b hb).trans (eqn _ _ _ d hd).symm)
  · left
    constructor
    · by_contra hb
      exact p.property ((eqn _ _ _ a ha).symm.trans (eqn _ _ _ b hb))
    · by_contra hc
      exact q.property ((eqn _ _ _ a ha).trans (eqn _ _ _ c hc).symm)

lemma equiv : IsGroupoidEquiv (sub K) := by
  refine ⟨faithful _, ?_, ?_⟩
  · intro p q f
    let n : (sub K).N.carrier := (⟨f.val, normal K f.val p q f.property⟩ : N K)
    have h : (sub K).Y.act n p = q := by
      apply (sub K).incX_inj
      rw [(sub K).equivar]
      exact f.property
    exact ⟨⟨n,h⟩, Subtype.ext rfl⟩
  · intro A
    obtain ⟨P,a,b,h,t⟩ := (show V K from A).property
    let p : D K := ⟨(a,b),h⟩
    refine ⟨p, ⟨⟨P, ?_⟩⟩⟩
    exact Subtype.ext (unique K P _ _ ((intertwine K P (emb K p).val).trans t.symm))

end M

def small : SimpleGroup :=
  ⟨Unit, (), fun _ _ => (), id, by intros; rfl, by intros; rfl, by intros; rfl,
    by intros; rfl, by intros; rfl⟩

def two : SimpleGroup :=
  ⟨Bool, false, Bool.xor, id, by decide, by decide, by decide, by decide, by decide⟩

def trivialAct (H : SimpleGroup) (A : Type) : GroupAction H :=
  ⟨A, fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩

def point (H : SimpleGroup) (A : Type) (a : A) : SubAction H (trivialAct H A) where
  N := small
  Y := trivialAct small Unit
  incG _ := H.one
  incG_inj _ _ _ := rfl
  incG_one := rfl
  incG_mul _ _ := (H.one_mul _).symm
  incX _ := a
  incX_inj _ _ _ := rfl
  equivar _ _ := rfl

lemma firstEx : IsBijective (orbitMap (point two Unit ())) ∧
    ¬ InertiaIso (point two Unit ()) := by
  constructor
  · constructor
    · rintro ⟨x⟩ ⟨y⟩ _
      rfl
    · rintro ⟨x⟩
      exact ⟨Quot.mk _ (), rfl⟩
  · intro h
    obtain ⟨f,hf⟩ := (h ()).2 ⟨true,rfl⟩
    have t : false = true := congrArg Subtype.val hf
    cases t

lemma secondEx : InertiaIso (point small Bool false) ∧
    ¬ IsBijective (orbitMap (point small Bool false)) := by
  constructor
  · intro y
    exact ⟨faithful _ _ _, fun f => ⟨⟨(),rfl⟩, Subtype.ext rfl⟩⟩
  · intro h
    obtain ⟨⟨y⟩,hy⟩ := h.2 (Quot.mk _ true)
    obtain ⟨g,hg⟩ := orb (G := small) (X := trivialAct small Bool) (x := false) (y := true) hy
    cases (show false = true from hg)

lemma failBoth (h : ¬ (IsBijective (orbitMap S) ∧ InertiaIso S)) :
    ¬ IsGroupoidEquiv S ∧ ¬ IsBijective (balActionMap S) :=
  ⟨fun e => h ((coarse S).mp e), fun b => h ((coarse S).mp ((bal S).mp b))⟩

lemma ident {A : Type} : IsBijective (fun x : A => x) :=
  ⟨fun _ _ h => h, fun x => ⟨x,rfl⟩⟩

end Aux120550

open Aux120550

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_120550.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G X S
    refine ⟨coarse S, (bal S).trans (coarse S), ?_⟩
    rintro h ⟨g,y⟩
    exact X.mul_act h g (S.incX y)
  · intro G H X Z S T φ h k
    have e := (coarse S).mpr h
    have f := (coarse T).mpr k
    refine ⟨e, f, (bal S).mpr e, (bal T).mpr f, ?_⟩
    rintro ⟨g,y⟩
    exact (φ.actX g (S.incX y)).trans (congrArg (Z.act (φ.mapG g)) (φ.commX y))
  · intro K
    have e := M.equiv K
    have h := (coarse _).mp e
    exact ⟨M.general K, M.space K, M.sub K, fun x => x, fun x => x, fun x => x,
      fun x => x, ident, ident, ident, ident, rfl, fun _ _ => rfl,
      fun P A => M.intertwine K P A.val, fun _ => rfl, fun _ => rfl,
      h.1, h.2, e, (bal _).mpr e⟩
  · exact ⟨two, trivialAct two Unit, point two Unit (), firstEx.1, firstEx.2,
      failBoth _ (fun h => firstEx.2 h.2)⟩
  · exact ⟨small, trivialAct small Bool, point small Bool false, secondEx.1, secondEx.2,
      failBoth _ (fun h => secondEx.2 h.1)⟩
