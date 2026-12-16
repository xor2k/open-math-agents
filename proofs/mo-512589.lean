import OMAStatements.S_mo_512589
import Mathlib

open OMA.S_mo_512589

namespace Coherence

variable {G : Grpd} {A B C : G.Obj}

lemma cancel (g : G.Hom B C) {f h : G.Hom A B}
    (e : G.comp g f = G.comp g h) : f = h := by
  have t := congrArg (G.comp (G.inv g)) e
  simpa only [← G.comp_assoc, G.inv_comp, G.id_comp] using t

lemma cancelR (g : G.Hom A B) {f h : G.Hom B C}
    (e : G.comp f g = G.comp h g) : f = h := by
  have t := congrArg (fun k => G.comp k (G.inv g)) e
  simpa only [G.comp_assoc, G.comp_inv, G.comp_id] using t

variable (M : MonGrpd)

lemma leftTensor (X Y : M.grpd.Obj) :
    M.grpd.comp (M.leftUnitor (M.tensorObj X Y)) (M.assoc M.unit X Y) =
      M.tensorHom (M.leftUnitor X) (M.grpd.id Y) := by
  let U := M.unit
  have p := congrArg (M.grpd.comp (M.tensorHom (M.grpd.id U)
    (M.leftUnitor (M.tensorObj X Y)))) (M.pentagon U U X Y)
  rw [← M.grpd.comp_assoc, ← M.tensor_comp, M.grpd.id_comp,
    ← M.grpd.comp_assoc _ (M.assoc U U _), M.triangle,
    ← M.tensor_id X Y, ← M.assoc_nat] at p
  have q := M.assoc_nat (M.grpd.id U) (M.leftUnitor X) (M.grpd.id Y)
  have r := M.tensor_comp (M.tensorHom (M.grpd.id U) (M.leftUnitor X))
    (M.assoc U U X) (M.grpd.id Y) (M.grpd.id Y)
  rw [M.triangle, M.grpd.id_comp] at r
  rw [r, ← M.grpd.comp_assoc (M.assoc U X Y), q, M.grpd.comp_assoc] at p
  have h := cancelR _ p
  apply cancelR (M.leftUnitor _)
  rw [← M.leftUnitor_nat, ← M.leftUnitor_nat, h]

variable (S : SymMonGrpd)

lemma unitB (X : S.mon.grpd.Obj) :
    S.mon.grpd.comp (S.mon.leftUnitor X) (S.braid X S.mon.unit) =
      S.mon.rightUnitor X := by
  let M := S.mon
  let U := M.unit
  have p := congrArg (M.grpd.comp (M.leftUnitor (M.tensorObj U X)))
    (S.hexagon1 X U U)
  rw [← M.grpd.comp_assoc, leftTensor, ← M.grpd.comp_assoc, ← S.braid_nat,
      M.grpd.comp_assoc, M.triangle, ← M.grpd.comp_assoc (M.leftUnitor _), M.leftUnitor_nat,
      M.grpd.comp_assoc, ← M.grpd.comp_assoc (M.leftUnitor _), leftTensor,
      ← M.tensor_comp, M.grpd.id_comp] at p
  have h := (cancel _ p).symm
  apply cancelR (M.rightUnitor _)
  rw [← M.rightUnitor_nat, ← M.rightUnitor_nat, h]

def fixed : C2FixedStr S.mon where
  tau :=
    { toGrpd := idGrpdFunctor S.mon.grpd
      mul_iso := fun X Y => S.braid Y X
      mul_nat := fun f g => S.braid_nat g f
      unit_iso := S.mon.grpd.id S.mon.unit
      assoc_compat := fun X Y Z => by
        dsimp only [idGrpdFunctor, MonGrpd.op]
        let M := S.mon
        apply cancelR (M.assoc Z Y X)
        apply cancel (S.braid X (M.tensorObj Y Z))
        apply cancel (M.assoc Y Z X)
        rw [← M.grpd.comp_assoc, ← M.grpd.comp_assoc, ← M.grpd.comp_assoc]
        rw [M.grpd.comp_assoc (M.assoc Y Z X), S.hexagon1]
        have t := S.braid_nat (M.grpd.id Z) (S.braid Y X)
        have u := M.tensor_comp (S.braid X Y) (S.braid Y X) (M.grpd.id Z) (M.grpd.id Z)
        rw [S.symm, M.grpd.id_comp, M.tensor_id] at u
        have v := M.tensor_comp (M.grpd.id Y) (M.grpd.id Y) (S.braid X Z) (S.braid Z X)
        rw [S.symm, M.grpd.id_comp, M.tensor_id] at v
        subst M
        rw [t]
        simp only [S.mon.grpd.comp_assoc, S.mon.grpd.inv_comp, S.mon.grpd.comp_id]
        rw [← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.braid X Y) _), ← u, S.mon.grpd.id_comp,
          S.hexagon1, ← S.mon.grpd.comp_assoc (S.mon.tensorHom (S.mon.grpd.id Y) _), ← v,
          S.mon.grpd.id_comp, ← S.mon.grpd.comp_assoc (S.braid X _), S.symm, S.mon.grpd.id_comp]
      left_unit_compat := fun X => by
        dsimp only [MonGrpd.op, idGrpdFunctor]
        rw [S.mon.tensor_id, S.mon.grpd.comp_id, unitB]
      right_unit_compat := fun X => by
        dsimp only [MonGrpd.op, idGrpdFunctor]
        rw [S.mon.tensor_id, S.mon.grpd.comp_id, ← unitB, S.mon.grpd.comp_assoc,
          S.symm, S.mon.grpd.comp_id] }
  tau_lifts_obj := fun _ => rfl
  tau_lifts_map := fun _ => rfl
  tau_invol_mul := fun X Y => by
    dsimp only [idGrpdFunctor, MonGrpd.op]
    erw [cast_eq]
    try erw [cast_eq]
    exact S.symm X Y
  tau_invol_unit := by
    dsimp only [idGrpdFunctor, MonGrpd.op]
    erw [cast_eq]
    try erw [cast_eq]
    exact S.mon.grpd.id_comp (S.mon.grpd.id S.mon.unit)

lemma xleft (a b c : Bool) : (a ^^ (b ^^ c)) = (b ^^ (a ^^ c)) := by
  cases a <;> cases b <;> cases c <;> rfl

lemma xdup (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  cases a <;> cases b <;> rfl

lemma solveX {a b c : Bool} (h : (a ^^ b) = c) : a = (c ^^ b) := by
  rw [← h, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

abbrev P := picardMonGrpd ZMod4 ZMod2

variable {S} (F : MonFunctor S.mon P)

def valF {X Y : S.mon.grpd.Obj} (f : S.mon.grpd.Hom X Y) : Bool :=
  (F.toGrpd.map f).2

def m (X Y : S.mon.grpd.Obj) : Bool := (F.mul_iso X Y).2

lemma tens {X Y Z W : S.mon.grpd.Obj} (f : S.mon.grpd.Hom X Y)
    (g : S.mon.grpd.Hom Z W) :
    valF F (S.mon.tensorHom f g) =
      (m F Y W ^^ (valF F f ^^ valF F g) ^^ m F X Z) := by
  apply solveX
  exact congrArg Prod.snd (F.mul_nat f g).symm

lemma ass (X Y Z : S.mon.grpd.Obj) :
    valF F (S.mon.assoc X Y Z) =
      (m F X (S.mon.tensorObj Y Z) ^^ m F Y Z ^^
       (m F (S.mon.tensorObj X Y) Z ^^ m F X Y)) := by
  have h := congrArg Prod.snd (F.assoc_compat X Y Z)
  dsimp only [P, picardMonGrpd, picardGrpd, ZMod2] at h
  simp only [Bool.xor_false, Bool.false_xor] at h
  exact solveX h

lemma compose {X Y Z : S.mon.grpd.Obj} (g : S.mon.grpd.Hom Y Z)
    (f : S.mon.grpd.Hom X Y) :
    valF F (S.mon.grpd.comp g f) = (valF F g ^^ valF F f) :=
  congrArg Prod.snd (F.toGrpd.map_comp g f)

lemma ident (X : S.mon.grpd.Obj) : valF F (S.mon.grpd.id X) = false :=
  congrArg Prod.snd (F.toGrpd.map_id X)

lemma doubled (X Y : S.mon.grpd.Obj) :
    valF F (S.braid X (S.mon.tensorObj Y Y)) =
      (m F X (S.mon.tensorObj Y Y) ^^ m F (S.mon.tensorObj Y Y) X) := by
  have h := congrArg (valF F) (S.hexagon1 X Y Y)
  simp only [compose, ass, tens, ident] at h
  rw [← Bool.xor_assoc, Bool.xor_comm _ (valF F _)] at h
  have t := solveX (solveX h)
  simpa only [Bool.xor_assoc, Bool.xor_comm, xleft, xdup, Bool.xor_self,
    Bool.xor_false, Bool.false_xor] using t

variable (E : C2FixedEquiv (fixed S) counterexampleC2)

def c (X : S.mon.grpd.Obj) : Bool := (E.compat.comp X).2

lemma cnat {X Y : S.mon.grpd.Obj} (f : S.mon.grpd.Hom X Y) : c E X = c E Y := by
  have h := congrArg Prod.snd (E.compat.nat f)
  change (c E Y ^^ valF E.equiv.toFun f) = (valF E.equiv.toFun f ^^ c E X) at h
  rw [Bool.xor_comm] at h
  exact (Bool.xor_right_inj.mp h).symm

lemma same {X Y : S.mon.grpd.Obj}
    (h : E.equiv.toFun.toGrpd.obj X = E.equiv.toFun.toGrpd.obj Y) : c E X = c E Y := by
  have f : P.grpd.Hom (E.equiv.toFun.toGrpd.obj X) (E.equiv.toFun.toGrpd.obj Y) :=
    (⟨h⟩, false)
  exact (cnat E (E.equiv.left_iso.comp X)).symm.trans
    ((cnat E (E.equiv.invFun.toGrpd.map f)).trans (cnat E (E.equiv.left_iso.comp Y)))

lemma diag (X Y : S.mon.grpd.Obj)
    (h : E.equiv.toFun.toGrpd.obj (S.mon.tensorObj Y Y) = E.equiv.toFun.toGrpd.obj X) :
    c E (S.mon.tensorObj (S.mon.tensorObj Y Y) X) =
    muZ4Z2 (E.equiv.toFun.toGrpd.obj X) (E.equiv.toFun.toGrpd.obj X) := by
  let D := S.mon.tensorObj Y Y
  let T := E.equiv.toFun
  have t := congrArg Prod.snd (E.compat.mul_compat D X)
  change (c E (S.mon.tensorObj D X) ^^ (m T D X ^^
      muZ4Z2 (T.toGrpd.obj D) (T.toGrpd.obj X))) =
    ((valF T (S.braid X D) ^^ m T X D) ^^ (c E X ^^ c E D)) at t
  change T.toGrpd.obj D = T.toGrpd.obj X at h
  rw [same E h, Bool.xor_self, Bool.xor_false, h, doubled T X Y] at t
  change (c E (S.mon.tensorObj D X) ^^ (m T D X ^^
      muZ4Z2 (T.toGrpd.obj X) (T.toGrpd.obj X))) =
    ((m T X D ^^ m T D X) ^^ m T X D) at t
  simpa only [Bool.xor_assoc, Bool.xor_comm, xleft, xdup, Bool.xor_self,
    Bool.xor_false, Bool.false_xor] using solveX t

include E in
lemma impossible : False := by
  let T := E.equiv.toFun
  let L : Fin 4 → S.mon.grpd.Obj := E.equiv.invFun.toGrpd.obj
  have sectionEq (i : Fin 4) : T.toGrpd.obj (L i) = i :=
    (E.equiv.right_iso.comp i).1.down
  have addEq (X Y : S.mon.grpd.Obj) : T.toGrpd.obj (S.mon.tensorObj X Y) =
      ZMod4.add (T.toGrpd.obj X) (T.toGrpd.obj Y) := (T.mul_iso X Y).1.down.symm
  have a : T.toGrpd.obj (S.mon.tensorObj (L 0) (L 0)) = T.toGrpd.obj (L 0) := by
    rw [addEq, sectionEq]
    rfl
  have b : T.toGrpd.obj (S.mon.tensorObj (L 1) (L 1)) = T.toGrpd.obj (L 2) := by
    rw [addEq, sectionEq, sectionEq]
    rfl
  have z := diag E _ _ a
  have w := diag E _ _ b
  have eq := same E (X := S.mon.tensorObj (S.mon.tensorObj (L 0) (L 0)) (L 0))
    (Y := S.mon.tensorObj (S.mon.tensorObj (L 1) (L 1)) (L 2)) (by
      change T.toGrpd.obj _ = T.toGrpd.obj _
      rw [addEq, addEq _ (L 2), a, b, sectionEq, sectionEq]
      rfl)
  rw [z, w] at eq
  change muZ4Z2 (T.toGrpd.obj (L 0)) _ = muZ4Z2 (T.toGrpd.obj (L 2)) _ at eq
  rw [sectionEq, sectionEq] at eq
  contradiction

lemma normalized (B : AbData) (x : B.carrier) (h : x = B.add x x) : x = B.zero := by
  have t := congrArg (B.add (B.neg x)) h
  rw [← B.add_assoc, B.add_left_neg, B.zero_add] at t
  exact t.symm

end Coherence

open Coherence

theorem OMA.solution : type_of% @OMA.S_mo_512589.main := by
  refine ⟨?_, ⟨fixed, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro M
    constructor
    · rintro ⟨t⟩ x y
      simpa only [t.lifts_id] using t.map_mul_op x y
    · intro h
      exact ⟨⟨id, rfl, h, fun _ => rfl, fun _ => rfl⟩⟩
  · intro S X Y
    erw [cast_eq]
    rfl
  · rintro S ⟨E⟩
    exact impossible E
  · rintro A B γ ⟨l, r, s⟩
    refine ⟨?_, ?_, ?_, s⟩
    · intro x y z
      rw [r, l, B.add_assoc, B.add_comm (γ x y)]
    · intro x
      apply normalized
      simpa only [A.zero_add] using l A.zero A.zero x
    · intro x
      apply normalized
      simpa only [A.zero_add] using r x A.zero A.zero
  · unfold IsAlt2Cocycle
    dsimp only [ZMod4, ZMod2]
    decide
  · intro γ f h
    by_contra! e
    have d (i j : Fin 4) (hij : ZMod4.add j j = i) : γ i i = false := by
      have t := h.2.1 i j j
      rw [hij] at t
      exact t.trans (Bool.xor_self _)
    have a := e 0 0
    have b := e 2 2
    rw [d 0 0 rfl, Bool.false_xor, xdup] at a
    rw [d 2 1 rfl, Bool.false_xor, xdup] at b
    exact Bool.false_ne_true (a.trans b.symm)
