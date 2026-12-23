import OMAStatements.S_mo_309398
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.GroupTheory.QuotientGroup.Defs

open OMA.S_mo_309398

namespace StackProof

instance groupOf (A : Grp) : Group A.carrier :=
  letI : Mul A.carrier := ⟨A.mul⟩
  letI : One A.carrier := ⟨A.one⟩
  letI : Inv A.carrier := ⟨A.inv⟩
  Group.ofLeftAxioms A.mul_assoc A.one_mul A.inv_mul

instance addOf (A : AbGrp) : AddGroup A.carrier :=
  letI : Add A.carrier := ⟨A.add⟩
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  AddGroup.ofLeftAxioms A.add_assoc A.zero_add
    (fun x => (A.add_comm _ _).trans (A.add_neg x))

def pack (A : Type) [Group A] : Grp :=
  ⟨A, 1, (· * ·), Inv.inv, mul_assoc, one_mul, inv_mul_cancel⟩

def boundary (X : CrossedMod) : X.H.carrier →* X.G.carrier where
  toFun := X.bd
  map_mul' := X.bd_mul
  map_one' := by
    have e : X.bd 1 = X.bd 1 * X.bd 1 :=
      (congrArg X.bd (one_mul (1 : X.H.carrier))).symm.trans (X.bd_mul _ _)
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)

instance normal (X : CrossedMod) : (boundary X).range.Normal :=
  ⟨by
    rintro _ ⟨h, rfl⟩ g
    exact ⟨X.act g h, X.equivar g h⟩⟩

abbrev bit : Grp :=
  ⟨Bool, false, Bool.xor, id, by decide, by decide, by decide⟩

instance pairDec (p : Bool × Bool → Prop) [DecidablePred p] :
    Decidable (∀ x, p x) :=
  decidable_of_iff (∀ a b : Bool, p (a, b)) ⟨fun h x => h x.1 x.2, fun h a b => h (a,b)⟩

def plus (x y : Bool × Bool) := (x.1 ^^ y.1, x.2 ^^ y.2)

abbrev pair : Grp :=
  ⟨Bool × Bool, (false, false), plus, id, by decide, by decide, by decide⟩

def flip (g : Bool) (x : Bool × Bool) := if g then x.swap else x

abbrev twisted : CrossedMod :=
  ⟨bit, pair, fun _ => false, by decide, flip, by decide, by decide,
    by decide, by decide, by decide⟩

abbrev vbit : AbGrp :=
  ⟨Bool, false, Bool.xor, id, by decide, by decide, by decide, by decide⟩

abbrev vpair : AbGrp :=
  ⟨Bool × Bool, (false, false), plus, id, by decide, by decide, by decide, by decide⟩

abbrev exampleRep : TwoRep twisted where
  V0 := vbit
  V1 := vpair
  R0 := ⟨fun _ v => v, by decide, by decide, by decide⟩
  R1 := ⟨flip, by decide, by decide, by decide⟩
  d := ⟨⟨fun _ => false, by decide⟩, by decide⟩
  s := fun h v => if (v : Bool) then h else (false, false)
  s_add := by decide
  d_s := by decide
  s_d := by decide
  s_mul := by decide
  s_equiv := by decide

end StackProof

open StackProof

theorem OMA.solution : type_of% @OMA.S_mo_309398.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X
    refine ⟨?_, fun g h => ⟨_, X.equivar g h⟩, ?_⟩
    · intro a b ha
      have e := X.peiffer a b
      rw [ha, X.act_one] at e
      change b = a * b * a⁻¹ at e
      exact (mul_inv_eq_iff_eq_mul.mp e.symm)
    · intro g h hh
      rw [X.equivar, hh]
      change g * 1 * g⁻¹ = 1
      rw [mul_one, mul_inv_cancel]
  · intro X
    let N := (boundary X).range
    let Q := pack (X.G.carrier ⧸ N)
    let q : X.G.carrier → Q.carrier := QuotientGroup.mk
    have sur : Function.Surjective q := QuotientGroup.mk_surjective
    have ker : ∀ g, q g = Q.one ↔ ∃ h, X.bd h = g :=
      fun g => QuotientGroup.eq_one_iff (N := N) g
    refine ⟨Q, q, fun _ _ => rfl, sur, ker, ?_, ?_, ?_⟩
    · intro V R
      let r := fun y => (sur y).choose
      have sec : ∀ y, q (r y) = y := fun y => (sur y).choose_spec
      let f := fun y => R.rep.rho (r y)
      have hf : ∀ g v, f (q g) v = R.rep.rho g v := by
        intro g v
        have he : g⁻¹ * r (q g) ∈ N :=
          (QuotientGroup.eq (s := N)).mp (sec (q g)).symm
        obtain ⟨h, hh⟩ := he
        change X.bd h = g⁻¹ * r (q g) at hh
        have hr : r (q g) = X.G.mul g (X.bd h) := by
          change r (q g) = g * X.bd h
          rw [hh, mul_inv_cancel_left]
        unfold f
        rw [hr, R.rep.rho_mul, R.triv_bd]
      refine ⟨⟨f, fun y => R.rep.rho_add (r y), ?_, ?_⟩, hf, ?_⟩
      · intro v
        exact (hf X.G.one v).trans (R.rep.rho_one v)
      · intro y z v
        obtain ⟨a, rfl⟩ := sur y
        obtain ⟨b, rfl⟩ := sur z
        change f (q (X.G.mul a b)) v = f (q a) (f (q b) v)
        rw [hf, hf, hf, R.rep.rho_mul]
      · intro S hs y v
        obtain ⟨g, rfl⟩ := sur y
        exact (hs g v).trans (hf g v).symm
    · intro V S
      let R : GrpRep X.G V :=
        ⟨fun g => S.rho (q g), fun g => S.rho_add (q g), S.rho_one,
          fun a b => S.rho_mul (q a) (q b)⟩
      refine ⟨⟨R, ?_⟩, fun _ _ => rfl⟩
      intro h v
      change S.rho (q (X.bd h)) v = v
      rw [(ker _).mpr ⟨h, rfl⟩, S.rho_one]
    · intro V W R S A B ha hb f
      constructor
      · intro h y v
        obtain ⟨g, rfl⟩ := sur y
        rw [ha, hb, h]
      · intro h g v
        rw [← ha, ← hb, h]
  · intro X T
    refine ⟨fun h v => ⟨_, T.d_s h v⟩, ?_, ?_, ?_, ?_, fun g a v _ => T.s_equiv g a v⟩
    · intro h v hv
      have z : T.s h T.V0.zero = T.V1.zero := by
        have e := T.s_add h T.V0.zero T.V0.zero
        rw [T.V0.zero_add] at e
        exact add_left_cancel (e.symm.trans (add_zero _).symm)
      have e := T.s_d h v
      rw [hv, z] at e
      exact add_right_cancel (e.symm.trans (T.V1.add_neg v).symm)
    · intro a v ha
      rw [T.d_s, ha, T.R0.rho_one, T.V0.add_neg]
    · intro a v ha
      rw [T.s_d, ha, T.R1.rho_one, T.V1.add_neg]
    · intro a b v _ hb
      rw [T.s_mul, hb, T.R0.rho_one]
  · intro X V R
    let U : AbGrp := ⟨Unit, (), fun _ _ => (), id, by intros; rfl,
      by intros; rfl, by intros; rfl, by intros; rfl⟩
    let S : GrpRep X.G U := ⟨fun _ x => x, by intros; rfl, by intros; rfl, by intros; rfl⟩
    have z (g) : R.rep.rho g V.zero = V.zero := by
      have e := R.rep.rho_add g V.zero V.zero
      rw [V.zero_add] at e
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    let d : RepHom S R.rep :=
      ⟨⟨fun _ => V.zero, fun _ _ => (V.zero_add _).symm⟩, fun g _ => (z g).symm⟩
    let T : TwoRep X :=
      ⟨V, U, R.rep, S, d, fun _ _ => U.zero, fun _ _ _ => rfl,
        fun h v => by
          change V.zero = V.add (R.rep.rho (X.bd h) v) (V.neg v)
          rw [R.triv_bd, V.add_neg],
        fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    exact ⟨T, id, fun _ _ e => e, fun y => ⟨y, rfl⟩, fun _ _ => rfl,
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  · exact ⟨twisted, exampleRep, ⟨true, by decide, by decide⟩,
      ⟨(true, false), by decide, rfl⟩, ⟨true, (true, false), rfl, by decide⟩,
      ⟨(true, false), true, rfl, by decide⟩, ⟨true, (true, false), rfl, by decide⟩⟩
