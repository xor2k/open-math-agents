import OMAStatements.S_mo_324155
import Mathlib.Algebra.Group.End

open OMA.S_mo_324155
namespace FHProof

def points : Nat → Type
  | 0 => Empty
  | n+1 => Bool ⊕ points n

def perms (X : Type) : Grp where
  Carrier := Equiv.Perm X
  mul := (· * ·)
  one := 1
  inv := (·⁻¹)
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  inv_mul := inv_mul_cancel
  mul_inv := mul_inv_cancel

def flipBit (b : Bool) : Equiv.Perm Bool :=
  ⟨xor b, xor b, by intro x; cases b <;> cases x <;> rfl,
    by intro x; cases b <;> cases x <;> rfl⟩

def exchange (X : Type) : Bool ⊕ (Bool ⊕ X) → Bool ⊕ (Bool ⊕ X)
  | .inl b => .inr (.inl b)
  | .inr (.inl b) => .inl b
  | .inr (.inr x) => .inr (.inr x)

def turn (X : Type) : Equiv.Perm (Bool ⊕ (Bool ⊕ X)) :=
  have h : Function.Involutive (exchange X) := by
    rintro (b | b | x) <;> rfl
  ⟨_, _, h, h⟩

def O (n : Nat) := grpProd Z2 (perms (points n))

def block (n : Nat) (a : (O n).Carrier) (b : Z2.Carrier) : (O (n+1)).Carrier :=
  ⟨Z2.mul a.1 b, Equiv.Perm.sumCongr (flipBit b) (show Equiv.Perm (points n) from a.2)⟩

lemma bm (n) (a c : (O n).Carrier) (b e : Z2.Carrier) :
    block n ((O n).mul a c) (Z2.mul b e) =
      (O (n+1)).mul (block n a b) (block n c e) := by
  apply Prod.ext
  · change Z2.mul (Z2.mul a.1 c.1) (Z2.mul b e) =
      Z2.mul (Z2.mul a.1 b) (Z2.mul c.1 e)
    cases a.1 <;> cases c.1 <;> cases b <;> cases e <;> rfl
  · apply Equiv.ext
    change ∀ x : Bool ⊕ points n, _
    rintro (x | x)
    · cases x <;> cases b <;> cases e <;> rfl
    · rfl

lemma bo (n) : block n (O n).one false = (O (n+1)).one := by
  refine Prod.ext rfl ?_
  apply Equiv.ext
  rintro (x | x)
  · cases x <;> rfl
  · rfl

lemma bi (n) (a : (O n).Carrier) (b : Z2.Carrier) :
    block n ((O n).inv a) b = (O (n+1)).inv (block n a b) := by
  refine Prod.ext rfl ?_
  apply Equiv.ext
  rintro (x | x) <;> rfl

def system : OrthSystem where
  O := O
  det _ := ⟨Prod.fst, fun _ _ => rfl, rfl, fun _ => rfl⟩
  stab n := ⟨fun a => block n a false, fun a c => bm n a c false false,
    bo n, fun a => bi n a false⟩
  det_stab _ a := Z2.mul_one a.1
  blockDiag := block
  blockDiag_false _ _ := rfl
  blockDiag_mul := bm
  blockDiag_one := bo
  blockDiag_inv := bi
  blockDiag_det _ _ _ := rfl
  blockDiag_inj n a c b e h := by
    have p : Equiv.Perm.sumCongr (flipBit b) (show Equiv.Perm (points n) from a.2) =
        Equiv.Perm.sumCongr (flipBit e) (show Equiv.Perm (points n) from c.2) :=
      congrArg Prod.snd h
    have q := DFunLike.congr_fun p (.inl false)
    have t : b = e := by
      change Sum.inl (Z2.mul b false) = (Sum.inl (Z2.mul e false) : Bool ⊕ points n) at q
      exact (Z2.mul_one b).symm.trans ((Sum.inl.inj q).trans (Z2.mul_one e))
    subst e
    refine ⟨Prod.ext ?_ ?_, rfl⟩
    · have u : Z2.mul a.1 b = Z2.mul c.1 b := congrArg Prod.fst h
      generalize a.1 = x, c.1 = y at *
      cases x <;> cases y <;> cases b <;> first | rfl | cases u
    · apply Equiv.ext
      intro x
      exact Sum.inr.inj (DFunLike.congr_fun p (.inr x))
  rot n := (false, turn (points n))
  det_rot _ := rfl
  rot_conj_blockDiag n a b := by
    apply Prod.ext
    · change Z2.mul false (Z2.mul (Z2.mul (Z2.mul a.1 b) false) false) =
        Z2.mul (Z2.mul a.1 false) b
      cases a.1 <;> cases b <;> rfl
    · apply Equiv.ext
      rintro (x | x | x)
      · rfl
      · rfl
      · rfl

lemma middle {A B C D E F G H : Grp}
    (a : GrpHom A B) (b : GrpHom B C) (c : GrpHom C D)
    (e : GrpHom E F) (f : GrpHom F G) (g : GrpHom G H)
    (i : GrpHom A E) (j : GrpHom B F) (k : GrpHom C G) (l : GrpHom D H)
    (ab : IsExactAt a b) (bc : IsExactAt b c)
    (ef : IsExactAt e f) (fg : IsExactAt f g)
    (p : ∀ x, j.toFun (a.toFun x) = e.toFun (i.toFun x))
    (q : ∀ x, k.toFun (b.toFun x) = f.toFun (j.toFun x))
    (r : ∀ x, l.toFun (c.toFun x) = g.toFun (k.toFun x))
    (hi : IsSurjective i) (hj : IsGrpIso j) (hl : IsInjective l)
    (lift : ∀ y, ∃ x, l.toFun (c.toFun x) = g.toFun y) : IsGrpIso k := by
  have ker (x) (hx : k.toFun x = G.one) : x = C.one := by
    have hc : c.toFun x = D.one := hl _ _ (by rw [r, hx, g.map_one, l.map_one])
    obtain ⟨z, rfl⟩ := (bc x).mp hc
    rw [q] at hx
    obtain ⟨w, hw⟩ := (ef _).mp hx
    obtain ⟨v, rfl⟩ := hi w
    exact (ab z).mpr ⟨v, hj.1 _ _ ((p v).trans hw)⟩
  constructor
  · intro x y h
    have t : C.mul x (C.inv y) = C.one :=
      ker _ (by rw [k.map_mul, k.map_inv, h, G.mul_inv])
    have u := congrArg (fun z => C.mul z y) t
    rwa [C.mul_assoc, C.inv_mul, C.mul_one, C.one_mul] at u
  · intro y
    obtain ⟨x, hx⟩ := lift y
    rw [r] at hx
    have t : g.toFun (G.mul y (G.inv (k.toFun x))) = H.one := by
      rw [g.map_mul, g.map_inv, hx, H.mul_inv]
    obtain ⟨w, hw⟩ := (fg _).mp t
    obtain ⟨v, rfl⟩ := hj.2 w
    exact ⟨C.mul (b.toFun v) x, by
      rw [k.map_mul, q, hw, G.mul_assoc, G.inv_mul, G.mul_one]⟩

def identity (A : Grp) : GrpHom A A := ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩

lemma weak (S : OrthSystem) (C : ClassifyingSpaceSystem S) : IsWeakEquiv C C.BPhi := by
  intro n
  refine middle _ _ _ _ _ _ (identity _) (C.shift_BSO n) _ (identity _)
    (C.exact_prod_1 n) (C.exact_prod_2 n) (C.exact_BE_1 n) (C.exact_BE_2 n)
    (C.comm_conn n) (C.comm_incl n) (fun x => (C.comm_proj n x).symm)
    (fun x => ⟨x, rfl⟩) (C.shift_BSO_iso n) (fun _ _ h => h) ?_
  intro y
  cases n with
  | zero => exact C.surj_proj_prod_0 _
  | succ n =>
    apply (C.exact_prod_3 n _).mp
    apply (C.shift_BSO_iso n).1
    rw [C.comm_conn, GrpHom.map_one]
    exact (C.exact_BE_3 n _).mpr ⟨y, rfl⟩

def back (D : SeqGrpSys) : SeqColim (shiftSeqSys D) → SeqColim D :=
  Quot.lift (fun p => Quot.mk (SeqColimStep D) ⟨p.1+1, p.2⟩) (by
    intro x y h
    cases h with
    | step n a => exact Quot.sound (SeqColimStep.step (D := D) (n+1) a))

lemma left (D : SeqGrpSys) (x : SeqColim D) : back D (seqColimShift D x) = x := by
  refine Quot.inductionOn x ?_
  rintro ⟨n, a⟩
  exact (Quot.sound (SeqColimStep.step (D := D) n a)).symm

end FHProof
open FHProof

theorem OMA.solution : type_of% @OMA.S_mo_324155.main := by
  refine ⟨?_, ⟨FHProof.system⟩, ⟨?_, ?_, weak⟩, ?_, ?_, ?_⟩
  · intro S d
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, fun _ _ => rfl, ?_⟩
    · intro a b h
      have t : inclZ2Z4.toFun a = inclZ2Z4.toFun b :=
        congrArg (projZ4_FH S d).toFun h
      cases a <;> cases b <;> first | rfl | cases t
    · intro A
      have t : ∃ j, (S.det d).toFun A = sqZ4.toFun j := by
        cases (S.det d).toFun A
        · exact ⟨Z4Elem.e0, rfl⟩
        · exact ⟨Z4Elem.e1, rfl⟩
      obtain ⟨j, hj⟩ := t
      exact ⟨⟨(A, j), hj⟩, rfl⟩
    · rintro ⟨⟨A, j⟩, hj⟩
      constructor
      · intro h
        change A = (S.O d).one at h
        change (S.det d).toFun A = sqZ4.toFun j at hj
        subst A
        rw [GrpHom.map_one] at hj
        cases j
        · exact ⟨false, rfl⟩
        · cases hj
        · exact ⟨true, rfl⟩
        · cases hj
      · rintro ⟨a, h⟩
        exact (congrArg (projO_FH S d).toFun h).symm
    · intro hd
      refine ⟨?_, ?_, ?_⟩
      · intro a b h
        exact Subtype.ext (congrArg (projO_FH S d).toFun h)
      · intro j
        cases d with
        | zero => exact False.elim (Nat.not_succ_le_zero _ hd)
        | succ n => exact ⟨(phiFH S n).toFun ((SO S n).one, j), rfl⟩
      · rintro ⟨⟨A, j⟩, hj⟩
        constructor
        · intro h
          change j = Z4.one at h
          subst j
          exact ⟨⟨A, hj⟩, rfl⟩
        · rintro ⟨a, h⟩
          exact (congrArg (projZ4_FH S d).toFun h).symm
    · rintro ⟨a, j⟩ ⟨b, k⟩ h
      have t := S.blockDiag_inj d a.1 b.1 (sqZ4.toFun j) (sqZ4.toFun k)
        (congrArg (projO_FH S (d+1)).toFun h)
      exact Prod.ext (Subtype.ext t.1) (congrArg (projZ4_FH S (d+1)).toFun h)
    · intro a j
      refine Subtype.ext (Prod.ext (S.rot_conj_blockDiag d a.1 (sqZ4.toFun j)) ?_)
      cases j <;> rfl
  · intro D
    constructor
    · intro x y h
      exact (left D x).symm.trans ((congrArg (back D) h).trans (left D y))
    · intro y
      refine ⟨back D y, Quot.inductionOn y ?_⟩
      rintro ⟨n, a⟩
      exact (Quot.sound (SeqColimStep.step (D := shiftSeqSys D) n a)).symm
  · intro A B C D E F G H I J a b c d e f g h i j k l m
      ab bc cd ef fg gh p q r s hi hj hl hm
    refine middle a b c e f g i j k l ab bc ef fg p q r hi hj hl.1 ?_
    intro y
    obtain ⟨z, hz⟩ := hl.2 (g.toFun y)
    have t : d.toFun z = E.one := by
      apply hm
      rw [s, hz, m.map_one]
      exact (gh _).mpr ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := (cd _).mp t
    exact ⟨x, by rw [hx, hz]⟩
  · intro S C T
    have u := T.thom_weakEquiv T.inv_BSO T.V_SO T.inv_BSO_weakEquiv
    rw [T.pullback_inv_BSO] at u
    have v := T.thom_weakEquiv C.BPhi (T.negBundle T.V_E) (weak S C)
    rw [T.pullback_BPhi_negV] at v
    have w := T.equiv_trans (T.equiv_symm v)
      (T.thom_extSum (T.negBundle T.V_SO) (T.addTriv1 (T.negBundle T.sigma)))
    exact ⟨u, w, T.equiv_trans w (T.smash_congr u (T.equiv_refl _)),
      T.equiv_trans w (T.smash_congr u (T.thom_addTriv1 _))⟩
  · refine ⟨fun j => match (show Z4Elem from j) with
      | .e0 | .e1 => false
      | .e2 | .e3 => true, ?_⟩
    intro x y
    cases x <;> cases y <;> rfl
  · rintro ⟨c, h⟩
    have p := h false false
    have q := h true true
    change xor (xor (c false) (c false)) (c false) = false at p
    change xor (xor (c true) (c true)) (c false) = true at q
    cases h₀ : c false
    · rw [h₀] at q
      cases h₁ : c true <;> rw [h₁] at q <;> cases q
    · rw [h₀] at p
      cases p
