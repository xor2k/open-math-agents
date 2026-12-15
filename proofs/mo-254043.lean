import OMAStatements.S_mo_254043
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Coset.Card

namespace OMA.S_mo_254043.Helpers

private def group (G : AbGroup) : AddCommGroup G.Carrier := by
  let _ : Zero G.Carrier := ⟨G.zero⟩
  let _ : Add G.Carrier := ⟨G.add⟩
  let _ : Neg G.Carrier := ⟨G.neg⟩
  exact {
    add_assoc := G.add_assoc
    zero_add := G.zero_add
    add_zero := fun a => (G.add_comm a G.zero).trans (G.zero_add a)
    add_comm := G.add_comm
    neg_add_cancel := fun a => (G.add_comm (G.neg a) a).trans (G.add_neg a)
    nsmul := nsmulRec
    zsmul := zsmulRec }

private def subGroupOf {G : AbGroup} (H : Subgroup G) : AbGroup where
  Carrier := { x // H.mem x }
  zero := ⟨G.zero, H.zero_mem⟩
  add x y := ⟨G.add x.val y.val, H.add_mem x.property y.property⟩
  neg x := ⟨G.neg x.val, H.neg_mem x.property⟩
  add_comm a b := Subtype.ext (G.add_comm a.val b.val)
  add_assoc a b c := Subtype.ext (G.add_assoc a.val b.val c.val)
  zero_add a := Subtype.ext (G.zero_add a.val)
  add_neg a := Subtype.ext (G.add_neg a.val)

private def inter {G : AbGroup} (K D : Subgroup G) : Subgroup G where
  mem x := K.mem x ∧ D.mem x
  zero_mem := ⟨K.zero_mem, D.zero_mem⟩
  add_mem ha hb := ⟨K.add_mem ha.1 hb.1, D.add_mem ha.2 hb.2⟩
  neg_mem ha := ⟨K.neg_mem ha.1, D.neg_mem ha.2⟩

private def restrict {G : AbGroup} (D D' : Subgroup G) : Subgroup (subGroupOf D') where
  mem x := D.mem x.val
  zero_mem := D.zero_mem
  add_mem ha hb := D.add_mem ha hb
  neg_mem ha := D.neg_mem ha

private lemma relEquiv {G : AbGroup} (H : Subgroup G) : Equivalence (cosetRel G H) := by
  let _ : AddCommGroup G.Carrier := group G
  refine ⟨?_, ?_, ?_⟩
  · intro x
    change H.mem (x - x)
    rw [sub_self]
    exact H.zero_mem
  · intro x y h
    change H.mem (y - x)
    rw [← neg_sub]
    exact H.neg_mem h
  · intro x y z h k
    change H.mem (x - z)
    rw [← sub_add_sub_cancel x y z]
    exact H.add_mem h k

private lemma classZero {G : AbGroup} (H : Subgroup G) (a : G.Carrier) :
    Quot.mk (cosetRel G H) a = Quot.mk _ G.zero ↔ H.mem a := by
  let _ : AddCommGroup G.Carrier := group G
  have e : Quot.mk (cosetRel G H) a = Quot.mk _ G.zero ↔ cosetRel G H a G.zero :=
    ⟨@Quotient.exact _ ⟨_, relEquiv H⟩ a G.zero, Quot.sound⟩
  change _ ↔ H.mem (a - 0) at e
  rwa [sub_zero] at e

private def quotient {G : AbGroup} (H : Subgroup G) : AbGroup := by
  let _ : AddCommGroup G.Carrier := group G
  refine {
    Carrier := SubQuotient G H
    zero := Quot.mk _ G.zero
    add := Quot.lift₂ (fun x y => Quot.mk _ (G.add x y)) ?_ ?_
    neg := Quot.lift (fun x => Quot.mk _ (G.neg x)) ?_
    add_comm := ?_
    add_assoc := ?_
    zero_add := ?_
    add_neg := ?_ }
  · intro a b c h
    apply Quot.sound
    change H.mem ((a + b) - (a + c))
    rw [add_sub_add_left_eq_sub]
    exact h
  · intro a b c h
    apply Quot.sound
    change H.mem ((a + c) - (b + c))
    rw [add_sub_add_right_eq_sub]
    exact h
  · intro a b h
    apply Quot.sound
    change H.mem (-a - -b)
    rw [neg_sub_neg]
    exact (relEquiv H).symm h
  · intro x y
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => ?_))
    exact congrArg (Quot.mk _) (G.add_comm a b)
  · intro x y z
    refine Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z (fun c => ?_)))
    exact congrArg (Quot.mk _) (G.add_assoc a b c)
  · intro x
    refine Quot.inductionOn x (fun a => ?_)
    exact congrArg (Quot.mk _) (G.zero_add a)
  · intro x
    refine Quot.inductionOn x (fun a => ?_)
    exact congrArg (Quot.mk _) (G.add_neg a)

private lemma sequence (S : AdelicSystem) (D D' : Subgroup S.A)
    (hsub : ∀ x, D.mem x → D'.mem x) :
    (∀ x y : H0 S D, mapH0 hsub x = mapH0 hsub y → x = y) ∧
    (∀ x : H0 S D', mapH0ToQuot D D' x = Quot.mk _ ⟨S.A.zero, D'.zero_mem⟩ ↔
      ∃ y : H0 S D, mapH0 hsub y = x) ∧
    (∀ q : DivQuot S D D', connectingMap D D' q = Quot.mk _ S.A.zero ↔
      ∃ x : H0 S D', mapH0ToQuot D D' x = q) ∧
    (∀ c : H1 S D, mapH1 hsub c = Quot.mk _ S.A.zero ↔
      ∃ q : DivQuot S D D', connectingMap D D' q = c) ∧
    (∀ c' : H1 S D', ∃ c : H1 S D, mapH1 hsub c = c') := by
  let _ : AddCommGroup S.A.Carrier := group S.A
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact Subtype.ext (congrArg (fun z : H0 S D' => z.val) h)
  · intro x
    refine (classZero (restrict D D') ⟨x.val, x.property.2⟩).trans ?_
    constructor
    · exact fun h => ⟨⟨x.val, x.property.1, h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.property.2
  · intro q
    constructor
    · refine Quot.inductionOn q (fun z => ?_)
      intro h
      obtain ⟨k, d, hk, hd, he⟩ := (classZero (sumSubgroup S.K D) z.val).mp h
      change z.val = k + d at he
      have hk' : D'.mem k := by
        have hzd : D'.mem (z.val - d) := D'.add_mem z.property (D'.neg_mem (hsub d hd))
        rwa [he, add_sub_cancel_right] at hzd
      refine ⟨⟨k, hk, hk'⟩, Eq.symm (Quot.sound ?_)⟩
      change D.mem (z.val - k)
      rwa [he, add_sub_cancel_left]
    · rintro ⟨x, rfl⟩
      apply (classZero (sumSubgroup S.K D) x.val).mpr
      exact ⟨x.val, S.A.zero, x.property.1, D.zero_mem, (add_zero x.val).symm⟩
  · intro c
    constructor
    · refine Quot.inductionOn c (fun a => ?_)
      intro h
      obtain ⟨k, d, hk, hd, he⟩ := (classZero (sumSubgroup S.K D') a).mp h
      change a = k + d at he
      refine ⟨Quot.mk _ ⟨d, hd⟩, Eq.symm (Quot.sound ?_)⟩
      change (sumSubgroup S.K D).mem (a - d)
      rw [he, add_sub_cancel_right]
      exact ⟨k, S.A.zero, hk, D.zero_mem, (add_zero k).symm⟩
    · rintro ⟨q, rfl⟩
      refine Quot.inductionOn q (fun z => ?_)
      apply (classZero (sumSubgroup S.K D') z.val).mpr
      exact ⟨S.A.zero, z.val, S.K.zero_mem, z.property, (S.A.zero_add _).symm⟩
  · intro c
    exact Quot.inductionOn c (fun a => ⟨Quot.mk _ a, rfl⟩)

private lemma cardOf {α : Type} {n : Nat} (h : HasCard α n) : Nat.card α = n := by
  obtain ⟨f, g, l, r⟩ := h
  let e : α ≃ Fin n := ⟨f, g, l, r⟩
  rw [Nat.card_congr e, Nat.card_fin]

private lemma cardRangeKer {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

private lemma cardSequence {A B C D E : Type}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    (f : A →+ B) (g : B →+ C) (h : C →+ D) (i : D →+ E)
    (hf : Function.Injective f)
    (hg : ∀ x, g x = 0 ↔ ∃ y, f y = x)
    (hh : ∀ x, h x = 0 ↔ ∃ y, g y = x)
    (hi : ∀ x, i x = 0 ↔ ∃ y, h y = x)
    (hs : Function.Surjective i) :
    Nat.card B * Nat.card D = Nat.card A * Nat.card C * Nat.card E := by
  have kg : g.ker = f.range := by ext x; exact hg x
  have kh : h.ker = g.range := by ext x; exact hh x
  have ki : i.ker = h.range := by ext x; exact hi x
  have cf : Nat.card f.range = Nat.card A := Nat.card_congr (Equiv.ofInjective f hf).symm
  have ci : Nat.card i.range = Nat.card E := by
    rw [AddMonoidHom.range_eq_top.mpr hs]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [cardRangeKer g, cardRangeKer h, cardRangeKer i, kg, kh, ki, cf, ci]
  ac_rfl

private lemma euler (S : AdelicSystem) (D D' : Subgroup S.A)
    (hsub : ∀ x, D.mem x → D'.mem x)
    (h0 h0' deg h1 h1' : Nat)
    (a : HasCard (H0 S D) h0) (b : HasCard (H0 S D') h0')
    (c : HasCard (DivQuot S D D') deg)
    (d : HasCard (H1 S D) h1) (e : HasCard (H1 S D') h1') :
    h0' * h1 = h0 * deg * h1' := by
  let _ : AddCommGroup (H0 S D) := group (subGroupOf (inter S.K D))
  let _ : AddCommGroup (H0 S D') := group (subGroupOf (inter S.K D'))
  let _ : AddCommGroup (DivQuot S D D') := group (quotient (restrict D D'))
  let _ : AddCommGroup (H1 S D) := group (quotient (sumSubgroup S.K D))
  let _ : AddCommGroup (H1 S D') := group (quotient (sumSubgroup S.K D'))
  let f : H0 S D →+ H0 S D' :=
    { toFun := mapH0 hsub
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let g : H0 S D' →+ DivQuot S D D' :=
    { toFun := mapH0ToQuot D D'
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let h : DivQuot S D D' →+ H1 S D :=
    { toFun := connectingMap D D'
      map_zero' := rfl
      map_add' := fun x y =>
        Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl)) }
  let i : H1 S D →+ H1 S D' :=
    { toFun := mapH1 hsub
      map_zero' := rfl
      map_add' := fun x y =>
        Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ => rfl)) }
  obtain ⟨hf, hg, hh, hi, hs⟩ := sequence S D D' hsub
  rw [← cardOf a, ← cardOf b, ← cardOf c, ← cardOf d, ← cardOf e]
  exact cardSequence f g h i (fun {_ _} => hf _ _) hg hh hi hs

private def bits : AbGroup where
  Carrier := Bool
  zero := false
  add := xor
  neg := id
  add_comm := by decide
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide

private def small : Subgroup bits where
  mem b := b = false
  zero_mem := rfl
  add_mem := by rintro a b rfl rfl; rfl
  neg_mem := by rintro a rfl; rfl

private def large : Subgroup bits where
  mem _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  neg_mem _ := trivial

private lemma witness :
    ∃ (S : AdelicSystem) (D D' : Subgroup S.A),
      (∀ x, D.mem x → D'.mem x) ∧ HasCard (H1 S D) 2 ∧ HasCard (H1 S D') 1 := by
  let S : AdelicSystem := ⟨bits, small⟩
  refine ⟨S, small, large, fun _ _ => trivial, ?_, ?_⟩
  · have eq : ∀ a b : Bool, cosetRel bits (sumSubgroup small small) a b → a = b := by
      rintro a b ⟨x, y, hx, hy, he⟩
      change x = false at hx
      change y = false at hy
      subst x
      subst y
      change xor a b = false at he
      cases a <;> cases b <;> first | rfl | contradiction
    refine ⟨Quot.lift finTwoEquiv.symm (fun a b h => congrArg finTwoEquiv.symm (eq a b h)),
      fun j => Quot.mk _ (finTwoEquiv j), ?_, ?_⟩
    · intro q
      refine Quot.inductionOn q (fun a => ?_)
      exact congrArg (Quot.mk _) (finTwoEquiv.apply_symm_apply a)
    · exact finTwoEquiv.symm_apply_apply
  · refine ⟨fun _ => 0, fun _ => Quot.mk _ false, ?_, fun _ => Subsingleton.elim _ _⟩
    intro q
    refine Quot.inductionOn q (fun b => ?_)
    apply Quot.sound
    exact ⟨false, bits.add false (bits.neg b), rfl, trivial, (bits.zero_add _).symm⟩

end OMA.S_mo_254043.Helpers

open OMA.S_mo_254043.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_254043.main :=
  ⟨sequence, euler, witness⟩
