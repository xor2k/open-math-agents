import OMAStatements.S_mo_424346

namespace OMA.Sol_mo_424346
open OMA.S_mo_424346

universe u

private lemma pred_ext {C : Obj.{u}} {P Q : Pred C}
    (ha : ∀ c, P.a c ↔ Q.a c) (hb : ∀ c, P.b c ↔ Q.b c) : P = Q := by
  rcases P with ⟨pa, pb, pc⟩
  rcases Q with ⟨qa, qb, qc⟩
  have h1 : pa = qa := funext fun c => propext (ha c)
  have h2 : pb = qb := funext fun c => propext (hb c)
  subst h1 h2
  rfl

private lemma hom_ext {X Y : Obj.{u}} {f g : Hom X Y}
    (ha : ∀ x, f.a x = g.a x) (hb : ∀ x, f.b x = g.b x) : f = g := by
  rcases f with ⟨fa, fb, fc⟩
  rcases g with ⟨ga, gb, gc⟩
  have h1 : fa = ga := funext ha
  have h2 : fb = gb := funext hb
  subst h1 h2
  rfl

end OMA.Sol_mo_424346

theorem OMA.solution : type_of% @OMA.S_mo_424346.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C P Q R
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
    · exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨⟨fun c h => (ha c h).1, fun c h => (hb c h).1⟩,
               ⟨fun c h => (ha c h).2, fun c h => (hb c h).2⟩⟩
      · rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
        exact ⟨fun c h => ⟨ha1 c h, ha2 c h⟩, fun c h => ⟨hb1 c h, hb2 c h⟩⟩
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨⟨fun c h => ha c (Or.inl h), fun c h => hb c (Or.inl h)⟩,
               ⟨fun c h => ha c (Or.inr h), fun c h => hb c (Or.inr h)⟩⟩
      · rintro ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
        exact ⟨fun c h => h.elim (ha1 c) (ha2 c), fun c h => h.elim (hb1 c) (hb2 c)⟩
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨fun c hr => ⟨fun hp => ha c ⟨hr, hp⟩, fun hp => hb (C.r c) ⟨R.closed c hr, hp⟩⟩,
               fun c hr hp => hb c ⟨hr, hp⟩⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun c ⟨hr, hp⟩ => (ha c hr).1 hp, fun c ⟨hr, hp⟩ => hb c hr hp⟩
  · intro C X P Q
    constructor
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨fun ⟨c, x⟩ hp => ha c ⟨x, hp⟩, fun ⟨c, x⟩ hp => hb c ⟨x, hp⟩⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun c ⟨x, hp⟩ => ha (c, x) hp, fun c ⟨x, hp⟩ => hb (c, x) hp⟩
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨fun c hq => ⟨fun x => ha (c, x) hq, fun y => hb (C.r c, y) (Q.closed c hq)⟩,
               fun c hq y => hb (c, y) hq⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun ⟨c, x⟩ hq => (ha c hq).1 x, fun ⟨c, y⟩ hq => hb c hq y⟩
  · intro C D X g P
    constructor
    · exact OMA.Sol_mo_424346.pred_ext (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    · refine OMA.Sol_mo_424346.pred_ext (fun c => ?_) (fun _ => Iff.rfl)
      change ((∀ x, P.a (g.a c, x)) ∧ (∀ y, P.b (D.r (g.a c), y))) ↔
             ((∀ x, P.a (g.a c, x)) ∧ (∀ y, P.b (g.b (C.r c), y)))
      rw [g.comm c]
  · intro X P
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun x => ha (x, x) rfl, fun x => hb (x, x) rfl⟩
    · rintro ⟨ha, hb⟩
      exact ⟨fun ⟨x1, x2⟩ h => by cases h; exact ha x1,
             fun ⟨x1, x2⟩ h => by cases h; exact hb x1⟩
  · intro C X P
    refine ⟨⟨fun c => ⟨fun x => P.a (c, x), fun x => P.b (C.r c, x),
      fun x hx => P.closed (c, x) hx⟩, fun c x => P.b (c, x), fun _ => rfl⟩, ?_, ?_⟩
    · exact OMA.Sol_mo_424346.pred_ext (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    · intro g' hg'
      refine OMA.Sol_mo_424346.hom_ext (fun c => ?_) (fun c => funext fun x => ?_)
      · refine OMA.Sol_mo_424346.pred_ext (fun x => ?_) (fun x => ?_)
        · exact Iff.of_eq (congrArg (fun Q => Q.a (c, x)) hg')
        · have h1 := congrArg (fun Q => Q.b (C.r c, x)) hg'
          have h2 := congrFun (g'.comm c) x
          exact Iff.of_eq (h2.trans h1)
      · exact congrArg (fun Q => Q.b (c, x)) hg'
  · intro X T
    constructor
    · refine ⟨{
        toFun := fun g => g.b
        invFun := fun f => ⟨fun x => f (X.r x), f, fun _ => rfl⟩
        left_inv := fun g => OMA.Sol_mo_424346.hom_ext (fun x => (g.comm x).symm) (fun _ => rfl)
        right_inv := fun _ => rfl }, fun _ => rfl⟩
    · refine ⟨{
        toFun := fun g => g.a
        invFun := fun f => ⟨f, fun t => X.r (f t), fun _ => rfl⟩
        left_inv := fun g => OMA.Sol_mo_424346.hom_ext (fun _ => rfl) (fun t => g.comm t)
        right_inv := fun _ => rfl }, fun _ => rfl⟩
