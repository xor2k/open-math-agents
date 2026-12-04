import OMAStatements.S_mo_424346

open OMA.S_mo_424346

universe u

namespace OMA.S_mo_424346

lemma entails_iff_components {C : Obj.{u}} (P Q : Pred C) :
    P ≤ Q ↔ (∀ c, P.a c → Q.a c) ∧ (∀ c, P.b c → Q.b c) :=
  Iff.rfl

lemma pred_eq_of_components {C : Obj.{u}} {P Q : Pred C}
    (ha : P.a = Q.a) (hb : P.b = Q.b) : P = Q := by
  cases P with
  | mk pa pb pc =>
    cases Q with
    | mk qa qb qc =>
      change pa = qa at ha
      change pb = qb at hb
      subst qa
      subst qb
      rfl

lemma hom_eq_of_components {C D : Obj.{u}} {f g : Hom C D}
    (ha : f.a = g.a) (hb : f.b = g.b) : f = g := by
  cases f with
  | mk fa fb fc =>
    cases g with
    | mk ga gb gc =>
      change fa = ga at ha
      change fb = gb at hb
      subst ga
      subst gb
      rfl

end OMA.S_mo_424346

theorem OMA.solution : type_of% @OMA.S_mo_424346.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro C P Q R
    simp only [entails_iff_components, falsity, truth, conj, disj, impl]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ h => False.elim h, fun _ h => False.elim h⟩
    · exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨⟨fun c hr => (ha c hr).1, fun c hr => (hb c hr).1⟩,
          ⟨fun c hr => (ha c hr).2, fun c hr => (hb c hr).2⟩⟩
      · rintro ⟨⟨hpa, hpb⟩, ⟨hqa, hqb⟩⟩
        exact ⟨fun c hr => ⟨hpa c hr, hqa c hr⟩,
          fun c hr => ⟨hpb c hr, hqb c hr⟩⟩
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨⟨fun c hp => ha c (Or.inl hp), fun c hp => hb c (Or.inl hp)⟩,
          ⟨fun c hq => ha c (Or.inr hq), fun c hq => hb c (Or.inr hq)⟩⟩
      · rintro ⟨⟨hpa, hpb⟩, ⟨hqa, hqb⟩⟩
        exact ⟨fun c h => h.elim (hpa c) (hqa c),
          fun c h => h.elim (hpb c) (hqb c)⟩
    · constructor
      · rintro ⟨ha, hb⟩
        refine ⟨?_, fun c hr hp => hb c ⟨hr, hp⟩⟩
        intro c hr
        exact ⟨fun hp => ha c ⟨hr, hp⟩,
          fun hp => hb (C.r c) ⟨R.closed c hr, hp⟩⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun c h => (ha c h.1).1 h.2, fun c h => hb c h.1 h.2⟩
  · intro C X P Q
    simp only [entails_iff_components, ex, pull, proj, univ]
    constructor
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨fun z hz => ha z.1 ⟨z.2, hz⟩, fun z hz => hb z.1 ⟨z.2, hz⟩⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun c ⟨x, hx⟩ => ha (c, x) hx, fun c ⟨y, hy⟩ => hb (c, y) hy⟩
    · constructor
      · rintro ⟨ha, hb⟩
        exact ⟨fun c h => ⟨fun x => ha (c, x) h,
          fun y => hb (C.r c, y) (Q.closed c h)⟩,
          fun c h y => hb (c, y) h⟩
      · rintro ⟨ha, hb⟩
        exact ⟨fun z h => (ha z.1 h).1 z.2, fun z h => hb z.1 h z.2⟩
  · intro C D X g P
    constructor
    · exact pred_eq_of_components rfl rfl
    · apply pred_eq_of_components
      · funext c
        change
          ((∀ x, P.a (g.a c, x)) ∧ (∀ y, P.b (D.r (g.a c), y))) =
            ((∀ x, P.a (g.a c, x)) ∧ (∀ y, P.b (g.b (C.r c), y)))
        rw [g.comm c]
      · rfl
  · intro X P
    simp only [entails_iff_components, diagonal]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun x => ha (x, x) rfl, fun x => hb (x, x) rfl⟩
    · rintro ⟨ha, hb⟩
      constructor
      · rintro ⟨x, y⟩ h
        change x = y at h
        subst y
        exact ha x
      · rintro ⟨x, y⟩ h
        change x = y at h
        subst y
        exact hb x
  · intro C X P
    let family (c : C.A) : Pred X :=
      ⟨fun x => P.a (c, x), fun y => P.b (C.r c, y),
        fun x hx => P.closed (c, x) hx⟩
    let g : Hom C (power X) := ⟨family, fun c y => P.b (c, y), fun _ => rfl⟩
    refine ⟨g, pred_eq_of_components rfl rfl, ?_⟩
    intro f hf
    apply hom_eq_of_components
    · funext c
      change (f.a c : Pred X) = family c
      apply pred_eq_of_components
      · funext x
        exact congrArg (fun S : Pred (prod C X) => S.a (c, x)) hf
      · funext y
        change (f.a c).b y = P.b (C.r c, y)
        have hc : (f.a c).b = f.b (C.r c) := f.comm c
        rw [hc]
        exact congrArg (fun S : Pred (prod C X) => S.b (C.r c, y)) hf
    · funext c y
      exact congrArg (fun S : Pred (prod C X) => S.b (c, y)) hf
  · intro X T
    constructor
    · let e : Hom X (const T) ≃ (X.B → T) :=
        { toFun := fun g => g.b
          invFun := fun f => ⟨fun x => f (X.r x), f, fun _ => rfl⟩
          left_inv := by
            intro g
            apply hom_eq_of_components
            · funext x
              exact (g.comm x).symm
            · rfl
          right_inv := fun _ => rfl }
      exact ⟨e, fun _ => rfl⟩
    · let e : Hom (const T) X ≃ (T → X.A) :=
        { toFun := fun g => g.a
          invFun := fun f => ⟨f, fun t => X.r (f t), fun _ => rfl⟩
          left_inv := by
            intro g
            apply hom_eq_of_components
            · rfl
            · funext t
              exact g.comm t
          right_inv := fun _ => rfl }
      exact ⟨e, fun _ => rfl⟩
