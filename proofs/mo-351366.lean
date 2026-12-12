import OMAStatements.S_mo_351366

namespace OMA.S_mo_351366.Sol

private lemma isDK_of_replicate_bwd {R : RelCat} (h23 : HasTwoOutOfThree R) :
    ∀ (q : Nat) {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R (List.replicate q .bwd) X₁ Y}
      {z₂ : ZigZag R (List.replicate q .bwd) X₂ Y}
      (α : HammockMorFrom R αX z₁ z₂),
      R.W αX ∧ IsDKHammock α
  | 0, _, _, _, _, _, _, .nil Y => ⟨R.w_id Y, trivial⟩
  | q + 1, _, _, _, _, _, _, .consBwd (w₁ := w₁) (hw₁ := hw₁) (w₂ := w₂) (hw₂ := hw₂) αM hsq rest => by
      obtain ⟨hαM, hrest⟩ := isDK_of_replicate_bwd h23 q rest
      have hw₂αM : R.W (R.cat.comp w₂ αM) := R.w_comp hαM hw₂
      rw [← hsq] at hw₂αM
      exact ⟨(h23 w₁ _).1 hw₁ hw₂αM, ⟨hαM, hrest⟩⟩

private lemma isDK_of_fwd_replicate_bwd {R : RelCat} (h23 : HasTwoOutOfThree R)
    (q : Nat) {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
    {z₁ : ZigZag R (.fwd :: List.replicate q .bwd) X₁ Y}
    {z₂ : ZigZag R (.fwd :: List.replicate q .bwd) X₂ Y}
    (α : HammockMorFrom R αX z₁ z₂) : IsDKHammock α := by
  cases α with
  | consFwd _ _ rest =>
    exact isDK_of_replicate_bwd h23 q rest

private lemma isDK_of_replicate_bwd_append {R : RelCat} (h23 : HasTwoOutOfThree R)
    (t : List Dir)
    (ht : ∀ {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R t X₁ Y} {z₂ : ZigZag R t X₂ Y}
      (α : HammockMorFrom R αX z₁ z₂), IsDKHammock α) :
    ∀ (p : Nat) {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R (List.replicate p .bwd ++ t) X₁ Y}
      {z₂ : ZigZag R (List.replicate p .bwd ++ t) X₂ Y}
      (α : HammockMorFrom R αX z₁ z₂),
      R.W αX → IsDKHammock α
  | 0, _, _, _, _, _, _, α, _ => ht α
  | p + 1, _, _, _, _, _, _, .consBwd (w₁ := w₁) (hw₁ := hw₁) (w₂ := w₂) (hw₂ := hw₂) αM hsq rest, hαX => by
      have hαXw₁ : R.W (R.cat.comp _ w₁) := R.w_comp hw₁ hαX
      rw [hsq] at hαXw₁
      have hαM : R.W αM := (h23 αM w₂).2 hw₂ hαXw₁
      exact ⟨hαM, isDK_of_replicate_bwd_append h23 t ht p rest hαM⟩

private lemma part1 :
    ∀ (R : RelCat), HasTwoOutOfThree R →
      ∀ (p q : Nat) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R (outerBwdShape p q) X Y),
        (∀ α : RelaxedHammockMor z₁ z₂, IsDKHammock α) ∧
        Function.Bijective (Subtype.val : DKHammockMor z₁ z₂ → RelaxedHammockMor z₁ z₂) ∧
        (RelaxedConnected z₁ z₂ ↔ DKConnected z₁ z₂) := by
  intro R h23 p q X Y z₁ z₂
  have hDK : ∀ {u₁ u₂ : ZigZag R (outerBwdShape p q) X Y}
      (α : RelaxedHammockMor u₁ u₂), IsDKHammock α := by
    have hshape : outerBwdShape p q = List.replicate p .bwd ++ (.fwd :: List.replicate q .bwd) := by
      simp [outerBwdShape, List.append_assoc]
    intro u₁ u₂ α
    have : ∀ (s : List Dir), s = List.replicate p .bwd ++ (.fwd :: List.replicate q .bwd) →
        ∀ {v₁ v₂ : ZigZag R s X Y} (β : RelaxedHammockMor v₁ v₂), IsDKHammock β := by
      intro s hs v₁ v₂ β
      subst hs
      exact isDK_of_replicate_bwd_append h23 (.fwd :: List.replicate q .bwd)
        (isDK_of_fwd_replicate_bwd h23 q) p β (R.w_id X)
    exact this (outerBwdShape p q) hshape α
  refine ⟨fun α => hDK α, ⟨fun _ _ h => Subtype.ext h, fun α => ⟨⟨α, hDK α⟩, rfl⟩⟩, ?_⟩
  constructor
  · intro h
    induction h with
    | refl z => exact DKConnected.refl z
    | step α => exact DKConnected.step ⟨α, hDK α⟩
    | symm _ ih => exact DKConnected.symm ih
    | trans _ _ ih₁ ih₂ => exact DKConnected.trans ih₁ ih₂
  · intro h
    induction h with
    | refl z => exact RelaxedConnected.refl z
    | step α => exact RelaxedConnected.step α.val
    | symm _ ih => exact RelaxedConnected.symm ih
    | trans _ _ ih₁ ih₂ => exact RelaxedConnected.trans ih₁ ih₂

private lemma eval_hammockMorFrom {R : RelCat} {D : SmallCat} (F : LocalizingFunctor R D) :
    ∀ {s : List Dir} {X₁ X₂ Y : R.cat.Obj} {αX : R.cat.Hom X₁ X₂}
      {z₁ : ZigZag R s X₁ Y} {z₂ : ZigZag R s X₂ Y},
      HammockMorFrom R αX z₁ z₂ →
      evalZigZag F z₁ = D.comp (evalZigZag F z₂) (F.map αX)
  | _, _, _, _, _, _, _, .nil _ => by
      simp [evalZigZag, F.map_id, D.id_comp]
  | _, _, _, _, _, _, _, .consFwd _ hsq rest => by
      have ih := eval_hammockMorFrom F rest
      simp only [evalZigZag, ih]
      rw [D.comp_assoc, ← F.map_comp, hsq, F.map_comp, ← D.comp_assoc]
  | _, _, _, _, αX, _, _, .consBwd (w₁ := w₁) (hw₁ := hw₁) (w₂ := w₂) (hw₂ := hw₂) αM hsq rest => by
      have ih := eval_hammockMorFrom F rest
      have hFsq : D.comp (F.map αX) (F.map w₁) = D.comp (F.map w₂) (F.map αM) := by
        rw [← F.map_comp, hsq, F.map_comp]
      have hcomm : D.comp (F.map αM) (F.invW hw₁).inv = D.comp (F.invW hw₂).inv (F.map αX) := by
        calc
          D.comp (F.map αM) (F.invW hw₁).inv
              = D.comp (D.id _) (D.comp (F.map αM) (F.invW hw₁).inv) := by rw [D.id_comp]
          _ = D.comp (D.comp (F.invW hw₂).inv (F.map w₂)) (D.comp (F.map αM) (F.invW hw₁).inv) := by
                rw [(F.invW hw₂).left_inv]
          _ = D.comp (F.invW hw₂).inv (D.comp (D.comp (F.map w₂) (F.map αM)) (F.invW hw₁).inv) := by
                rw [D.comp_assoc, D.comp_assoc]
          _ = D.comp (F.invW hw₂).inv (D.comp (D.comp (F.map αX) (F.map w₁)) (F.invW hw₁).inv) := by
                rw [← hFsq]
          _ = D.comp (F.invW hw₂).inv (D.comp (F.map αX) (D.comp (F.map w₁) (F.invW hw₁).inv)) := by
                rw [D.comp_assoc]
          _ = D.comp (F.invW hw₂).inv (F.map αX) := by
                rw [(F.invW hw₁).right_inv, D.comp_id]
      simp only [evalZigZag, ih]
      rw [D.comp_assoc, hcomm, ← D.comp_assoc]

private lemma part2 :
    ∀ (R : RelCat) (s : List Dir) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R s X Y),
      RelaxedConnected z₁ z₂ →
      ∀ (D : SmallCat) (F : LocalizingFunctor R D), evalZigZag F z₁ = evalZigZag F z₂ := by
  intro R s X Y z₁ z₂ h D F
  induction h with
  | refl _ => rfl
  | step α =>
    have h := eval_hammockMorFrom F α
    rw [F.map_id, D.comp_id] at h
    exact h
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def R3 : RelCat where
  cat :=
    { Obj := Bool
      Hom := fun a b => PLift (a = true → b = true)
      id := fun _ => ⟨fun h => h⟩
      comp := fun g f => ⟨fun h => g.down (f.down h)⟩
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      comp_assoc := fun _ _ _ => rfl }
  W := fun {a b} _ => a = b
  w_id := fun _ => rfl
  w_comp := fun h1 h2 => h1.trans h2

private lemma R3_twoOutOfThree : HasTwoOutOfThree R3 := by
  intro X Y Z f g
  exact ⟨fun h1 h2 => h1.symm.trans h2, fun h1 h2 => h2.trans h1.symm⟩

private def midObj3 : ∀ {X Y : R3.cat.Obj}, ZigZag R3 [.fwd, .bwd, .fwd] X Y → Bool
  | _, _, .consFwd (Y := M) _ _ => M

private lemma dk_midObj3_eq {X Y : R3.cat.Obj} {z₁ z₂ : ZigZag R3 [.fwd, .bwd, .fwd] X Y}
    (h : DKConnected z₁ z₂) : midObj3 z₁ = midObj3 z₂ := by
  induction h with
  | refl _ => rfl
  | step α =>
    rcases α with ⟨α, hdk⟩
    cases α with
    | consFwd _ _ _ => exact hdk.1
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma part3 :
    ∃ (R : RelCat), HasTwoOutOfThree R ∧
      ∃ (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R [.fwd, .bwd, .fwd] X Y)
        (α : RelaxedHammockMor z₁ z₂),
        ¬ IsDKHammock α ∧ ¬ DKConnected z₁ z₂ := by
  let leFT : R3.cat.Hom false true := ⟨fun _ => rfl⟩
  let tail : ZigZag R3 [] true true := ZigZag.nil (R := R3) true
  let z₁ : ZigZag R3 [.fwd, .bwd, .fwd] false true :=
    .consFwd (R3.cat.id false) (.consBwd (R3.cat.id false) rfl (.consFwd leFT tail))
  let z₂ : ZigZag R3 [.fwd, .bwd, .fwd] false true :=
    .consFwd leFT (.consBwd (R3.cat.id true) rfl (.consFwd (R3.cat.id true) tail))
  let α : RelaxedHammockMor z₁ z₂ :=
    .consFwd leFT rfl (.consBwd leFT rfl (.consFwd (R3.cat.id true) rfl (HammockMorFrom.nil (R := R3) true)))
  refine ⟨R3, R3_twoOutOfThree, false, true, z₁, z₂, α, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true h.1
  · intro h
    exact Bool.false_ne_true (dk_midObj3_eq h)

private inductive Obj4 : Type
  | m1 | m2 | x | y

private def le4 : Obj4 → Obj4 → Prop
  | .m1, _ => True
  | .m2, .m1 => False
  | .m2, _ => True
  | .x, .x => True
  | .x, _ => False
  | .y, .y => True
  | .y, _ => False

private lemma le4_refl (a : Obj4) : le4 a a := by
  cases a <;> trivial

private lemma le4_trans {a b c : Obj4} (hab : le4 a b) (hbc : le4 b c) : le4 a c := by
  cases a <;> cases b <;> cases c <;> simp_all [le4]

private def w4 (a b : Obj4) : Prop :=
  a = b ∨ (a = .m1 ∧ b = .x) ∨ (a = .m2 ∧ b = .x)

private lemma w4_trans {a b c : Obj4} (hab : w4 a b) (hbc : w4 b c) : w4 a c := by
  rcases hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hbc
  · rcases hbc with rfl | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · cases h
    · cases h
  · rcases hbc with rfl | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · cases h
    · cases h

private def R4 : RelCat where
  cat :=
    { Obj := Obj4
      Hom := fun a b => PLift (le4 a b)
      id := fun a => ⟨le4_refl a⟩
      comp := fun g f => ⟨le4_trans f.down g.down⟩
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      comp_assoc := fun _ _ _ => rfl }
  W := fun {a b} _ => w4 a b
  w_id := fun _ => Or.inl rfl
  w_comp := fun h1 h2 => w4_trans h1 h2

private def hom4 (a b : Obj4) (h : le4 a b) : R4.cat.Hom a b := ⟨h⟩

private def midObj4 : ∀ {X Y : R4.cat.Obj}, ZigZag R4 [.bwd, .fwd, .bwd] X Y → Obj4
  | _, _, .consBwd (Y := M) _ _ _ => M

private lemma midObj4_ne_x :
    ∀ {X Y : Obj4} (z : ZigZag R4 [.bwd, .fwd, .bwd] X Y),
      Y = .y → midObj4 z ≠ .x
  | _, _, .consBwd _ _ (.consFwd (Y := N) f (.consBwd v _ (.nil _))), hY, hM => by
    have hf := f.down
    have hv := v.down
    change _ = Obj4.x at hM
    subst_vars
    cases N <;> simp_all [le4]

private lemma dk_step4 :
    ∀ {X₁ X₂ Y : R4.cat.Obj} {f : R4.cat.Hom X₁ X₂}
      {z₁ : ZigZag R4 [.bwd, .fwd, .bwd] X₁ Y}
      {z₂ : ZigZag R4 [.bwd, .fwd, .bwd] X₂ Y}
      (α : HammockMorFrom R4 f z₁ z₂),
      IsDKHammock α → Y = Obj4.y → midObj4 z₁ = midObj4 z₂
  | _, _, _, _, _, _, .consBwd (w₂ := w₂) (hw₂ := hw₂) (r₂ := r₂) _ _ _, hdk, hY => by
    have hb := midObj4_ne_x (ZigZag.consBwd (R := R4) w₂ hw₂ r₂) hY
    rcases hdk.1 with h | ⟨_, h⟩ | ⟨_, h⟩
    · exact h
    · exact (hb h).elim
    · exact (hb h).elim

private lemma dk_midObj4_eq {z₁ z₂ : ZigZag R4 [.bwd, .fwd, .bwd] .x .y}
    (h : DKConnected z₁ z₂) : midObj4 z₁ = midObj4 z₂ := by
  induction h with
  | refl _ => rfl
  | step α => exact dk_step4 α.val α.property rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma part4 :
    ∃ (R : RelCat) (X Y : R.cat.Obj) (z₁ z₂ : ZigZag R [.bwd, .fwd, .bwd] X Y)
        (α : RelaxedHammockMor z₁ z₂),
      ¬ IsDKHammock α ∧ ¬ DKConnected z₁ z₂ := by
  let tail : ZigZag R4 [.bwd] .y .y :=
    .consBwd (R4.cat.id .y) (R4.w_id .y) (ZigZag.nil (R := R4) Obj4.y)
  let z₁ : ZigZag R4 [.bwd, .fwd, .bwd] .x .y :=
    .consBwd (hom4 .m1 .x trivial) (Or.inr (Or.inl ⟨rfl, rfl⟩))
      (.consFwd (hom4 .m1 .y trivial) tail)
  let z₂ : ZigZag R4 [.bwd, .fwd, .bwd] .x .y :=
    .consBwd (hom4 .m2 .x trivial) (Or.inr (Or.inr ⟨rfl, rfl⟩))
      (.consFwd (hom4 .m2 .y trivial) tail)
  let α : RelaxedHammockMor z₁ z₂ :=
    .consBwd (hom4 .m1 .m2 trivial) rfl
      (.consFwd (R4.cat.id .y) rfl (.consBwd (R4.cat.id .y) rfl (HammockMorFrom.nil (R := R4) Obj4.y)))
  refine ⟨R4, Obj4.x, Obj4.y, z₁, z₂, α, ?_, ?_⟩
  · intro h
    rcases h.1 with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  · intro h
    have he := dk_midObj4_eq h
    cases he

end OMA.S_mo_351366.Sol

theorem OMA.solution : type_of% @OMA.S_mo_351366.main :=
  ⟨OMA.S_mo_351366.Sol.part1, OMA.S_mo_351366.Sol.part2,
   OMA.S_mo_351366.Sol.part3, OMA.S_mo_351366.Sol.part4⟩
