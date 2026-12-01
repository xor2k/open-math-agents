import OMAStatements.S_mo_228113

open OMA.S_mo_228113

private theorem holds_tr {X S : Type} [Semigroup S] (r : X → X → Prop)
    (t e : S) (f : X → S) (hf : Function.Injective f)
    (hmem : ∀ x y, r x y ↔ f x * f y = e)
    (htest : ∀ s, s * t = e ↔ ∃ x, f x = s)
    {n : Nat} (p : F MemAt n) (v : Fin n → X) :
    Holds (mi r) p v ↔ Holds (si t e) (tr p) (f ∘ v) := by
  induction p with
  | a a =>
    cases a with
    | eq i j =>
      change v i = v j ↔ f (v i) = f (v j)
      exact ⟨congrArg f, fun h => hf h⟩
    | mem i j => exact hmem (v i) (v j)
  | bot => rfl
  | imp p q ihp ihq =>
    change (Holds (mi r) p v → Holds (mi r) q v) ↔
      (Holds (si t e) (tr p) (f ∘ v) → Holds (si t e) (tr q) (f ∘ v))
    rw [ihp v, ihq v]
  | all p ih =>
    change (∀ x, Holds (mi r) p (Fin.cons x v)) ↔
      ∀ s : S, s * t = e →
        Holds (si t e) (tr p) (Fin.cons s (f ∘ v))
    constructor
    · intro h s hs
      obtain ⟨x, rfl⟩ := (htest s).mp hs
      rw [← Fin.comp_cons]
      exact (ih (Fin.cons x v)).mp (h x)
    · intro h x
      apply (ih (Fin.cons x v)).mpr
      rw [Fin.comp_cons]
      exact h (f x) ((htest (f x)).mpr ⟨x, rfl⟩)

private inductive RelationSemigroup (X : Type) where
  | element (x : X)
  | testPoint
  | mark
  | zero

private def relationMul {X : Type} (r : X → X → Prop) [DecidableRel r] :
    RelationSemigroup X → RelationSemigroup X → RelationSemigroup X
  | .element x, .element y => if r x y then .mark else .zero
  | .element _, .testPoint => .mark
  | _, _ => .zero

private theorem relationMul_range {X : Type} (r : X → X → Prop) [DecidableRel r]
    (a b : RelationSemigroup X) : relationMul r a b = .mark ∨ relationMul r a b = .zero := by
  cases a <;> cases b <;> simp [relationMul]
  exact Decidable.em _

/-- All products of three elements are zero. -/
private abbrev relationSemigroup {X : Type} (r : X → X → Prop) [DecidableRel r] :
    Semigroup (RelationSemigroup X) where
  mul := relationMul r
  mul_assoc a b c := by
    change relationMul r (relationMul r a b) c = relationMul r a (relationMul r b c)
    calc
      relationMul r (relationMul r a b) c = .zero := by
        rcases relationMul_range r a b with h | h <;> rw [h] <;> cases c <;> rfl
      _ = relationMul r a (relationMul r b c) := by
        rcases relationMul_range r b c with h | h <;> rw [h] <;> cases a <;> rfl

theorem OMA.solution : type_of% @OMA.S_mo_228113.main := by
  intro T
  constructor
  · rintro ⟨X, ⟨x₀⟩, r, hT⟩
    classical
    let inst : Semigroup (RelationSemigroup X) := relationSemigroup r
    let t : RelationSemigroup X := .testPoint
    let e : RelationSemigroup X := .mark
    let f : X → RelationSemigroup X := RelationSemigroup.element
    have hf : Function.Injective f := by
      intro x y h
      cases h
      rfl
    have hmem (x y : X) : r x y ↔ f x * f y = e := by
      change r x y ↔ (if r x y then RelationSemigroup.mark else .zero) = e
      simp [e]
    have htest (s : RelationSemigroup X) : s * t = e ↔ ∃ x, f x = s := by
      change relationMul r s t = e ↔ ∃ x, f x = s
      cases s <;> simp [relationMul, t, e, f]
    refine ⟨RelationSemigroup X, inst, t, e, ⟨f x₀, rfl⟩, ?_⟩
    intro p hp
    have h := (holds_tr r t e f hf hmem htest p Fin.elim0).mp (hT p hp)
    rwa [show f ∘ Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _] at h
  · rintro ⟨S, inst, t, e, ⟨s₀, hs₀⟩, hT⟩
    let X := {s : S // s * t = e}
    let f : X → S := Subtype.val
    let r : X → X → Prop := fun x y => f x * f y = e
    have htest (s : S) : s * t = e ↔ ∃ x, f x = s := by
      constructor
      · intro hs
        exact ⟨⟨s, hs⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.property
    refine ⟨X, ⟨⟨s₀, hs₀⟩⟩, r, ?_⟩
    intro p hp
    apply (holds_tr r t e f Subtype.val_injective (fun _ _ => Iff.rfl) htest p Fin.elim0).mpr
    rw [show f ∘ Fin.elim0 = Fin.elim0 from Subsingleton.elim _ _]
    exact hT p hp
