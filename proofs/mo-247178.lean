import OMAStatements.S_mo_247178

/-!
Source: https://mathoverflow.net/questions/247178
Credit: @Kay0k1

Pointed connected coreflection for directed graphs of objects and arrows. Every pointed graph map from a zigzag-connected source factors uniquely through the basepoint component. No higher categorical model structure is constructed.
-/

open OMA.S_mo_247178

theorem OMA.solution : type_of% @OMA.S_mo_247178.main := by
  intro X Y R S x y f base hom conn
  have reach (a : X) : Zig S y (f a) := by
    have path := conn a
    unfold Zig at path ⊢
    induction path with
    | refl => rw [base]
    | tail _ edge ih =>
      apply Relation.ReflTransGen.tail ih
      rcases edge with h | h
      · exact Or.inl (hom _ _ h)
      · exact Or.inr (hom _ _ h)
  refine ⟨fun a => ⟨f a, reach a⟩, ⟨Subtype.ext base, hom, fun _ => rfl⟩, ?_⟩
  intro g hg
  exact funext fun a => Subtype.ext (hg.2.2 a)
