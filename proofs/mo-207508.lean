import OMAStatements.S_mo_207508

open OMA.S_mo_207508

private abbrev DistinctPair (X : Type) := {p : X × X // p.1 ≠ p.2}

open Classical in
private noncomputable def mapPairs {X Y : Type} (f : X → Y) :
    Option (DistinctPair X) → Option (DistinctPair Y)
  | none => none
  | some ⟨(x, y), _⟩ =>
    if h : f x = f y then none else some ⟨(f x, f y), h⟩

private noncomputable def pairFunctor : Endofunctor where
  obj X := Option (DistinctPair X)
  map := mapPairs
  map_id := by
    intro X
    rintro (_ | ⟨⟨x, y⟩, h⟩)
    · rfl
    · simp [mapPairs, h]
  map_comp := by
    intro X Y Z f g
    rintro (_ | ⟨⟨x, y⟩, _⟩)
    · rfl
    · by_cases hf : f x = f y <;> simp [mapPairs, hf]

private theorem map_leftInverse (F : Endofunctor) {X Y : Type} {f : X → Y} {s : Y → X}
    (h : Function.LeftInverse s f) : Function.LeftInverse (F.map s) (F.map f) := by
  have hcomp : s ∘ f = id := funext h
  intro x
  rw [← F.map_comp, hcomp, F.map_id]

theorem OMA.solution : type_of% @OMA.S_mo_207508.main := by
  refine ⟨pairFunctor, ?_, ?_, ?_⟩
  · intro X Y f hf
    obtain ⟨s, hs⟩ := hf.2.hasRightInverse
    have hl : Function.LeftInverse s f := fun x => hf.1 (hs (f x))
    exact ⟨(map_leftInverse pairFunctor hl).injective,
      (map_leftInverse pairFunctor hs).surjective⟩
  · intro X Y f hf
    obtain ⟨s, hs⟩ := hf.hasRightInverse
    exact (map_leftInverse pairFunctor hs).surjective
  · let a : Empty → Bool := Empty.elim
    let b : Empty → Empty := Empty.elim
    let f : Bool → Unit := fun _ => ()
    let g : Empty → Unit := Empty.elim
    have cart : Cartesian a b f g := ⟨fun p => p.elim, fun _ y => y.elim⟩
    -- The ordered pair and the base point agree over Unit.
    let x : pairFunctor.obj Bool := some ⟨(false, true), Bool.false_ne_true⟩
    have compatible : pairFunctor.map f x = pairFunctor.map g none := by
      change mapPairs f x = mapPairs g none
      simp [x, mapPairs, f]
    have noLift : ¬ ∃ p : pairFunctor.obj Empty,
        pairFunctor.map a p = x ∧ pairFunctor.map b p = none := by
      rintro ⟨(_ | ⟨⟨p, _⟩, _⟩), hp, _⟩
      · change none = some _ at hp
        cases hp
      · exact p.elim
    refine ⟨Empty, Bool, Empty, Unit, a, b, f, g, cart, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨p, hp, _⟩ := h.2 x none compatible
      exact noLift ⟨p, hp⟩
    · exact ⟨cart.1, fun z => ⟨false, Subsingleton.elim _ z⟩, fun _ y => y.elim⟩
    · exact fun h => noLift (h.2.2 x none compatible)
