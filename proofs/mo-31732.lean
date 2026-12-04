import OMAStatements.S_mo_31732

open OMA.S_mo_31732
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_31732.main := by
  intro M H _ _ A B h cover
  have liftPoint : ∀ p : M, ∃ x : Obj A, point x = p := by
    intro p
    obtain ⟨e, he, hp⟩ := cover p
    exact ⟨⟨⟨e, he⟩, ⟨p, hp⟩⟩, rfl⟩
  have : (projection A).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have : (projection A).Full := by
    constructor
    intro x y f
    exact ⟨⟨Discrete.eq_of_hom f⟩, Subsingleton.elim _ _⟩
  have : (projection A).EssSurj := by
    constructor
    intro y
    obtain ⟨x, hx⟩ := liftPoint y.as
    exact ⟨x, ⟨Discrete.eqToIso hx⟩⟩
  have : (enlarge h).Faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  have : (enlarge h).Full := by
    constructor
    intro x y f
    exact ⟨⟨f.down⟩, Subsingleton.elim _ _⟩
  have : (enlarge h).EssSurj := by
    constructor
    intro y
    obtain ⟨x, hx⟩ := liftPoint (point y)
    exact ⟨x, ⟨⟨⟨hx⟩, ⟨hx.symm⟩, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · constructor <;> assumption
  · constructor <;> assumption
  · have hc : Continuous (point (A := A)) := by
      rw [continuous_sigma_iff]
      intro e
      exact continuous_subtype_val
    have ho : IsOpenMap (point (A := A)) := by
      intro s hs
      have he (e : A) : IsOpen ((@Sigma.mk A (fun e : A => ↥(e.val.source)) e) ⁻¹' s) :=
        hs.preimage (show Continuous (@Sigma.mk A (fun e : A => ↥(e.val.source)) e) from
          continuous_sigmaMk)
      have hi (e : A) :
          IsOpen ((Subtype.val : e.val.source → M) '' ((@Sigma.mk A (fun e : A => ↥(e.val.source)) e) ⁻¹' s)) :=
        (e.val.open_source.isOpenEmbedding_subtypeVal.isOpenMap) _ (he e)
      have hu : point '' s = ⋃ e : A, (Subtype.val : e.val.source → M) '' ((@Sigma.mk A (fun e : A => ↥(e.val.source)) e) ⁻¹' s) := by
        ext p
        constructor
        · rintro ⟨⟨e, x⟩, hx, rfl⟩
          exact Set.mem_iUnion.mpr ⟨e, x, hx, rfl⟩
        · intro hp
          obtain ⟨e, x, hx, rfl⟩ := Set.mem_iUnion.mp hp
          exact ⟨⟨e, x⟩, hx, rfl⟩
      rw [hu]
      exact isOpen_iUnion hi
    exact ho.isQuotientMap hc liftPoint
