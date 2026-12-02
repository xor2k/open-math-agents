import OMAStatements.S_mo_348158
import Mathlib

open OMA.S_mo_348158

theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  intro n V _ G _
  constructor
  · rintro ⟨f, adj⟩
    let color : EdgeColoring G n := fun u v h => ((adj u v).mp h).choose
    have color_spec {u v : V} (h : G.Adj u v) :
        (f u (color h) ≠ f v (color h)) ∧ ∀ i, f u i ≠ f v i → i = color h :=
      ((adj u v).mp h).choose_spec
    -- Every edge surviving deletion of color i preserves coordinate i.
    have same_coordinate {u v : V} {i : Fin n} (h : (deleteColor color i).r u v) :
        f u i = f v i := by
      change Relation.EqvGen (fun a b => ∃ e : G.Adj a b, color e ≠ i) u v at h
      induction h with
      | rel a b h =>
        obtain ⟨e, he⟩ := h
        exact not_not.mp fun hd => he ((color_spec e).2 i hd).symm
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    refine ⟨color, ?_, ?_, ?_⟩
    · intro u v h
      exact (color_spec h).2 _ (Ne.symm (color_spec h.symm).1)
    · intro u v h
      exact f.injective (funext fun i => same_coordinate (h i))
    · intro u v
      constructor
      · intro h
        refine ⟨color h, fun hr => (color_spec h).1 (same_coordinate hr), ?_⟩
        intro i hi
        by_contra hne
        exact hi (Relation.EqvGen.rel u v ⟨h, Ne.symm hne⟩)
      · rintro ⟨i, hi, unique⟩
        have only_diff (j : Fin n) (hj : f u j ≠ f v j) : j = i :=
          unique j fun hr => hj (same_coordinate hr)
        refine (adj u v).mpr ⟨i, ?_, only_diff⟩
        intro hi_eq
        have huv : u = v := f.injective (funext fun j => by
          by_contra hj
          exact hj ((only_diff j hj).symm ▸ hi_eq))
        subst v
        exact hi ((deleteColor color i).refl' u)
  · rintro ⟨color, _, separates, adj⟩
    -- Label the finite set of components of each deletion by distinct naturals.
    let label (i : Fin n) : Quotient (deleteColor color i) ↪ ℕ := by
      letI := Fintype.ofFinite (Quotient (deleteColor color i))
      exact (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
    let f (u : V) (i : Fin n) : ℕ := label i (Quotient.mk (deleteColor color i) u)
    have agree (u v : V) (i : Fin n) : f u i = f v i ↔ (deleteColor color i).r u v :=
      ⟨fun h => Quotient.exact ((label i).injective h), fun h => congrArg (label i) (Quotient.sound h)⟩
    refine ⟨⟨f, ?_⟩, ?_⟩
    · intro u v h
      exact separates u v fun i => (agree u v i).mp (congrFun h i)
    · intro u v
      change G.Adj u v ↔ ∃! i, f u i ≠ f v i
      simpa only [ne_eq, agree] using adj u v
