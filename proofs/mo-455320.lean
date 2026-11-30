import OMAStatements.S_mo_455320
import Mathlib

namespace P455320
open OMA.S_mo_455320 CategoryTheory Limits

lemma unit_hit {T : Type → Type} [Monad T] {A B : Type} (R : A → T B)
    (h : Function.Surjective (unitPull R)) (b : B) : ∃ a, R a = pure b := by
  have : b ∈ Set.range (pullback.snd (TypeCat.ofHom R) (TypeCat.ofHom (pure : B → T B))) := h b
  rw [Types.range_pullbackSnd] at this
  obtain ⟨a, ha⟩ := this
  exact ⟨a, ha⟩

lemma list_cancel (C : Type) (g g' : Unit → List C)
    (h : [(), ()].flatMap g = [(), ()].flatMap g') : g = g' := by
  funext b
  have h2 : g () ++ g () = g' () ++ g' () := by simpa using h
  have hl := congrArg List.length h2
  simp only [List.length_append] at hl
  have hl' : (g ()).length = (g' ()).length := by omega
  exact (List.append_inj h2 hl').1

end P455320

open OMA.S_mo_455320 P455320 CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_455320.main := by
  refine ⟨?_, ?_⟩
  · intro T _ _ A B R h
    rw [epi_iff_surjective] at h
    constructor
    intro C g g' e
    funext b
    obtain ⟨a, ha⟩ := unit_hit R h b
    have := congrFun e a
    simp only [kl, CategoryStruct.comp, Bind.kleisliRight, ha] at this
    exact (pure_bind (m := T) b g).symm.trans (this.trans (pure_bind (m := T) b g'))
  · refine ⟨Unit, Unit, fun _ => [(), ()], ?_, ?_⟩
    · constructor
      intro C g g' e
      exact list_cancel C g g' (congrFun e ())
    · intro h
      rw [epi_iff_surjective] at h
      obtain ⟨a, ha⟩ := unit_hit _ h ()
      simp at ha
