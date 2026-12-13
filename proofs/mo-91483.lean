import OMAStatements.S_mo_91483
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace RigidSix

private def edge (x y : Fin 6) : Prop :=
  (x.val + 1 = y.val ∧ y.val ≤ 4) ∨ ((x = 2 ∨ x = 3) ∧ y = 5)

private instance : DecidableRel edge := fun x y => by
  unfold edge
  infer_instance

private def G : SimpleGraph (Fin 6) where
  Adj x y := edge x y ∨ edge y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel G.Adj := fun x y =>
  inferInstanceAs (Decidable (edge x y ∨ edge y x))

private lemma distinguish :
    ∀ x y : Fin 6, G.degree x = G.degree y →
      ((∃ z, G.Adj x z ∧ G.degree z = 1) ↔ (∃ w, G.Adj y w ∧ G.degree w = 1)) →
      ((∃ z, G.Adj x z ∧ G.degree z = 2) ↔ (∃ w, G.Adj y w ∧ G.degree w = 2)) → x = y := by
  decide +kernel

end RigidSix

open RigidSix

theorem OMA.solution : type_of% @OMA.S_mo_91483.main := by
  refine ⟨G, fun φ => ?_⟩
  apply RelIso.ext
  intro x
  change φ x = x
  symm
  apply distinguish x (φ x) (φ.degree_eq x).symm
  all_goals
    constructor
    · rintro ⟨z, hz, hd⟩
      exact ⟨φ z, φ.map_adj_iff.mpr hz, (φ.degree_eq z).trans hd⟩
    · rintro ⟨w, hw, hd⟩
      obtain ⟨z, rfl⟩ := φ.surjective w
      exact ⟨z, φ.map_adj_iff.mp hw, (φ.degree_eq z).symm.trans hd⟩
