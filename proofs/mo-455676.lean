import OMAStatements.S_mo_455676
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_455676.main := by
  intro m n child
  dsimp only
  have h_disj : Disjoint (Finset.univ.filter (fun i : Fin m => child i = true))
      (Finset.univ.filter (fun i : Fin m => child i = false)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    simp_all
  have h_union : Finset.univ.filter (fun i : Fin m => child i = true) ∪
      Finset.univ.filter (fun i : Fin m => child i = false) = Finset.univ := by
    ext i
    simp
  have h2 : (Finset.univ.filter (fun i : Fin m => child i = true)).card +
      (Finset.univ.filter (fun i : Fin m => child i = false)).card = m := by
    rw [← Finset.card_union_of_disjoint h_disj, h_union]
    simp
  exact ⟨h2, fun hn => by omega⟩
