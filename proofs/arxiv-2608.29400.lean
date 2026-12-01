import OMAStatements.S_arxiv_2608_29400

open scoped BigOperators
open Module

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_29400.main := by
  intro ι E _ _ s t U V W _ _ _ _ _ _ _ _ _ B₁ B₂ B₃ I J₂ J₃ α
  constructor
  · intro h S hInvariant hRange i
    have hSum : (∑ j, finrank ℂ (U j)) ≤ ∑ j, finrank ℂ (S j) := by
      simpa using h S true hInvariant (fun _ => hRange) (by simp)
    have hLe (j : ι) (_ : j ∈ Finset.univ) : finrank ℂ (S j) ≤ finrank ℂ (U j) :=
      (S j).finrank_le
    have hEq := (Finset.sum_le_sum hLe).antisymm hSum
    exact Submodule.eq_top_of_finrank_eq
      ((Finset.sum_eq_sum_iff_of_le hLe).mp hEq i (Finset.mem_univ i))
  · intro h S framed hInvariant hRange _
    cases framed with
    | false => simp
    | true =>
      have hTop : S = fun _ => ⊤ := funext (h S hInvariant (hRange rfl))
      subst S
      simp
