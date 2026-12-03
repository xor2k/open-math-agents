import OMAStatements.S_arxiv_2502_05152

open OMA.S_arxiv_2502_05152
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_05152.main := by
  intro I J K inst stations chargers x binary assignment i j hj
  calc
    (∑ k ∈ chargers, x i j k) ≤ ∑ j' ∈ stations i, ∑ k ∈ chargers, x i j' k :=
      Finset.single_le_sum (f := fun j' => ∑ k ∈ chargers, x i j' k)
        (fun _ _ => Nat.zero_le _) hj
    _ = 1 := assignment i
