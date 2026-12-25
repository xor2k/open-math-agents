import OMAStatements.S_mo_79991

/-!
Source: https://mathoverflow.net/questions/79991
Credit: @Kay0k1

For an inertia diffeomorphism f modeled as an equivalence of underlying types, correction to identity on fundamental groups is possible exactly when the inverse induced automorphism is realized by an allowed self-map. Assumes composition law; no exotic sphere constructed.
-/

theorem OMA.solution : type_of% @OMA.S_mo_79991.main := by
  intro X Y G inst f allowed ind act law
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  rw [law g hg, mul_eq_one_iff_eq_inv]
