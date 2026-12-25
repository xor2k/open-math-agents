import OMAStatements.S_mo_370013

/-!
Source: https://mathoverflow.net/questions/370013
Credit: @Kay0k1

Characteristic-two cup-i squares on an ungraded cochain model. The cup-i boundary identity makes the square of a cycle closed and gives an explicit boundary for changing representatives. This is the cochain descent step only, without an infinity-operad comparison.
-/

open OMA.S_mo_370013

theorem OMA.solution : type_of% @OMA.S_mo_370013.main := by
  intro C _ two d sq prev dd ds dp x hx
  constructor
  · simp [ds,hx,two]
  · intro a
    refine ⟨sq x a + sq a x + sq a (d a) + prev a a, ?_⟩
    simp only [map_add,AddMonoidHom.add_apply,ds,dp,hx,dd,map_zero,
      AddMonoidHom.zero_apply,zero_add,add_zero]
    conv_rhs =>
      arg 2
      equals sq x (d a) + sq (d a) x + sq (d a) (d a) +
        (prev x a + prev x a) + (prev a x + prev a x) +
        (prev a (d a) + prev a (d a)) + (prev (d a) a + prev (d a) a) => abel
    simp only [two,add_zero]
    abel
