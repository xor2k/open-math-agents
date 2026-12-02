import OMAStatements.S_mo_387075

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_387075.main := by
  intro 𝕜 _ K _ _ P Q hP hP_inner hQ hQ_inner C
  constructor
  · intro x y
    calc
      ⟪C x, y⟫_𝕜 = ⟪P (Q x), Q y⟫_𝕜 := hQ_inner _ _
      _ = ⟪Q x, P (Q y)⟫_𝕜 := hP_inner _ _
      _ = ⟪x, C y⟫_𝕜 := hQ_inner _ _
  constructor
  · intro hC x hx
    have hCx : C x = Q (P x) := congrArg (fun y => Q (P y)) hx
    have hQCx : Q (C x) = C x := hQ _
    have hPCx : Q (P (C x)) = C x := calc
      Q (P (C x)) = C (C x) := congrArg (fun y => Q (P y)) hQCx.symm
      _ = C x := hC x
    let d := P x - C x
    have hQd : Q d = 0 := by
      change Q (P x - C x) = 0
      rw [map_sub, ← hCx, hQCx, sub_self]
    have hQPd : Q (P d) = 0 := by
      change Q (P (P x - C x)) = 0
      rw [map_sub, map_sub, hP, ← hCx, hPCx, sub_self]
    -- The defect is orthogonal to both the range of Q and P x.
    have hd : ⟪d, d⟫_𝕜 = 0 := calc
      ⟪d, d⟫_𝕜 = ⟪P x, d⟫_𝕜 - ⟪C x, d⟫_𝕜 := inner_sub_left _ _ _
      _ = ⟪x, P d⟫_𝕜 := by
        change ⟪P x, d⟫_𝕜 - ⟪Q (P (Q x)), d⟫_𝕜 = _
        rw [hP_inner, hQ_inner, hQd, inner_zero_right, sub_zero]
      _ = ⟪Q x, P d⟫_𝕜 := by rw [hx]
      _ = 0 := by rw [hQ_inner, hQPd, inner_zero_right]
    have hd0 : d = 0 := inner_self_eq_zero.mp hd
    exact hCx.symm.trans (sub_eq_zero.mp hd0).symm
  · intro h x
    have hPQx : Q (P (Q x)) = P (Q x) := h (Q x) (hQ x)
    change Q (P (Q (Q (P (Q x))))) = Q (P (Q x))
    simp only [hPQx, hP]
