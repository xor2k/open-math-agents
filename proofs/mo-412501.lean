import OMAStatements.S_mo_412501

open Polynomial OMA.S_mo_412501

theorem OMA.solution : type_of% @OMA.S_mo_412501.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v⟩
    exact ⟨(C u, C v), by simp [evaluate]⟩
  · intro a b s
    simp [evaluate, sectionAction, fiberAction]
  · rintro ⟨f, hright, hequiv⟩
    let v : ℂ × ℂ := (0, 1)
    let s := f v
    have hfixed : fiberAction 1 0 v = v := by simp [fiberAction, v]
    have hs : s = sectionAction 1 0 s := by
      simpa only [hfixed] using hequiv 1 0 v
    have hfirst : s.1 = s.1 + X * s.2 := by
      simpa [sectionAction] using congrArg Prod.fst hs
    have hmul : X * s.2 = 0 :=
      add_left_cancel (hfirst.symm.trans (add_zero _).symm)
    have hzero : s.2 = 0 := (mul_eq_zero.mp hmul).resolve_left X_ne_zero
    have heval : s.2.eval 0 = 1 := congrArg Prod.snd (hright v)
    simp [hzero] at heval
