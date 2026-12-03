import OMAStatements.S_mo_236562

open OMA.S_mo_236562

theorem OMA.solution : type_of% @OMA.S_mo_236562.main := by
  intro X F C hzero hadd hfixed p
  constructor
  · rintro ⟨c, hc, t, ht⟩
    have htime : -t + t = 0 := by simp
    have hpc : p = c := calc
      p = F 0 p := (hzero p).symm
      _ = F (-t + t) p := by rw [htime]
      _ = F (-t) (F t p) := hadd (-t) t p
      _ = F (-t) c := congrArg (F (-t)) ht
      _ = c := hfixed c hc (-t)
    exact hpc.symm ▸ hc
  · intro hp
    exact ⟨p, hp, 0, hzero p⟩
