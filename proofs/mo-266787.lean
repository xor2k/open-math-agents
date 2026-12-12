import OMAStatements.S_mo_266787

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_266787.main := by
  intro h
  constructor
  · intro μ hμ
    exact (powerlt_succ (b := μ) two_ne_zero).symm.trans
      (h (Order.succ μ) (hμ.trans_lt (Order.lt_succ μ)) (isRegular_succ hμ))
  · rintro ⟨κ, hκ, hr, hs⟩
    have bound : powerlt 2 κ ≤ κ := powerlt_le.mpr fun μ hμ => (hs μ hμ).le
    exact (Order.lt_succ κ).not_ge ((h κ hκ hr).symm.le.trans bound)
