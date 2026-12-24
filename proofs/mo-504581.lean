import OMAStatements.S_mo_504581
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_504581.main := by
  intro L _ s D hs hD hinit hpred hfail
  obtain ⟨x, hx, hmin⟩ := hfail
  have hlt : ∀ n, s n < x := by
    intro n
    by_contra h
    obtain ⟨k, hk⟩ := hinit n x (not_lt.mp h)
    exact hx (hk ▸ hD k)
  obtain ⟨y, hyx, hy⟩ := hpred x (hlt 0)
  exact ⟨y, x, hmin y hyx, hx, hyx,
    fun n => lt_of_lt_of_le (hs (Nat.lt_succ_self n)) (hy _ (hlt (n + 1))), hy⟩
