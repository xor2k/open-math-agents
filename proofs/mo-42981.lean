import OMAStatements.S_mo_42981
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_42981.main := by
  intro G _ hG r hrefl hanti htrans hinv a b hab
  have h1 : r 1 (a⁻¹ * b) := by
    have := hinv a⁻¹ a b hab
    simpa using this
  set c := a⁻¹ * b with hc
  have hk : ∀ k : ℕ, r 1 (c ^ k) := by
    intro k
    induction k with
    | zero => simpa using hrefl 1
    | succ k ih =>
      have := hinv c 1 (c ^ k) ih
      have h2 := htrans _ _ _ h1 (by simpa [pow_succ'] using this)
      rw [pow_succ']; exact h2
  have hpos := (hG c).orderOf_pos
  have h3 := hinv c 1 (c ^ (orderOf c - 1)) (hk _)
  have h4 : c * c ^ (orderOf c - 1) = 1 := by
    rw [← pow_succ']; rw [Nat.sub_add_cancel hpos]; exact pow_orderOf_eq_one c
  rw [h4, mul_one] at h3
  have := hanti _ _ h1 h3
  have hc1 : c = 1 := this.symm
  rw [hc] at hc1
  exact (inv_mul_eq_one.mp hc1)
