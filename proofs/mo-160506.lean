import OMAStatements.S_mo_160506

open OMA.S_mo_160506
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_160506.main := by
  classical
  intro p hp n χ _ hsep w
  constructor
  · intro h
    apply Equiv.ext
    intro i
    change w i = i
    by_contra hwi
    obtain ⟨x, hx⟩ := hsep i (w i) (Ne.symm hwi)
    let t : Fin n → ℚ_[p]ˣ := fun j => if j = w i then x else 1
    have hl : (∏ j, χ j (t (w j))) = χ i x := by
      calc
        (∏ j, χ j (t (w j))) = χ i (t (w i)) := by
          apply Finset.prod_eq_single i
          · intro j _ hj
            have hwj : w j ≠ w i := fun e => hj (w.injective e)
            simp [t, hwj]
          · simp
        _ = χ i x := by simp [t]
    have hr : (∏ j, χ j (t j)) = χ (w i) x := by
      calc
        (∏ j, χ j (t j)) = χ (w i) (t (w i)) := by
          apply Finset.prod_eq_single (w i)
          · intro j _ hj
            simp [t, hj]
          · simp
        _ = χ (w i) x := by simp [t]
    have heq : χ i x = χ (w i) x := hl.symm.trans ((h t).trans hr)
    exact hx (by rw [← heq, mul_inv_cancel])
  · rintro rfl t
    rfl
