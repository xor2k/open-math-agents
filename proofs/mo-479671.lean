import OMAStatements.S_mo_479671

open OMA.S_mo_479671 CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_479671.main := by
  intro k A B _ _ _ _ _ ρ D E b
  constructor
  · simp [product]
  · simp only [product, one_mul, mul_one, Prod.mk.injEq, true_and]
    constructor
    · intro h x
      rw [sub_eq_sub_iff_add_eq_add]
      exact (add_comm _ _).trans ((h x).symm.trans (add_comm _ _))
    · intro h x
      have e := sub_eq_sub_iff_add_eq_add.mp (h x)
      exact (add_comm _ _).trans (e.symm.trans (add_comm _ _))
