import OMAStatements.S_mo_321864

open OMA.S_mo_321864

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by
  refine ⟨?_, ?_, ?_⟩
  · have separates : ∀ x y : F, (∀ z : F, trans x z = trans y z) → x = y := by
      decide +kernel
    intro x y heq
    exact separates x y (fun z => Equiv.congr_fun heq z)
  · have conjugation : ∀ x y z : F,
        trans (2 * x - y) z = (trans x * trans y * (trans x)⁻¹) z := by
      decide +kernel
    intro x y
    exact Equiv.ext (conjugation x y)
  · have fixes : ∀ z : F × F, (action ^ (3 : ℕ)) z = z := by
      decide +kernel
    have cube : action ^ (3 : ℕ) = 1 := Equiv.ext fixes
    have moves : action ((0 : F), (1 : F)) ≠ ((0 : F), (1 : F)) := by
      decide +kernel
    rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one cube) with h | h
    · have identity : action = 1 := orderOf_eq_one_iff.mp h
      exact False.elim (moves (Equiv.congr_fun identity ((0 : F), (1 : F))))
    · exact h
