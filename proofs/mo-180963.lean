import OMAStatements.S_mo_180963

open OMA.S_mo_180963

theorem OMA.solution : type_of% @OMA.S_mo_180963.main := by
  intro n
  have hmod :
      (n ^ 2 + 1) % 4 = ((n % 4 * (n % 4)) % 4 + 1 % 4) % 4 := by
    rw [pow_two, Nat.add_mod (n * n) 1 4, Nat.mul_mod n n 4]
  have hparity : (n % 4) % 2 = n % 2 :=
    Nat.mod_mod_of_dvd n (by decide)
  have hcases : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by
    omega
  rw [← hparity, hmod]
  rcases hcases with h | h | h | h <;> norm_num [h]
