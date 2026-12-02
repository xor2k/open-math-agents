import OMAStatements.S_mo_194606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro bound
  have hcount : Nat.count Nat.Prime 41 = 12 := by decide
  have hprime : Nat.Prime 41 := by decide
  have hnth : Nat.nth Nat.Prime 12 = 41 := hcount ▸ Nat.nth_count hprime
  have h := bound 13 (by decide)
  change primorial (Nat.nth Nat.Prime 12) ≤ 13 ^ 13 at h
  rw [hnth] at h
  exact (by decide : ¬ (primorial 41 ≤ 13 ^ 13)) h
