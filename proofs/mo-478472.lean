import OMAStatements.S_mo_478472

open Polynomial OMA.S_mo_478472

private theorem digitExpansion (n : ℕ) (hn : n < 2 ^ 64) :
    (65536 ^ 0 * (digit n 0 : ℕ) + 65536 ^ 1 * (digit n 1 : ℕ)) +
      (65536 ^ 2 * (digit n 2 : ℕ) + 65536 ^ 3 * (digit n 3 : ℕ)) = n := by
  let d (i : ℕ) : ℕ := digit n i
  let q (i : ℕ) : ℕ := n / 65536 ^ i
  have step (i : ℕ) : d i + 65536 * q (i + 1) = q i := by
    change (n / 65536 ^ i) % 65536 + 65536 * (n / 65536 ^ (i + 1)) = n / 65536 ^ i
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_add_div _ _
  have base : (65536 : ℕ) ^ 4 = 2 ^ 64 := by norm_num
  have top : q 4 = 0 := Nat.div_eq_of_lt (base.symm ▸ hn)
  have last : d 3 = q 3 := by
    simpa only [top, Nat.mul_zero, Nat.add_zero] using step 3
  calc
    (65536 ^ 0 * d 0 + 65536 ^ 1 * d 1) + (65536 ^ 2 * d 2 + 65536 ^ 3 * d 3) =
        d 0 + 65536 * (d 1 + 65536 * (d 2 + 65536 * d 3)) := by ring
    _ = q 0 := by rw [last, step 2, step 1, step 0]
    _ = n := by simp [q]

theorem OMA.solution : type_of% @OMA.S_mo_478472.main := by
  intro g n hn
  let p (i : ℕ) : (ZMod 2)[X] := X ^ (65536 ^ i * (digit n i : ℕ))
  unfold query table
  change ((((p 0 %ₘ g) * (p 1 %ₘ g)) %ₘ g) *
    (((p 2 %ₘ g) * (p 3 %ₘ g)) %ₘ g)) %ₘ g = X ^ n %ₘ g
  simp only [← mul_modByMonic, p, ← pow_add, digitExpansion n hn]
