import OMAStatements.S_mo_345135

open OMA.S_mo_345135

private theorem eq_zero_of_third_eq_zero {k : ℕ × ℕ × ℕ}
    (hk : k ∈ S) (hz : k.2.2 = 0) : k = 0 := by
  rcases k with ⟨x, y, z⟩
  change x + y = 2 * z at hk
  change z = 0 at hz
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  subst x y z
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_345135.main := by
  constructor
  · rintro ⟨x, y, z⟩ hk
    change x + y = 2 * z at hk
    -- The first two coordinates have the same parity.
    refine ⟨x % 2, x / 2, y / 2, ?_⟩
    simp only [Prod.mk.injEq]
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨x, y, z⟩ hk
    change x + y = 2 * z at hk
    have hirred : Irreducible' (x, y, z) ↔ z = 1 := by
      constructor
      · rintro ⟨hne, hirred⟩
        have hz : z ≠ 0 := fun h => hne (eq_zero_of_third_eq_zero hk h)
        by_contra h
        -- Split off a solution whose first two coordinates sum to two.
        let u := min x 2
        let v := 2 - u
        have hu : u ≤ x := Nat.min_le_left _ _
        have huv : u + v = 2 := by
          dsimp [v, u]
          omega
        have hv : v ≤ y := by
          dsimp [v, u]
          omega
        have hleft : (u, v, 1) ∈ S := huv
        have hright : (x - u, y - v, z - 1) ∈ S := by
          change x - u + (y - v) = 2 * (z - 1)
          omega
        have hadd : (u, v, 1) + (x - u, y - v, z - 1) = (x, y, z) := by
          change (u + (x - u), v + (y - v), 1 + (z - 1)) = (x, y, z)
          simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega⟩
        rcases hirred _ hleft _ hright hadd with hzero | hzero
        · have : (1 : ℕ) = 0 := congrArg (fun k : ℕ × ℕ × ℕ => k.2.2) hzero
          omega
        · have : z - 1 = 0 := congrArg (fun k : ℕ × ℕ × ℕ => k.2.2) hzero
          omega
      · intro hz
        refine ⟨?_, ?_⟩
        · intro hzero
          have : z = 0 := congrArg (fun k : ℕ × ℕ × ℕ => k.2.2) hzero
          omega
        · intro p hp q hq hadd
          have hsum : p.2.2 + q.2.2 = z :=
            congrArg (fun k : ℕ × ℕ × ℕ => k.2.2) hadd
          have hzero : p.2.2 = 0 ∨ q.2.2 = 0 := by omega
          exact hzero.imp (eq_zero_of_third_eq_zero hp) (eq_zero_of_third_eq_zero hq)
    rw [hirred]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    omega
