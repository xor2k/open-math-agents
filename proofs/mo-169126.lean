import OMAStatements.S_mo_169126

/-!
Source: https://mathoverflow.net/questions/169126
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the rank computation behind the two types in the conjecture. The rank
of the super vector space of dimension (m|n) over a characteristic zero field
is the supertrace of the identity. Proved: it equals m - n, it is
multiplicative for the super tensor product, every integer occurs as such a
rank, and rank -1 forces a nonzero odd part (so negative integer ranks need
the super type). The classification conjecture itself is not formalized.
-/

open OMA.S_mo_169126

theorem OMA.solution : type_of% @OMA.S_mo_169126.main := by
  intro K _ _
  have h1 : ∀ m n : ℕ, sdim K m n = (m : K) - (n : K) := by
    intro m n
    unfold sdim
    simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Matrix.fromBlocks, Matrix.one_apply]
    ring
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro m n m' n'
    rw [h1, h1, h1]
    push_cast
    ring
  · intro z
    refine ⟨z.toNat, (-z).toNat, ?_⟩
    rw [h1]
    rw [← Int.cast_natCast, ← Int.cast_natCast (R := K) (-z).toNat, ← Int.cast_sub,
      Int.toNat_sub_toNat_neg]
  · intro m n h hn
    rw [h1, hn] at h
    have h2 : ((m : ℤ) : K) = ((-1 : ℤ) : K) := by simpa using h
    have h3 := Int.cast_injective h2
    omega
