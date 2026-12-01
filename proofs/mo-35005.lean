import OMAStatements.S_mo_35005

theorem OMA.solution : type_of% @OMA.S_mo_35005.main := by
  intro n x α β c F y hF hy₂ hy₁ hy
  -- The forward and backward recurrences give a difference of adjacent boundary terms.
  let B (m : ℕ) := y (m + 1) * F (m + 1) x + β (m + 1) * y (m + 2) * F m x
  have hstep (m : ℕ) (hm : m < n) :
      c (m + 1) * F (m + 1) x = B m - B (m + 1) := by
    have hforward := hF (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hforward
    dsimp only [B]
    rw [hy (m + 1) (by omega) (by omega), hforward]
    simp only [Nat.add_assoc]
    ring
  -- Sum the adjacent differences as in oeis-a386834.
  rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun m hm => hstep m (Finset.mem_range.mp hm)),
    Finset.sum_range_sub']
  dsimp only [B]
  rw [hy₁, hy₂]
  ring
