import OMAStatements.S_mo_340082

open OMA.S_mo_340082

/-- At even order, move the middle column of the cyclic square to the end. -/
private def columnIndex (n j : ℕ) : ℕ :=
  if n % 2 = 0 then
    if j + 1 = n then n / 2 else if j < n / 2 then j else j + 1
  else j

private theorem columnIndex_lt {n j : ℕ} (hj : j < n) :
    columnIndex n j < n := by
  unfold columnIndex
  split_ifs <;> omega

private theorem columnIndex_injective {n a b : ℕ}
    (h : columnIndex n a = columnIndex n b) : a = b := by
  unfold columnIndex at h
  split_ifs at h <;> omega

private theorem eq_or_add_of_mod_eq {x y n : ℕ} (hx : x < 2 * n) (hy : y < 2 * n)
    (h : x % n = y % n) : x = y ∨ x = y + n ∨ y = x + n := by
  have residue {a : ℕ} (ha : a < 2 * n) :
      a % n = if a < n then a else a - n := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [residue hx, residue hy] at h
  split_ifs at h <;> omega

private theorem diagonal_injective {n a b : ℕ} (ha : a + 1 < n) (hb : b + 1 < n)
    (h : (a + columnIndex n a) % n = (b + columnIndex n b) % n) : a = b := by
  have ha' := columnIndex_lt (show a < n by omega)
  have hb' := columnIndex_lt (show b < n by omega)
  have he := eq_or_add_of_mod_eq (by omega) (by omega) h
  -- In odd order the diagonal is twice its index modulo n. In even order the
  -- first half gives even symbols, and the shifted columns give odd symbols.
  simp only [columnIndex, if_neg (Nat.ne_of_lt ha), if_neg (Nat.ne_of_lt hb)] at he
  split_ifs at he <;> omega

private theorem rainbow_of_lt {m n p : ℕ} (hmn : m < n) (hnp : n ≤ p) :
    ∃ fill : Fin m → Fin n → Fin p, RainbowLatin m n p fill := by
  let fill (i : Fin m) (j : Fin n) : Fin p :=
    ⟨(i.val + columnIndex n j.val) % n, lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hnp⟩
  refine ⟨fill, ?_, ?_, ?_⟩
  · intro i j k h
    have hj := columnIndex_lt j.isLt
    have hk := columnIndex_lt k.isLt
    have hi := i.isLt
    have he := eq_or_add_of_mod_eq (by omega) (by omega) (congrArg Fin.val h)
    exact Fin.ext (columnIndex_injective (n := n) (by omega))
  · intro j i k h
    have hj := columnIndex_lt j.isLt
    have hi := i.isLt
    have hk := k.isLt
    have he := eq_or_add_of_mod_eq (by omega) (by omega) (congrArg Fin.val h)
    exact Fin.ext (by omega)
  · intro a b h
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (diagonal_injective (by omega) (by omega) (congrArg Fin.val h))

private theorem rainbow_transpose {m n p : ℕ} {fill : Fin m → Fin n → Fin p}
    (h : RainbowLatin m n p fill) : RainbowLatin n m p (fun j i => fill i j) := by
  refine ⟨h.2.1, h.1, ?_⟩
  intro a b hab
  let a' : Fin (min m n) := ⟨a.val, by simpa only [min_comm m n] using a.isLt⟩
  let b' : Fin (min m n) := ⟨b.val, by simpa only [min_comm m n] using b.isLt⟩
  have he : a' = b' := h.2.2 hab
  exact Fin.ext (congrArg (fun k : Fin (min m n) => k.val) he)

theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p _ _ hmn hp
  rcases lt_or_gt_of_ne hmn with h | h
  · exact rainbow_of_lt h (le_trans (le_max_right m n) hp)
  · obtain ⟨fill, hf⟩ := rainbow_of_lt h (le_trans (le_max_left m n) hp)
    exact ⟨fun i j => fill j i, rainbow_transpose hf⟩
