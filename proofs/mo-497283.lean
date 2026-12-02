import OMAStatements.S_mo_497283

namespace OMA.P_mo_497283

open OMA.S_mo_497283

private def compatible (a b : ℕ × ℕ) : Bool :=
  a.1 != b.1 && a.2 != b.2

private def available (chosen : List (ℕ × ℕ)) (a : ℕ × ℕ) : Bool :=
  chosen.all (compatible a)

/-- In the board indexed by maximal runs (as suggested by Brendan McKay on MathOverflow),
choosing a cell deletes its entire row and column from the remaining board. -/
private def countRooks : ℕ → List (ℕ × ℕ) → List ℕ
  | 0, _ | _, [] => [1, 0, 0, 0, 0, 0, 0, 0]
  | n + 1, a :: rest =>
    List.zipWith (· + ·) (countRooks n rest)
      (0 :: (countRooks n (rest.filter (fun b => compatible b a))).take 7)

private theorem rookList_length (rest chosen : List (ℕ × ℕ)) :
    (rookList rest chosen).length = 8 := by
  induction rest generalizing chosen with
  | nil => rfl
  | cons a rest ih =>
    rw [rookList]
    split <;> simp [ih]

private theorem zipWith_zeros (xs : List ℕ) (h : xs.length = 8) :
    List.zipWith (· + ·) xs (List.replicate 8 0) = xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi _
    simp only [List.getElem_zipWith, List.getElem_replicate, Nat.add_zero]

private theorem rookList_eq_countRooks (rest chosen : List (ℕ × ℕ)) (n : ℕ)
    (hn : rest.length ≤ n) :
    rookList rest chosen = countRooks n (rest.filter (available chosen)) := by
  induction rest generalizing chosen n with
  | nil => cases n <;> rfl
  | cons a rest ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hrest : rest.length ≤ n := Nat.le_of_succ_le_succ hn
      rw [rookList]
      change List.zipWith (· + ·) (rookList rest chosen)
          (if available chosen a then 0 :: (rookList rest (a :: chosen)).take 7
            else List.replicate 8 0) =
        countRooks (n + 1) ((a :: rest).filter (available chosen))
      by_cases ha : available chosen a
      · rw [if_pos ha, List.filter_cons_of_pos ha, countRooks, List.filter_filter,
          ih chosen n hrest, ih (a :: chosen) n hrest]
        rfl
      · rw [if_neg ha, List.filter_cons_of_neg ha, zipWith_zeros _ (rookList_length _ _)]
        exact ih chosen (n + 1) (hrest.trans (Nat.le_succ n))

end OMA.P_mo_497283

open OMA.S_mo_497283 OMA.P_mo_497283

theorem OMA.solution : type_of% @OMA.S_mo_497283.main := by
  rw [rookList_eq_countRooks (cells.map runs) [] 39 (by decide)]
  change countRooks 39 ((cells.map runs).filter (fun _ => true)) = _
  rw [List.filter_true]
  conv_lhs =>
    arg 2
    cbv
  simp [countRooks, compatible, List.take]
