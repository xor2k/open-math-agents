import OMAStatements.S_mo_218623

open OMA.S_mo_218623

private theorem sum_lcmTable (xs : List ℕ) (w : ℕ → ℚ) :
    (lcmTable xs).sum (fun d c => (c : ℚ) * w d) =
      (xs.sublists'.map fun ys => (-1 : ℚ) ^ ys.length * w (ys.foldr Nat.lcm 1)).sum := by
  induction xs generalizing w with
  | nil => simp [lcmTable, Finsupp.sum_single_index]
  | cons a xs ih =>
    change ((lcmTable xs) - (lcmTable xs).mapDomain (Nat.lcm a)).sum _ = _
    rw [Finsupp.sum_sub_index (by intros; rw [Int.cast_sub, sub_mul]),
      Finsupp.sum_mapDomain_index (by simp) (by intros; rw [Int.cast_add, add_mul]),
      ih w, ih (fun d => w (Nat.lcm a d))]
    simp only [sub_eq_add_neg, List.sum_neg, List.sublists'_cons, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, List.length_cons, List.foldr_cons,
      pow_succ, mul_neg_one, neg_mul]

theorem OMA.solution : type_of% @OMA.S_mo_218623.main := by
  intro xs
  unfold density
  simpa only [← div_eq_mul_inv] using
    congrArg (fun s : ℚ => 1 - s) (sum_lcmTable xs fun d => (d : ℚ)⁻¹)
