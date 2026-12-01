import OMAStatements.S_mo_486368

open OMA.S_mo_486368

private theorem move_length_le {s t : State} (h : Move s t) :
    t.1.length ≤ s.1.length + 1 := by
  cases h <;> simp [List.length_dropLast]

private theorem run_length_le {n : ℕ} {s t : State} (h : Runs n s t) :
    t.1.length ≤ s.1.length + n := by
  induction h with
  | nil => simp
  | cons hm _ ih =>
    have := move_length_le hm
    omega

private theorem adjacent_symm {x y : Cell} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at *
  rwa [abs_sub_comm (y.1.val : ℤ), abs_sub_comm (y.2.val : ℤ)]

private theorem head_free {a : Cell} {body rest : List Cell}
    (h : (rest.reverse ++ a :: body).Nodup) : a ∉ body :=
  (List.nodup_cons.mp (List.nodup_append'.mp h).2.1).1

private theorem appleFor_head {body rest : List Cell}
    (hd : (rest.reverse ++ body).Nodup) (hl : (rest.reverse ++ body).length = 255) :
    AppleFor body rest.head? := by
  cases rest with
  | nil => exact Or.inl ⟨by simpa using hl, rfl⟩
  | cons a rest =>
    refine Or.inr ⟨a, rfl, head_free (rest := rest) ?_⟩
    simpa using hd

-- An apple at each successive vertex makes the body grow along the path.
private theorem eat_path {rest : List Cell} {x : Cell} {tail : List Cell}
    (hc : (x :: rest).IsChain Adjacent)
    (hd : (rest.reverse ++ x :: tail).Nodup)
    (hl : (rest.reverse ++ x :: tail).length = 255) :
    Runs rest.length (x :: tail, rest.head?) (rest.reverse ++ x :: tail, none) := by
  induction rest generalizing x tail with
  | nil => exact Runs.nil _
  | cons a rest ih =>
    obtain ⟨ha, hc'⟩ := List.isChain_cons_cons.mp hc
    rw [List.reverse_cons, List.append_assoc] at hd hl ⊢
    change (rest.reverse ++ a :: x :: tail).Nodup at hd
    change (rest.reverse ++ a :: x :: tail).length = 255 at hl
    exact Runs.cons (Move.eat ha (head_free hd) (appleFor_head hd hl)) (ih hc' hd hl)

private theorem wins_of_path {path : List Cell}
    (hc : path.IsChain Adjacent) (hd : path.Nodup) (hl : path.length = 255) :
    WinsIn 252 := by
  rcases path with _ | ⟨z, _ | ⟨y, _ | ⟨x, rest⟩⟩⟩ <;> try (simp at hl)
  obtain ⟨hzy, hyx, hc'⟩ := by
    simpa only [List.isChain_cons_cons] using hc
  have hxz : x ≠ z := by
    intro he
    apply (List.nodup_cons.mp hd).1
    simp [← he]
  have hfinal : (rest.reverse ++ [x, y, z]).Nodup := by
    simpa using List.nodup_reverse.mpr hd
  have hsteps : rest.length = 252 := by simpa using hl
  have hlen : (rest.reverse ++ [x, y, z]).length = 255 := by simp [hsteps]
  refine ⟨([x, y, z], rest.head?), (rest.reverse ++ [x, y, z], none), ?_, ?_, hfinal, hlen⟩
  · exact ⟨x, y, z, rfl, adjacent_symm hyx, adjacent_symm hzy, hxz, appleFor_head hfinal hlen⟩
  · rw [← hsteps]
    exact eat_path hc' hfinal hlen

-- Traverse successive rows in alternating directions.
private def gridCell (i : Fin 255) : Cell :=
  (⟨i.val / 17, by have := i.isLt; omega⟩,
   ⟨if i.val / 17 % 2 = 0 then i.val % 17 else 16 - i.val % 17, by split <;> omega⟩)

private theorem gridCell_injective : Function.Injective gridCell := by
  intro i j h
  have hr : i.val / 17 = j.val / 17 := congrArg (fun c : Cell => c.1.val) h
  have hc := congrArg (fun c : Cell => c.2.val) h
  simp only [gridCell] at hc
  rw [← hr] at hc
  apply Fin.ext
  by_cases he : i.val / 17 % 2 = 0 <;> simp [he] at hc <;> omega

private theorem gridCell_step (i : ℕ) (hi : i + 1 < 255) :
    Adjacent (gridCell ⟨i, by omega⟩) (gridCell ⟨i + 1, hi⟩) := by
  simp only [Adjacent, gridCell]
  by_cases hend : i % 17 = 16
  · have hr : (i + 1) / 17 = i / 17 + 1 := by omega
    have hc : (i + 1) % 17 = 0 := by omega
    rw [hr, hc, hend]
    have hv : (↑(i / 17) : ℤ) - ↑(i / 17 + 1) = -1 := by omega
    rw [hv]
    by_cases he : i / 17 % 2 = 0
    · have ho : (i / 17 + 1) % 2 ≠ 0 := by omega
      simp [he, ho]
    · have ho : (i / 17 + 1) % 2 = 0 := by omega
      simp [he, ho]
  · have hr : (i + 1) / 17 = i / 17 := by omega
    have hc : (i + 1) % 17 = i % 17 + 1 := by omega
    rw [hr, hc]
    simp only [sub_self, abs_zero, zero_add]
    by_cases he : i / 17 % 2 = 0
    · simp only [he, if_true]
      have hv : (↑(i % 17) : ℤ) - ↑(i % 17 + 1) = -1 := by omega
      simp only [hv, abs_neg, abs_one]
    · simp only [he, if_false]
      have hv : (↑(16 - i % 17) : ℤ) - ↑(16 - (i % 17 + 1)) = 1 := by omega
      rw [hv, abs_one]

theorem OMA.solution : type_of% @OMA.S_mo_486368.main := by
  refine ⟨?_, ?_⟩
  · change WinsIn 252
    apply wins_of_path (path := List.ofFn gridCell)
    · exact List.isChain_ofFn.mpr gridCell_step
    · exact List.nodup_ofFn.mpr gridCell_injective
    · exact List.length_ofFn
  · rintro n ⟨s, t, ⟨x, y, z, hstart, _⟩, hrun, _, hwin⟩
    have h := run_length_le hrun
    rw [hwin, hstart] at h
    simp only [List.length_cons, List.length_nil] at h
    change 252 ≤ n
    omega
