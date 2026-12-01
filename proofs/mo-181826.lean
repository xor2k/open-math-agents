import OMAStatements.S_mo_181826

open OMA.S_mo_181826

private lemma parity_append {α : Type*} [DecidableEq α] (a : α) (u v : List α) :
    parity a (u ++ v) = parity a u + parity a v := by
  simp [parity, List.count_append, Nat.cast_add]

private lemma parity_double {α : Type*} [DecidableEq α] (a : α) (u : List α) :
    parity a (u ++ u) = 0 := by
  rw [parity_append, ← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

-- Inversions between words contribute zero if the second word contains an even number of a's.
private lemma crossing_append {α : Type*} [DecidableEq α] (a b : α) (u v : List α)
    (hv : parity a v = 0) : crossing a b (u ++ v) = crossing a b u + crossing a b v := by
  induction u with
  | nil => simp [crossing]
  | cons c u ih =>
    simp only [List.cons_append, crossing, parity_append, hv, add_zero, ih, add_assoc]

private lemma crossing_double_label {α : Type*} [DecidableEq α] {a b : α} (c : α)
    (hab : a ≠ b) : crossing a b [c, c] = 0 := by
  by_cases h : c = b
  · subst c
    simp [crossing, parity, hab.symm]
  · simp [crossing, h]

private lemma crossing_edge {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d) :
    crossing a b [c, d, c, d] = if (a, b) = (c, d) then 1 else 0 := by
  by_cases hcb : c = b
  · subst c
    have hab' := ne_of_lt hab
    have had := ne_of_lt (lt_trans hab hcd)
    simp [crossing, parity, hab', hab'.symm, had.symm, (ne_of_lt hcd).symm]
  · by_cases hdb : d = b
    · subst d
      by_cases hac : a = c
      · subst c
        simp [crossing, parity, hcb]
      · have hab' := ne_of_lt hab
        simp [crossing, parity, hcb, hac, Ne.symm hac, hab'.symm]
    · simp [crossing, hcb, hdb, Ne.symm hdb]

-- Doubling each label supplies positive multiplicities without changing any crossing parity.
private lemma exists_padding {α : Type*} [DecidableEq α] (labels : List α) :
    ∃ w : List α, (∀ a ∈ labels, a ∈ w) ∧ (∀ a, parity a w = 0) ∧
      ∀ a b, a ≠ b → crossing a b w = 0 := by
  induction labels with
  | nil => exact ⟨[], by simp, by simp [parity], by simp [crossing]⟩
  | cons c labels ih =>
    obtain ⟨w, hmem, hpar, hcross⟩ := ih
    refine ⟨[c, c] ++ w, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · exact List.mem_append_right _ (hmem a ha)
    · intro a
      rw [parity_append, hpar, add_zero]
      exact parity_double a [c]
    · intro a b hab
      rw [crossing_append a b _ _ (hpar a), crossing_double_label c hab, hcross a b hab,
        zero_add]

theorem OMA.solution : type_of% @OMA.S_mo_181826.main := by
  intro n edges hEdges
  induction edges using Finset.induction_on with
  | empty =>
    obtain ⟨w, hmem, hpar, hcross⟩ := exists_padding (Finset.univ : Finset (Fin n)).toList
    refine ⟨w, fun a => ⟨hmem a (by simp), hpar a⟩, ?_⟩
    intro a b hab
    simpa using hcross a b (ne_of_lt hab)
  | @insert e edges he ih =>
    have he_lt := hEdges e (Finset.mem_insert_self e edges)
    obtain ⟨w, hw, hcross⟩ := ih (fun f hf => hEdges f (Finset.mem_insert_of_mem hf))
    let block := [e.1, e.2, e.1, e.2]
    refine ⟨block ++ w, ?_, ?_⟩
    · intro a
      refine ⟨List.mem_append_right _ (hw a).1, ?_⟩
      rw [parity_append, (hw a).2, add_zero]
      exact parity_double a [e.1, e.2]
    · intro a b hab
      rw [crossing_append a b _ _ (hw a).2, crossing_edge hab he_lt, hcross a b hab]
      by_cases hab_e : (a, b) = e
      · simp [hab_e, he]
      · simp [hab_e]
