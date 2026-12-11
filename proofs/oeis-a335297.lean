import OMAStatements.S_oeis_a335297

open OMA.S_oeis_a335297 in
theorem OMA.solution : type_of% @OMA.S_oeis_a335297.main := by
  intro n m _ hm hr
  have hne : a (n + 1) ≠ 0 := by omega
  have hrec : IsRecord (a (n + 1)) := Nat.nth_mem_of_ne_zero hne
  have h1 := hrec.2 (a (n + 1) + 1) (by omega)
  have h0 : (0:ℚ) ≤ ratio (a (n + 1) + 1) := by
    unfold ratio; positivity
  have hpos : 0 < ratio m := by linarith
  have hd : d m ≠ 0 := by
    intro h
    unfold ratio at hpos
    rw [h] at hpos
    simp at hpos
  have hne2 : (halfGaps m).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    apply hd
    unfold d
    rw [hc, Nat.sInf_empty]
  obtain ⟨g, p, q, hpq, _⟩ := hne2
  exact ⟨p, q, hpq⟩
