import OMAStatements.S_mo_350082

open OMA.S_mo_350082

private theorem mem_candidates_length (n : ℕ) (l : List (Fin n)) :
    l ∈ candidates n l.length := by
  induction l with
  | nil => simp [candidates]
  | cons v l ih =>
    rw [List.length_cons, candidates]
    exact List.mem_flatMap.mpr
      ⟨l, ih, List.mem_map_of_mem (List.mem_finRange v)⟩

-- adapted from `cycle_length_le` in proofs/Arxiv.2606.03696.bondy_conjecture.variants.three.lean
private theorem tour_interior_length_lt {W : Type*} [AddMonoid W] {n : ℕ}
    {G : SimpleGraph (Fin n)} {w : Fin n → Fin n → W} {s : Fin n}
    {target : W} {l : List (Fin n)} (h : IsTour G w s target l) : l.length < n := by
  exact Nat.lt_of_succ_le (by
    simpa only [List.length_cons, Fintype.card_fin] using h.2.1.length_le_card)

theorem OMA.solution : type_of% @OMA.S_mo_350082.main := by
  intro W _ _ n G _ w s target
  dsimp only
  intro l
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_flatMap, List.mem_range]
  exact ⟨And.right, fun h =>
    ⟨⟨l.length, tour_interior_length_lt h, mem_candidates_length n l⟩, h⟩⟩
