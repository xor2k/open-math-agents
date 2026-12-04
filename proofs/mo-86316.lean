import OMAStatements.S_mo_86316

open OMA.S_mo_86316

theorem OMA.solution : type_of% @OMA.S_mo_86316.main := by
  intro α β γ P Q preEval postEval inst complete T p
  constructor
  · rintro ⟨q, hq⟩ x y hxy
    calc
      preEval p x = postEval q (T x) := (hq x).symm
      _ = postEval q (T y) := congrArg (postEval q) hxy
      _ = preEval p y := hq y
  · intro h
    classical
    let g : β → γ := fun y =>
      if hy : ∃ x, T x = y then preEval p (Classical.choose hy) else default
    obtain ⟨q, hq⟩ := complete g
    refine ⟨q, fun s => (hq (T s)).trans ?_⟩
    have hs : ∃ x, T x = T s := ⟨s, rfl⟩
    change (if hy : ∃ x, T x = T s then preEval p (Classical.choose hy) else default) =
      preEval p s
    rw [dif_pos hs]
    exact h _ _ (Classical.choose_spec hs)
