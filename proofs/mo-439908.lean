import OMAStatements.S_mo_439908

open Matrix MvPolynomial OMA.S_mo_439908

theorem OMA.solution : type_of% @OMA.S_mo_439908.main := by
  constructor
  · rintro ⟨f, hf, hsign⟩
    have h := hf (hsign 1)
    norm_num at h
  intro K V E _ src dst n m d c big
  constructor
  · intro M N h
    funext e i j
    exact congrFun (congrFun (congrFun h e) (Sum.inl i)) (Sum.inl j)
  constructor
  · intro M g
    funext e
    simp [pad, padBase, fromBlocks_multiply]
  intro S
  let includeCoord : Coords src dst d → Coords src dst big :=
    fun ⟨e, i, j⟩ => ⟨e, Sum.inl i, Sum.inl j⟩
  have pad_zero_off (M : Rep K src dst d) (x : Coords src dst big)
      (hx : x ∉ Set.range includeCoord) : point (pad (c := c) M) x = 0 := by
    rcases x with ⟨e, i, j⟩
    rcases i with i | i <;> rcases j with j | j
    · exact (hx ⟨⟨e, i, j⟩, rfl⟩).elim
    all_goals rfl
  refine ⟨rename includeCoord '' S ∪ X '' (Set.range includeCoord)ᶜ, ?_⟩
  ext N
  constructor
  · rintro ⟨M, hM, rfl⟩
    intro p hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨x, hx, rfl⟩
    · rw [eval_rename]
      exact hM q hq
    · rw [eval_X]
      exact pad_zero_off M x hx
  · intro hN
    let M : Rep K src dst d := fun e => (N e).toBlocks₁₁
    have hOff (x : Coords src dst big) (hx : x ∉ Set.range includeCoord) : point N x = 0 := by
      simpa only [eval_X] using hN (X x) (Or.inr ⟨x, hx, rfl⟩)
    refine ⟨M, ?_, ?_⟩
    · intro p hp
      have h := hN (rename includeCoord p) (Or.inl ⟨p, hp, rfl⟩)
      rw [eval_rename] at h
      exact h
    · funext e i j
      change point (pad (c := c) M) ⟨e, i, j⟩ = point N ⟨e, i, j⟩
      by_cases hx : (⟨e, i, j⟩ : Coords src dst big) ∈ Set.range includeCoord
      · rcases hx with ⟨⟨e', i', j'⟩, hx⟩
        rw [← hx]
        rfl
      · exact (pad_zero_off M _ hx).trans (hOff _ hx).symm
