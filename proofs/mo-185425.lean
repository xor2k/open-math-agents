import OMAStatements.S_mo_185425

-- The MathOverflow post (question 185425) routes through a single landmark.
-- Choose the landmark that minimizes the sum of the two supplied walk lengths.
theorem OMA.solution : type_of% @OMA.S_mo_185425.main := by
  intro V _ G T hT
  let _ : Nonempty T := hT.coe_sort
  have existsBest (cost : T → ℕ) : ∃ t, ∀ a, cost t ≤ cost a := Finite.exists_min cost
  choose best hbest using existsBest
  let cost (x y : V) (X : (a : T) → G.Walk x a.val)
      (Y : (a : T) → G.Walk y a.val) (a : T) : ℕ :=
    (X a).length + (Y a).length
  refine ⟨fun x y X Y =>
    let t := best (cost x y X Y)
    (X t).append (Y t).reverse, ?_⟩
  intro x y X Y hX hY a
  simpa only [cost, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
    hX a, hY a] using hbest (cost x y X Y) a
