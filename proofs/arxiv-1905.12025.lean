import OMAStatements.S_arxiv_1905_12025

open OMA.S_arxiv_1905_12025

lemma reverse_prod_conj_1905_12025 {G H : Type} [Group G] [Group H]
    (π θ : G →* H) (factors : List G) (p : H)
    (h : ∀ (left right : List G) (g : G), factors = left ++ g :: right →
      θ g = (p * π left.prod) * π g * (p * π left.prod)⁻¹) :
    θ factors.reverse.prod = p * π factors.prod * p⁻¹ := by
  induction factors generalizing p with
  | nil => simp
  | cons a tail ih =>
    have ha : θ a = p * π a * p⁻¹ := by
      simpa using h [] tail a rfl
    have ht : θ tail.reverse.prod =
        (p * π a) * π tail.prod * (p * π a)⁻¹ := by
      apply ih
      intro left right g he
      have hs : a :: tail = (a :: left) ++ g :: right :=
        congrArg (List.cons a) he
      simpa only [List.prod_cons, map_mul, mul_assoc] using h (a :: left) right g hs
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, map_mul, ht, ha,
      List.prod_cons, map_mul]
    group

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_12025.main := by
  intro G H _ _ factors π θ h
  simpa only [one_mul, inv_one, mul_one] using
    (reverse_prod_conj_1905_12025 π θ factors 1 (by simpa only [one_mul] using h))
