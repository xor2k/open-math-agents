import OMAStatements.S_mo_368083
open OMA.S_mo_368083

private lemma minimal_of_gap_one (m : ℤ × ℤ) (hy : 0 < m.2)
    (hx : m.1 = 2 * m.2 + 1) : InteriorMinimal m := by
  refine ⟨⟨hy, by omega⟩, ?_⟩
  rintro ⟨p, q, hp, hq, he⟩
  change 0 < p.2 ∧ 2 * p.2 < p.1 at hp
  change 0 < q.2 ∧ 2 * q.2 < q.1 at hq
  have he₁ : m.1 = p.1 + q.1 := congrArg Prod.fst he
  have he₂ : m.2 = p.2 + q.2 := congrArg Prod.snd he
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_368083.main) := by
  intro h
  have h₅ : InteriorMinimal ((5, 2) : ℤ × ℤ) :=
    minimal_of_gap_one (5, 2) (by norm_num) (by norm_num)
  have h₇ : InteriorMinimal ((7, 3) : ℤ × ℤ) :=
    minimal_of_gap_one (7, 3) (by norm_num) (by norm_num)
  have hn : (S (5, 2)).Nonempty := by
    refine ⟨(1, -2), ?_⟩
    change (0 ≤ (1 : ℤ) ∧ 0 ≤ 2 * 1 + (-2 : ℤ)) ∧
      (1 : ℤ) * 5 + (-2 : ℤ) * 2 = 1
    norm_num
  have hs : S (5, 2) = S (7, 3) := by
    ext u
    change
      ((0 ≤ u.1 ∧ 0 ≤ 2 * u.1 + u.2) ∧ u.1 * 5 + u.2 * 2 = 1) ↔
      ((0 ≤ u.1 ∧ 0 ≤ 2 * u.1 + u.2) ∧ u.1 * 7 + u.2 * 3 = 1)
    constructor
    all_goals
      rintro ⟨⟨ha, hb⟩, hc⟩
      have hz : 2 * u.1 + u.2 = 0 := by
        by_contra hne
        have hp : 1 ≤ 2 * u.1 + u.2 := by omega
        omega
      exact ⟨⟨ha, hb⟩, by omega⟩
  have he : ((5, 2) : ℤ × ℤ) = (7, 3) := h _ _ h₅ h₇ hn hs
  have hf : (5 : ℤ) = 7 := congrArg Prod.fst he
  omega
