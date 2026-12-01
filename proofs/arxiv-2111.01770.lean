import OMAStatements.S_arxiv_2111_01770

open OMA.S_arxiv_2111_01770

private theorem towerDifferential_eq (j : ℕ) (x : ZMod 2) :
    towerDifferential j x = (0, if Even j then x else 0) := by
  by_cases hj : Even j
  · have hle : j ≤ 2 * j + 1 := by omega
    have hsub : 2 * j + 1 - j = j + 1 := by omega
    have hodd : Odd (j + 1) := by
      rw [Nat.odd_iff]
      have hmod := Nat.even_iff.mp hj
      omega
    simp [towerDifferential, hj, rightSquare, hle, hsub, hodd,
      Nat.choose_succ_self_right, hj.natCast_zmod_two]
  · simp [towerDifferential, hj]

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01770.main := by
  constructor
  · intro j
    have h : ¬ Odd (2 * j + 1 - 1) := by
      rw [Nat.odd_iff]
      omega
    simp only [rightSquare, h, and_false, if_false]
  · intro j _
    constructor
    · intro c hc
      refine ⟨fun _ => rfl, ?_⟩
      by_cases hj : Even j
      · simp [towerDifferential_eq, hj, hc hj]
      · simp [towerDifferential_eq, hj]
    · intro z hz hdz
      refine ⟨z.1, ⟨?_, ?_⟩, ?_⟩
      · intro hj
        simpa [towerDifferential_eq, hj] using congrArg Prod.snd hdz
      · by_cases hj : Even j
        · exact ⟨z.2, by simp [towerDifferential_eq, hj]⟩
        · refine ⟨0, Prod.ext ?_ ?_⟩
          · simp [towerDifferential_eq, hj]
          · simpa [towerDifferential_eq, hj] using hz hj
      · rintro c ⟨_, x, hx⟩
        simpa [towerDifferential_eq] using (congrArg Prod.fst hx).symm
