import OMAStatements.S_arxiv_2407_02734

open OMA.S_arxiv_2407_02734

theorem OMA.solution : type_of% @OMA.S_arxiv_2407_02734.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Q op inv ⟨_, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, b, c⟩; simp [sigma1, sigma1Inv, h2]
    · rintro ⟨a, b, c⟩; simp [sigma1, sigma1Inv, h3]
    · rintro ⟨a, b, c⟩; simp [sigma2, sigma2Inv, h2]
    · rintro ⟨a, b, c⟩; simp [sigma2, sigma2Inv, h3]
    · rintro ⟨a, b, c⟩; simp only [sigma1, sigma2]; rw [h4 c b a]
    all_goals rintro ⟨a, b, c⟩; rfl
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x; cases x <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
    · intro x y z; cases x <;> cases y <;> cases z <;> rfl
    · simp [sigma1, sigma2, virt1, virt2, dihedral3]
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro x; cases x <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
    · intro x y; cases x <;> cases y <;> rfl
    · intro x y z; cases x <;> cases y <;> cases z <;> rfl
    · rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl
    · rintro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> rfl
    · simp [prod3, virt1, mulS3]
