import OMAStatements.S_mo_221804

open OMA.S_mo_221804

theorem OMA.solution : type_of% @OMA.S_mo_221804.main := by
  intro m k p c hc d
  constructor
  · rintro ⟨a,b,_,_,ha,hb,rfl⟩ i hi hj
    simp [ha i hj, hb i hi]
  · intro h
    refine ⟨fun i => if i < 0 then 0 else c i, fun i => if i < 0 then c i else 0,
      hc.subset ?_, hc.subset ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Function.mem_support] at *
      split at hi <;> simp_all
    · intro i hi
      simp only [Function.mem_support] at *
      split at hi <;> simp_all
    · intro i hi
      simp [hi]
    · intro i hi
      dsimp only
      split
      · exact h i hi (by assumption)
      · rfl
    · funext i
      by_cases hi : i < 0 <;> simp [hi]
