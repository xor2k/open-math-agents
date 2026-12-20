import OMAStatements.S_mo_441604
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_441604.main := by
  intro K _ a ha ha1 h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b x y z
    simp only [OMA.S_mo_441604.act, OMA.S_mo_441604.ab]; grind
  · intro b c d x z w
    refine ⟨-((1-b*b)*x + OMA.S_mo_441604.ab c d z w)/(a*a-1), ?_, ?_⟩
    · simp only [OMA.S_mo_441604.ab] at *
      grind
    · intro r hr
      simp only [OMA.S_mo_441604.ab] at *
      grind
  · intro t u v ht
    grind
  · simp only [OMA.S_mo_441604.ab]; grind
  · simp only [OMA.S_mo_441604.ab]; grind
  · intro h e f h1 h3 h4
    grind
  · norm_num
