import OMAStatements.S_mo_379520
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379520.main := by
  intro V _ _ G _
  constructor
  · rintro ⟨a, b, c, d, -, hac, -, -, hbd, -, hab, hbc, hcd, hda⟩
    refine ⟨a, c, hac, ?_⟩
    rw [Finset.one_lt_card]
    refine ⟨b, ?_, d, ?_, hbd⟩
    · simp [hab, hbc.symm]
    · simp [hda.symm, hcd]
  · rintro ⟨a, c, hac, hcard⟩
    rw [Finset.one_lt_card] at hcard
    rcases hcard with ⟨b, hb, d, hd, hbd⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hd
    rcases hb with ⟨hab, hcb⟩
    rcases hd with ⟨had, hcd⟩
    refine ⟨a, b, c, d, hab.ne, hac, had.ne, hcb.ne.symm, hbd, hcd.ne,
      hab, hcb.symm, hcd, had.symm⟩
