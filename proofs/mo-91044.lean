import OMAStatements.S_mo_91044

theorem OMA.solution : type_of% @OMA.S_mo_91044.main := by
  intro n 𝒜 h𝒜
  -- adapted from `dhj_two` in proofs/Erdos142.erdos_142.variants.lower.R3.H2.R1.H1.lean
  simpa only [Fintype.card_fin] using h𝒜.sperner
