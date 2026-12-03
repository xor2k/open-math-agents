import OMAStatements.S_arxiv_2405_19090

open OMA.S_arxiv_2405_19090

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_19090.main := by
  intro k h s a b dimHalf eps hk hd hb
  fin_cases eps <;>
    norm_num at hb ⊢ <;>
    rw [hb, hd] <;>
    unfold conformalWeight unitarityThreshold <;>
    norm_num <;>
    field_simp [hk] <;>
    ring
