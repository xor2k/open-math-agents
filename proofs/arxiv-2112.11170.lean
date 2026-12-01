import OMAStatements.S_arxiv_2112_11170

open CategoryTheory CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11170.main := by
  intro C _ _ _ _ _ _ _ I _ _ X Y Z A B D f g a a' b b' d d' hf hg hfg hA hB
  have hf' : I.trW f := (I.trW_iff_of_distinguished _ hf).2 hA
  have hg' : I.trW g := (I.trW_iff_of_distinguished _ hg).2 hB
  exact (I.trW_iff_of_distinguished _ hfg).1 (I.trW.comp_mem f g hf' hg')
