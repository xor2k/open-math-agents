import OMAStatements.S_arxiv_2003_12123
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_12123.main := by
  intro n lt ⟨H, _, hc⟩
  have tr : ∀ x y z, lt x y → lt y z → lt x z := fun x y z => H.trans x y z
  have sym : ∀ x y, OMA.S_arxiv_2003_12123.Inc lt x y → OMA.S_arxiv_2003_12123.Inc lt y x :=
    fun x y ⟨h1, h2, h3⟩ => ⟨fun h => h1 h.symm, h3, h2⟩
  constructor
  · rintro ⟨a, b, c, d, h1, h2, i1, i4⟩
    have hdb : OMA.S_arxiv_2003_12123.Inc lt d b := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact i1.2.2 h1
      · intro h; exact i1.2.2 (tr _ _ _ h h1)
      · intro h; exact i4.2.2 (tr _ _ _ h2 h)
    have e1 := hc d c b h2 i4 hdb
    have e2 := hc d b a h1 hdb (sym _ _ i1)
    exact absurd (lt_trans e2.1 e1.2) (lt_irrefl _)
  · rintro ⟨a, b, c, d, h1, h2, i1, i2⟩
    have bd : OMA.S_arxiv_2003_12123.Inc lt b d := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact i1.2.2 h2
      · intro h; exact i1.2.2 (tr _ _ _ h h2)
      · intro h; exact i2.2.2 (tr _ _ _ h h1)
    have ca : OMA.S_arxiv_2003_12123.Inc lt c a := by
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl; exact i2.2.2 h2
      · intro h; exact i2.2.2 (tr _ _ _ h2 h)
      · intro h; exact i1.2.2 (tr _ _ _ h1 h)
    have e1 := hc c b a h1 i1 ca
    have e2 := hc a d c h2 i2 (sym _ _ ca)
    exact absurd (lt_trans e1.2 e2.2) (lt_irrefl _)
