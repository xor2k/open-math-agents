import OMAReductions.R_arxiv_1810_06660_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_arxiv_1810_06660_R1_H1_R1.H2 := by
  intro n k ℓ μ G _ hSRG _ hkn _ _ _ _ _
  have hn : 0 < n := by omega
  exact OMA.R_arxiv_1810_06660_R1.lineGraph_chromaticNumber_eq_iff_colorable G hSRG.regular hn
