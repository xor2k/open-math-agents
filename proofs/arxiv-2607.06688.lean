import OMAStatements.S_arxiv_2607_06688

open OMA.S_arxiv_2607_06688

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U _ J hJ ω hω _ μ p t hp df v hd hdual hflow
  have hsum := hω (p t) hp (v + J v)
  simp only [map_add, add_apply, hω (p t) hp v,
    hω (p t) hp (J v), zero_add, add_zero] at hsum
  have hskew : ω (p t) (J v) v = -ω (p t) v (J v) := by
    linarith only [hsum]
  have hmetric :
      metricSq J (ω (p t) v) (ω (p t) (J v)) v = ω (p t) v (J v) := by
    rw [metricSq, hJ, map_neg, hskew, neg_neg]
    ring
  have hderiv : df (-(J v)) = -metricSq J (ω (p t) v) (ω (p t) (J v)) v := by
    rw [hmetric, ← hdual, map_neg]
  rw [← hderiv]
  exact hd.comp_hasDerivAt t hflow
