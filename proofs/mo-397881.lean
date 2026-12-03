import OMAStatements.S_mo_397881

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hscale
  constructor
  · intro hconv x hx y hy
    have hmid : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ S :=
      hconv hx hy (by norm_num) (by norm_num) (by norm_num)
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ∈ S :=
      hscale 2 (by norm_num) _ hmid
    simpa [smul_add, smul_smul] using h2
  · intro hadd x hx y hy a b ha hb _
    exact hadd (a • x) (hscale a ha x hx) (b • y) (hscale b hb y hy)
