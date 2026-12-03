import OMAStatements.S_mo_402538

open OMA.S_mo_402538

theorem OMA.solution : type_of% @OMA.S_mo_402538.main := by
  intro X _ pool selected hs x y hy hx
  have hsub : selected ⊆ insert x selected := Set.subset_insert x selected
  have hle : Metric.infDist y (insert x selected) ≤ Metric.infDist y selected := by
    first
    | exact Metric.infDist_le_infDist_of_subset hs hsub
    | exact Metric.infDist_anti hs hsub
    | exact?
  exact hle.trans (hx y hy)
