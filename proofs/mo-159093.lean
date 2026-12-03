import OMAStatements.S_mo_159093
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f h hc
  refine ⟨?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h1 : Filter.Tendsto (fun n => dist (fs n x) (fs n y)) Filter.atTop (nhds (dist (f x) (f y))) :=
      (hc x hx).dist (hc y hy)
    exact le_of_tendsto h1 (Filter.Eventually.of_forall fun n =>
      (lipschitzOnWith_iff_dist_le_mul.mp (h n).1) x hx y hy)
  · have := hc 0 (by simp)
    simp only [fun n => (h n).2] at this
    exact (tendsto_nhds_unique tendsto_const_nhds this).symm
