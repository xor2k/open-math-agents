import OMAStatements.S_mo_395137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395137.main := by
  intro u hT _ hc1 hc2 hpos hpde
  set g := fun t => deriv (fun x => deriv (fun y => u t y) x) 0 with hgdef
  set h := fun t => deriv (fun s => u s 0) t with hhdef
  have hcl : IsClosed {t : ℝ | g t + Real.exp (2 * h t) = 0} :=
    isClosed_eq (hc2.add (Real.continuous_exp.comp (continuous_const.mul hc1))) continuous_const
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {t : ℝ | g t + Real.exp (2 * h t) = 0} := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have e := hpde t ht 0 h0
    have p := hpos t ht 0 h0
    simp only [Set.mem_setOf_eq, hgdef, hhdef]
    rw [e, Real.exp_log p]; ring
  have h1 : (1 : ℝ) ∈ {t : ℝ | g t + Real.exp (2 * h t) = 0} := by
    apply hcl.closure_subset_iff.mpr hsub
    rw [closure_Ioo (by norm_num)]; norm_num
  have hg1 : g 1 = 0 := by
    simp only [hgdef]
    have hev : (fun x => deriv (fun y => u 1 y) x) =ᶠ[nhds (0:ℝ)] fun _ => (0:ℝ) := by
      have hm : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hm] with x hx
      have hloc : (fun y => u 1 y) =ᶠ[nhds x] fun _ => (0:ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        exact hT y hy
      rw [hloc.deriv_eq]; simp
    rw [hev.deriv_eq]; simp
  simp only [Set.mem_setOf_eq, hg1, zero_add] at h1
  exact (Real.exp_pos _).ne' h1
