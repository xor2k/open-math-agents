import OMAStatements.S_mo_369888

open OMA.S_mo_369888 Filter
open scoped Topology

namespace OriginIdeal

private def J : DifferentialIdeal where
  mem x f := AnalyticAt ℂ f x ∧ (x = 0 → f =ᶠ[𝓝 x] fun _ => 0)
  analytic h := h.1
  congr h e := ⟨h.1.congr e, fun hx => e.symm.trans (h.2 hx)⟩
  local_mem := by
    intro x f h
    by_cases hx : x = 0
    · subst x
      filter_upwards [h.1.eventually_analyticAt] with y hy
      exact ⟨hy, by rintro rfl; exact h.2 rfl⟩
    · filter_upwards [h.1.eventually_analyticAt, isOpen_compl_singleton.mem_nhds hx] with y hy hn
      exact ⟨hy, fun he => (hn he).elim⟩
  zero_mem _ := ⟨analyticAt_const, fun _ => EventuallyEq.rfl⟩
  sub_mem := by
    intro x f g hf hg
    refine ⟨hf.1.sub hg.1, fun hx => ?_⟩
    filter_upwards [hf.2 hx, hg.2 hx] with z hz hw
    exact sub_eq_zero.mpr (hz.trans hw.symm)
  mul_mem := by
    intro x f g hf hg
    refine ⟨hf.mul hg.1, fun hx => ?_⟩
    filter_upwards [hg.2 hx] with z hz
    exact (congrArg (f z * ·) hz).trans (mul_zero _)
  deriv_mem := by
    intro x f h
    refine ⟨h.1.deriv, fun hx => ?_⟩
    simpa only [deriv_const'] using (h.2 hx).deriv

end OriginIdeal

open OriginIdeal

theorem OMA.solution : type_of% @OMA.S_mo_369888.main := by
  refine ⟨J, fun h => ?_⟩
  obtain ⟨U, ho, hu, n, b, hb, basis⟩ := h 0
  cases n with
  | zero =>
    obtain ⟨c, _, hc, _⟩ := basis 0 hu (fun _ => 1) analyticAt_const
    have he := (hc.2 rfl).eq_of_nhds
    simp at he
  | succ n =>
    have hU : U ∈ 𝓝[≠] (0 : ℂ) := mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu)
    obtain ⟨y, hy, hn⟩ := Filter.nonempty_of_mem (inter_mem hU self_mem_nhdsWithin)
    have hne : y ≠ 0 := hn
    obtain ⟨c, _, _, uniq⟩ := basis y hy (fun _ => 0) analyticAt_const
    have eq (a : ℂ) : c 0 y = a := by
      apply EventuallyEq.eq_of_nhds (f := c 0) (g := fun _ => a)
      refine uniq (fun _ _ => a) (fun _ => analyticAt_const) ?_ 0
      refine ⟨analyticAt_const.sub ?_, fun he => (hne he).elim⟩
      exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hb i y hy)
    exact zero_ne_one ((eq 0).symm.trans (eq 1))
