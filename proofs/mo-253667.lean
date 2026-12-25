import OMAStatements.S_mo_253667

/-!
Source: https://mathoverflow.net/questions/253667
Credit: @Kay0k1

Degree-zero analytic coefficients on the complex line. Compatible holomorphic functions on an arbitrary open cover glue uniquely to a holomorphic function. This verifies descent for global sections only, without spectrum-valued refinement.
-/

open OMA.S_mo_253667

theorem OMA.solution : type_of% @OMA.S_mo_253667.main := by
  intro I U f op cov hol compat
  choose k hk using cov
  let g := fun z => f (k z) z
  have agree (i) (z) (hz : z ∈ U i) : g z = f i z := compat _ _ _ (hk z) hz
  refine ⟨g, ⟨?_,agree⟩, ?_⟩
  · intro z
    have hn := (op (k z)).mem_nhds (hk z)
    apply ((hol (k z) z (hk z)).differentiableAt hn).congr_of_eventuallyEq
    exact Filter.eventually_of_mem hn (fun w hw => agree _ w hw)
  · intro h hh
    funext z
    exact hh.2 _ _ (hk z)
