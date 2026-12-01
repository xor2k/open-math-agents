import OMAStatements.S_mo_141868

theorem OMA.solution : type_of% @OMA.S_mo_141868.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ K push v dv hv hcont
    have hderiv : deriv v = dv := funext fun t => (hv t).deriv
    simpa only [Equiv.symm_apply_apply, hderiv] using And.intro hv hcont
  · intro X E _ _ D V u v du dv hpull hD hu hv hcont
    have hmaterial (t : ℝ) (x : X) :
        du t x (1, 0) + du t x (0, V t x) = dv t x := by
      -- adapted from `block_deriv` in mo-246858.lean
      have hpath : HasDerivAt (fun s => (s, D s x)) (1, V t x) t :=
        (hasDerivAt_id t).prodMk (hD t x)
      have hcomp : HasDerivAt (fun s => u (s, D s x)) (du t x (1, V t x)) t :=
        (hu t x).comp_hasDerivAt t hpath
      have hpull_x : (fun s => u (s, D s x)) = (fun s => v s x) :=
        funext fun s => hpull s x
      rw [hpull_x] at hcomp
      have hsplit : ((1 : ℝ), (0 : E)) + (0, V t x) = (1, V t x) := by
        ext <;> simp
      rw [← map_add, hsplit]
      exact hcomp.unique (hv t x)
    refine ⟨hmaterial, ?_⟩
    intro x
    simpa only [hmaterial] using hcont x
  · intro d w hd0 hd hw
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp [hd0]
    · intro t x
      simp
    · intro t x
      exact (hd t).const_add x
    · intro t x
      exact HasDerivAt.const_sub x (hd t)
    · intro t x
      exact (hasDerivAt_id x).sub_const (d t)
    · intro hneg
      apply hw
      have hnegneg : Continuous (fun t => -(-w t)) := hneg.neg
      simpa only [neg_neg] using hnegneg
    · simpa only [neg_add_cancel] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
