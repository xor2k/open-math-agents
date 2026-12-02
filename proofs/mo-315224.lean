import OMAStatements.S_mo_315224

namespace OMA.P_mo_315224

open Set

/-- The circle-valued maps admitting a continuous real argument. -/
private def liftable : Subgroup C(Circle, Circle) where
  carrier := {f | ∃ a : C(Circle, ℝ), ∀ z, Circle.exp (a z) = f z}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun z => by simp [ha z, hb z]⟩
  inv_mem' := by
    rintro f ⟨a, ha⟩
    exact ⟨-a, fun z => by simp [ha z]⟩

private theorem liftable_clopen : IsClopen (liftable : Set C(Circle, Circle)) := by
  let U : Set Circle := ((↑) : Circle → ℂ) ⁻¹' Complex.slitPlane
  have hU : IsOpen U := Complex.isOpen_slitPlane.preimage continuous_subtype_val
  have hnear : {f : C(Circle, Circle) | range f ⊆ U} ∈
      nhds (1 : C(Circle, Circle)) :=
    (ContinuousMap.isOpen_setOfPred_range_subset hU).mem_nhds (by
      rintro _ ⟨z, rfl⟩
      exact Complex.one_mem_slitPlane)
  have hopen : IsOpen (liftable : Set C(Circle, Circle)) := by
    apply liftable.isOpen_of_mem_nhds
    refine Filter.mem_of_superset hnear ?_
    intro f hf
    have hcont : Continuous fun z : Circle => (f z : ℂ) :=
      continuous_subtype_val.comp f.continuous
    have hmaps : MapsTo (fun z : Circle => (f z : ℂ)) univ Complex.slitPlane :=
      fun z _ => hf (mem_range_self z)
    have harg : Continuous fun z : Circle => Complex.arg (f z : ℂ) :=
      continuousOn_univ.mp (Complex.continuousOn_arg.comp hcont.continuousOn hmaps)
    exact ⟨⟨_, harg⟩, fun z => Circle.exp_arg (f z)⟩
  exact ⟨liftable.isClosed_of_isOpen hopen, hopen⟩

private theorem id_not_liftable : ContinuousMap.id Circle ∉ liftable := by
  rintro ⟨a, ha⟩
  change ∀ z, Circle.exp (a z) = z at ha
  -- The two real lifts of the exponential agree at zero.
  have heq : (fun x : ℝ => a (Circle.exp x)) = fun x => x + a 1 := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq
      (a.continuous.comp Circle.exp.continuous) (continuous_id.add continuous_const) ?_ 0 ?_
    · funext x
      simp [ha]
    · simp
  have hperiod : a 1 = 2 * Real.pi + a 1 := by
    simpa only [Circle.exp_two_pi] using congrFun heq (2 * Real.pi)
  linarith [Real.pi_pos]

end OMA.P_mo_315224

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315224.main) := by
  intro h
  obtain ⟨t, ht⟩ := h 1 Circle
  have htrans : Continuous fun f : C(Circle, Circle) => f * t⁻¹ :=
    continuous_id.mul continuous_const
  have hid : ContinuousMap.id Circle ∈ connectedComponent (1 : C(Circle, Circle)) := by
    have hm := htrans.mapsTo_connectedComponent t (ht (ContinuousMap.id Circle))
    simpa only [mul_inv_cancel, mul_inv_cancel_right] using hm
  exact OMA.P_mo_315224.id_not_liftable
    (OMA.P_mo_315224.liftable_clopen.connectedComponent_subset
      (OMA.P_mo_315224.liftable.one_mem) hid)
