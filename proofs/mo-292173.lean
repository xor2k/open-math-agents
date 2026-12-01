import OMAStatements.S_mo_292173

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_292173.main := by
  intro F G X _ _ _ _ _ V _ _ _ g stalk T sectionAction
  let column (x : X) : Module.End F (∀ y, V y) :=
    (T.comp (LinearMap.single F V x)).comp (LinearMap.proj x)
  have hT : (∑ x : X, column x) = T := LinearMap.ext fun s => by
    simp only [LinearMap.sum_apply, column, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    rw [← map_sum, LinearMap.sum_single_apply]
  rw [← hT, map_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only [column]
  rw [LinearMap.trace_comp_comm']
  by_cases hx : g⁻¹ • x = x
  · rw [dif_pos hx]
    congr 1
    apply LinearMap.ext
    intro v
    have hsingle (y : X) (h : y = x) :
        Pi.single x v y = cast (congrArg (fun z => V x →ₗ[F] V z) h.symm)
          (LinearMap.id : V x →ₗ[F] V x) v := by
      subst y
      simp
    change T (Pi.single x v) x = _
    rw [sectionAction, LinearMap.comp_apply, hsingle _ hx]
  · rw [dif_neg hx]
    have hzero : (LinearMap.proj x).comp (T.comp (LinearMap.single F V x)) = 0 := by
      apply LinearMap.ext
      intro v
      change T (Pi.single x v) x = 0
      rw [sectionAction, Pi.single_eq_of_ne hx, map_zero]
    rw [hzero, map_zero]
