import OMAStatements.S_mo_420655

theorem OMA.solution : type_of% @OMA.S_mo_420655.main := by
  intro H _ _ d A hsym
  have hom (c : ℂ) (v : H) :
      A (fun _ => c • v) = c ^ d * A (fun _ => v) := by
    simpa using A.map_smul_univ (fun _ => c) (fun _ => v)
  have deriv (v w : H) :
      fderiv ℂ (fun x : H => A (fun _ => x)) v w =
        ∑ i : Fin d, A (Function.update (fun _ => v) i w) := by
    let D : H →L[ℂ] (Fin d → H) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ H)
    exact DFunLike.congr_fun ((A.hasFDerivAt (D v)).comp v D.hasFDerivAt).fderiv w |>.trans
      (A.linearDeriv_apply (D v) (D w))
  refine ⟨hom, ?_, ?_, ?_⟩
  · intro c v hc
    rw [hom, mul_eq_zero, or_iff_right (pow_ne_zero d hc)]
  · intro hd v w
    let j : Fin d := ⟨0, hd⟩
    have swap (i : Fin d) : A (Function.update (fun _ => v) i w) =
        A (Function.update (fun _ => v) j w) := by
      rw [← hsym (Equiv.swap i j) (Function.update (fun _ => v) i w),
        Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_left]
      rfl
    rw [deriv]
    simp [swap, nsmul_eq_mul, j]
  · intro v
    rw [deriv]
    simp [Function.update_eq_self, nsmul_eq_mul]
