import OMAStatements.S_mo_361212

open OMA.S_mo_361212

private noncomputable def mo361212Warp (t : ℝ) : ℝ := 1 + t ^ 2 / 2

private lemma mo361212Warp_deriv : deriv mo361212Warp = id := by
  funext t
  change deriv (fun u : ℝ => 1 + u ^ 2 / 2) t = t
  have h := (hasDerivAt_const t (1 : ℝ)).add (((hasDerivAt_id t).pow 2).div_const 2)
  change HasDerivAt (fun u : ℝ => 1 + u ^ 2 / 2)
    (0 + (2 : ℝ) * t ^ (2 - 1 : ℕ) * 1 / 2) t at h
  convert h.deriv using 1 <;> norm_num <;> ring

private lemma mo361212Nonpositive (f : ℝ → ℝ) : NonpositiveSpacelike f := by
  intro t P hP h
  subst P
  have hv : (1, 0) ≠ (0 : ℝ × ℝ) := by
    intro he
    have := congrArg Prod.fst he
    norm_num at this
  have hh := h (1, 0) (Submodule.mem_top) hv
  norm_num [normSq] at hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361212.main) := by
  intro h
  have hf : ContDiff ℝ ⊤ mo361212Warp := by
    unfold mo361212Warp
    fun_prop
  have hp (t : ℝ) : 0 < mo361212Warp t := by
    unfold mo361212Warp
    positivity
  have hsc : SimplyConnectedSpace (ℝ × ℝ) := by infer_instance
  have hzero : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    funext s
    simp
  have hid : deriv (id : ℝ → ℝ) = fun _ => 1 := by
    funext s
    simp
  have hone : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by
    funext s
    simp
  have hg : SpacelikeGeodesic mo361212Warp (fun _ => 0) id := by
    refine ⟨contDiff_const, contDiff_id, fun s => ?_⟩
    rw [hzero, hid, hone, mo361212Warp_deriv]
    norm_num [normSq, mo361212Warp]
  have hj : Jacobi mo361212Warp (fun _ => 0) id Real.sin (fun _ => 0) := by
    refine ⟨Real.contDiff_sin, contDiff_const, fun s => ?_⟩
    rw [Real.deriv_sin, Real.deriv_cos, hzero, hid, mo361212Warp_deriv, hid]
    norm_num [mo361212Warp]
  apply h mo361212Warp hf hp hsc (mo361212Nonpositive _) _ _ hg 0 Real.pi Real.pi_pos
  refine ⟨Real.sin, fun _ => 0, hj, ?_, ?_, Real.pi / 2, ?_, ?_⟩
  · simp
  · simp
  · exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  · intro he
    have := congrArg Prod.fst he
    norm_num at this
