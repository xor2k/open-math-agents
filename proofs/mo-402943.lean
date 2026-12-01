import OMAStatements.S_mo_402943

namespace OMA.P_mo_402943

open OMA.S_mo_402943

private noncomputable def shear (a : ℝ) (p v : V) : Field :=
  fun z i => v i + (if i = 0 then a else 0) * (z.2 1 - p 1)

private theorem shear_sol (μ a : ℝ) (p v : V) : Sol μ p v (shear a p v) := by
  refine ⟨?_, ?_, ?_⟩
  · apply contDiff_pi.mpr
    intro i
    exact contDiff_const.add (contDiff_const.mul
      (((contDiff_apply (𝕜 := ℝ) (E := ℝ) 1).comp contDiff_snd).sub contDiff_const))
  · intro t
    ext i
    simp [shear]
  · have hD (i) (z) : D i (fun y => shear a p v y i) z = 0 := by
      by_cases hi : i = 1
      · subst i
        simp [D, shear, show (1 : Fin 3) ≠ 0 by decide]
      · simp [D, shear, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hi)]
    have hDD (i) (z) : D i (D i (fun y => shear a p v y i)) z = 0 := by
      rw [show D i (fun y => shear a p v y i) = (fun _ => 0) from funext (hD i)]
      simp [D]
    intro z
    have htime : deriv (fun t => ∑ i, (shear a p v (t, z.2) i)^2) z.1 = 0 := by
      simp [shear]
    simp [htime, hD, hDD]

end OMA.P_mo_402943

open OMA.P_mo_402943 OMA.S_mo_402943

/-- The constant field and a stationary shear both take the prescribed value at `p`. -/
theorem OMA.solution : type_of% @OMA.S_mo_402943.main := by
  intro μ p v
  refine ⟨shear 0 p v, shear 1 p v, shear_sol μ 0 p v, shear_sol μ 1 p v, ?_⟩
  intro heq
  have h := congrArg (fun u : Field => u (0, p + Pi.single 1 1) 0) heq
  simp [shear, Pi.add_apply] at h
