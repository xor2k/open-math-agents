import OMAStatements.S_mo_479512
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_479512.main := by
  intro ι _ _ bdy j hlo hhi
  dsimp only
  have hmass :
      OMA.S_mo_479512.massNorm (bdy + Pi.single j 1) -
        OMA.S_mo_479512.massNorm (bdy - Pi.single j 1) = 2 * bdy j := by
    unfold OMA.S_mo_479512.massNorm
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      rw [abs_of_nonneg (by linarith : 0 ≤ bdy j + 1),
        abs_of_nonpos (sub_nonpos.mpr hhi)]
      linarith
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  refine ⟨hmass, ?_⟩
  rw [hmass]
  rcases lt_trichotomy (bdy j) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg (by linarith : 2 * bdy j < 0), Real.sign_of_neg hneg]
  · simp [hzero]
  · rw [Real.sign_of_pos (by linarith : 0 < 2 * bdy j), Real.sign_of_pos hpos]
