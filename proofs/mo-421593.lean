import OMAStatements.S_mo_421593
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421593.main := by
  intro G B _ _ _ n P Q hP hQ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g
    rw [smul_sub, smul_comm n g Q, hQ, hP g, sub_self]
  · intro g h
    rw [mul_smul, smul_sub]
    abel
  · intro Q' hQ'
    refine ⟨by rw [smul_sub, hQ', hQ, sub_self], fun g ↦ ?_⟩
    rw [smul_sub]
    abel
  · constructor
    · rintro ⟨T, hT, hcob⟩
      refine ⟨Q - T, fun g ↦ ?_, by rw [smul_sub, hQ, hT, sub_zero]⟩
      have hg := hcob g
      rw [smul_sub]
      calc g • Q - g • T = (g • Q - Q) + Q - g • T := by abel
        _ = (g • T - T) + Q - g • T := by rw [hg]
        _ = Q - T := by abel
    · rintro ⟨R, hR, hnR⟩
      refine ⟨Q - R, by rw [smul_sub, hQ, hnR, sub_self], fun g ↦ ?_⟩
      rw [smul_sub, hR g]
      abel
