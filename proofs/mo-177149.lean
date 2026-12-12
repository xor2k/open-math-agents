import OMAStatements.S_mo_177149

theorem OMA.solution : type_of% @OMA.S_mo_177149.main := by
  intro E _ _
  have lower (P : E →L[ℝ] E) (hp : P.comp P = P) (hn : P ≠ 0) : (1 : ℝ) ≤ ‖P‖ := by
    obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
      by_contra! h
      exact hn (ContinuousLinearMap.ext h)
    have h := P.le_opNorm (P x)
    rw [show P (P x) = P x from DFunLike.congr_fun hp x] at h
    have hpos : 0 < ‖P x‖ := norm_pos_iff.mpr hx
    exact le_of_mul_le_mul_right (by rwa [one_mul]) hpos
  refine ⟨lower, ?_, ?_⟩
  · intro P hp
    let Q := ContinuousLinearMap.id ℝ E - P
    have hq : Q.comp Q = Q := by
      ext x
      have hx : P (P x) = P x := DFunLike.congr_fun hp x
      simp [Q, hx]
    exact ⟨hq, fun hn => lower Q hq (sub_ne_zero.mpr (Ne.symm hn))⟩
  · intro P B hp hn hb
    obtain ⟨m, hm⟩ := hn
    exact (lower (P m) (hp m) hm).trans (hb m)
