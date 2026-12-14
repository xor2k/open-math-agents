import OMAStatements.S_mo_283119

namespace Patch283119

variable {E F U V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma right {L : E →L[ℝ] F} {M : U →L[ℝ] V}
    {a : U →L[ℝ] E} {b : V →L[ℝ] F} (c : F →L[ℝ] V)
    {Q : V →L[ℝ] U}
    (h : IsCompactOperator (L.comp a - b.comp M : U → F))
    (k : IsCompactOperator (M.comp Q - ContinuousLinearMap.id ℝ V : V → V)) :
    IsCompactOperator (L.comp (a.comp (Q.comp c)) - b.comp c : F → F) := by
  have t := (h.comp_clm (Q.comp c)).add ((k.comp_clm c).clm_comp b)
  convert t using 1 <;> try rfl
  funext x
  simp [Function.comp_def, map_sub]

lemma left {L : E →L[ℝ] F} {M : U →L[ℝ] V}
    (a : U →L[ℝ] E) {c : F →L[ℝ] V} {d : E →L[ℝ] U}
    {Q : V →L[ℝ] U}
    (h : IsCompactOperator (c.comp L - M.comp d : E → V))
    (k : IsCompactOperator (Q.comp M - ContinuousLinearMap.id ℝ U : U → U)) :
    IsCompactOperator ((a.comp (Q.comp c)).comp L - a.comp d : E → E) := by
  have t := (h.clm_comp (a.comp Q)).add ((k.comp_clm d).clm_comp a)
  convert t using 1 <;> try rfl
  funext x
  simp [Function.comp_def, map_sub]

lemma kernel (L : E →L[ℝ] F) (P : F →L[ℝ] E)
    (h : IsCompactOperator (P.comp L - ContinuousLinearMap.id ℝ E : E → E)) :
    FiniteDimensional ℝ (LinearMap.ker L.toLinearMap) := by
  let K := LinearMap.ker L.toLinearMap
  have hc : IsCompactOperator (K.subtypeL : K → E) := by
    convert h.neg.comp_clm K.subtypeL using 1 <;> try rfl
    funext x
    have hx : L x = 0 := x.property
    simp [Function.comp_def, hx]
  apply FiniteDimensional.of_isCompactOperator_id
  exact hc.codRestrict (V := K) (fun x => x.property) L.isClosed_ker

end Patch283119

open Patch283119 in
theorem OMA.solution : type_of% @OMA.S_mo_283119.main := by
  intro E F U V W Y _ _ _ _ _ _ _ _ _ _ _ _ L M N D
  rintro ⟨Q, hQ, kQ⟩ ⟨R, hR, kR⟩
  let P := D.η_Z.comp (Q.comp D.β_Z) + D.η_t.comp (R.comp D.β_t)
  have hr : IsCompactOperator (L.comp P - ContinuousLinearMap.id ℝ F : F → F) := by
    rw [← D.partition_F]
    convert (Patch283119.right D.β_Z D.comm_right_Z hQ).add
      (Patch283119.right D.β_t D.comm_right_t hR) using 1 <;> try rfl
    funext x
    simp [P, map_add, sub_add_sub_comm]
  have hl : IsCompactOperator (P.comp L - ContinuousLinearMap.id ℝ E : E → E) := by
    rw [← D.partition_E]
    convert (Patch283119.left D.η_Z D.comm_left_Z kQ).add
      (Patch283119.left D.η_t D.comm_left_t kR) using 1 <;> try rfl
    funext x
    simp [P, sub_add_sub_comm]
  exact ⟨⟨P, hr, hl⟩, kernel L P hl⟩
