import OMAStatements.S_mo_372810

namespace OMA.Mo372810Proof

open OMA.S_mo_372810

private theorem tangent_snd_eq_zero {u : ℝ} {p : Plane} (hp : p ∈ rayTan u) :
    p.2 = 0 := by
  let L : ℝ →L[ℝ] Plane := (ContinuousLinearMap.id ℝ ℝ).prod 0
  have hd : fderiv ℝ chartInv u = L := L.fderiv
  rw [rayTan, hd, LinearMap.mem_range] at hp
  obtain ⟨a, rfl⟩ := hp
  rfl

end OMA.Mo372810Proof

open Set OMA.S_mo_372810 in
theorem OMA.solution : type_of% @OMA.S_mo_372810.main := by
  intro τ _
  let V : Plane →L[ℝ] Plane :=
    (0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  refine ⟨fun _ => V, fun t x => (x.1, x.2 + t * x.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact continuousOn_const
  · exact ⟨‖V‖₊, fun _ _ => V.lipschitz⟩
  · intro x
    simp
  · intro x t _
    change HasDerivAt (fun s : ℝ => (x.1, x.2 + s * x.1)) (0, x.1) t
    have h : HasDerivAt (fun s : ℝ => x.2 + s * x.1) x.1 t := by
      have h' := (hasDerivAt_const t x.2).add ((hasDerivAt_id t).mul_const x.1)
      change HasDerivAt (fun s : ℝ => x.2 + s * x.1) (0 + 1 * x.1) t at h'
      rwa [one_mul, zero_add] at h'
    exact (hasDerivAt_const t x.1).prodMk h
  · intro t _
    rfl
  · intro u hu t _ hp
    exact (ne_of_gt hu) (OMA.Mo372810Proof.tangent_snd_eq_zero hp)
  · intro u hu t ht hp
    obtain ⟨w, _, heq⟩ := hp
    have hz : 0 = t * u := by
      simpa [chartInv] using congrArg Prod.snd heq
    exact (ne_of_gt (mul_pos ht.1 hu)) hz.symm
