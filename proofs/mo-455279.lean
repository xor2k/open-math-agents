import OMAStatements.S_mo_455279

open OMA.S_mo_455279
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_455279.main := by
  intro K V H _ _ _ _ _ J φ E u hE hform hu heq hdense
  have hsqrt : 0 < Real.sqrt E := Real.sqrt_pos.2 hE
  have hbound (x : V) : ‖J x‖ ≤ (Real.sqrt E)⁻¹ * ‖x‖ := by
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hsqrt, mul_comm]
    have hsq : (Real.sqrt E * ‖J x‖) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hE.le]
      exact hform x
    exact (sq_le_sq₀ (mul_nonneg hsqrt.le (norm_nonneg _)) (norm_nonneg _)).mp hsq
  have hJ : Continuous J := (J.mkContinuous (Real.sqrt E)⁻¹ hbound).continuous
  let values (n : ℕ) : Set ℝ :=
    {r | ∃ x ∈ trial (K := K) φ n, J x ≠ 0 ∧ r = ‖x‖ ^ 2 / ‖J x‖ ^ 2}
  have hlower (n : ℕ) : E ∈ lowerBounds (values n) := by
    rintro r ⟨x, _, hx, rfl⟩
    exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mpr (hform x)
  change Tendsto (fun n => sInf (values n)) atTop (𝓝 E)
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  let U : Set V := {x | ‖x‖ ^ 2 < (E + ε) * ‖J x‖ ^ 2}
  have hU : IsOpen U := by
    apply isOpen_lt
    · exact continuous_norm.pow 2
    · exact continuous_const.mul (hJ.norm.pow 2)
  have huU : u ∈ U := by
    change ‖u‖ ^ 2 < (E + ε) * ‖J u‖ ^ 2
    rw [heq]
    exact mul_lt_mul_of_pos_right (lt_add_of_pos_right E hε)
      (pow_pos (norm_pos_iff.mpr hu) 2)
  obtain ⟨x, hxU, hx⟩ := mem_closure_iff.mp (hdense u) U hU huU
  obtain ⟨N, hxN⟩ := Set.mem_iUnion.mp hx
  change ‖x‖ ^ 2 < (E + ε) * ‖J x‖ ^ 2 at hxU
  have hxJ : J x ≠ 0 := by
    intro hz
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hxU
    exact (sq_nonneg _).not_gt hxU
  have hxupper : ‖x‖ ^ 2 / ‖J x‖ ^ 2 < E + ε :=
    (div_lt_iff₀ (pow_pos (norm_pos_iff.mpr hxJ) 2)).mpr hxU
  refine ⟨N, fun n hn => ?_⟩
  have hxn : x ∈ trial (K := K) φ n := by
    apply Submodule.span_mono _ hxN
    exact Set.image_mono (fun i hi => le_trans hi hn)
  have hm : ‖x‖ ^ 2 / ‖J x‖ ^ 2 ∈ values n := ⟨x, hxn, hxJ, rfl⟩
  have hle : E ≤ sInf (values n) := le_csInf ⟨_, hm⟩ (hlower n)
  have hlt : sInf (values n) < E + ε :=
    (csInf_le ⟨E, hlower n⟩ hm).trans_lt hxupper
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  linarith
