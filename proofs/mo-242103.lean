import OMAStatements.S_mo_242103

open Filter Set

namespace OMA.P_mo_242103

/-- An infinite compact subset of the complex plane has infinite frontier. -/
private theorem infinite_frontier {s : Set ℂ} (hs : IsCompact s) (hi : s.Infinite) :
    (frontier s).Infinite := by
  intro hf
  have hc : IsPreconnected (frontier s)ᶜ :=
    (hf.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have he : (frontier s)ᶜ = sᶜ ∪ interior s := by
    rw [compl_frontier_eq_union_interior, hs.isClosed.isOpen_compl.interior_eq, union_comm]
  have hsub : (frontier s)ᶜ ⊆ sᶜ := by
    apply hc.subset_left_of_subset_union hs.isClosed.isOpen_compl isOpen_interior
    · exact disjoint_compl_left.mono_right interior_subset
    · exact he.subset
    · rw [he, union_inter_cancel_left]
      exact nonempty_compl.2 hs.ne_univ
  exact hi (hf.subset (compl_subset_compl.mp hsub))

/-- A quasinilpotent functional vanishes on each eigenvector with nonzero eigenvalue. -/
private theorem apply_eq_zero_of_eigenvector {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X →L[ℂ] X} {φ : X →L[ℂ] ℂ}
    (hφ : OMA.S_mo_242103.QuasiNilpotentFunctional T φ)
    {μ : ℂ} (hμ : μ ≠ 0) {x : X} (hx : T x = μ • x) : φ x = 0 := by
  by_contra hne
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr (fun h => hne (by simp [h]))
  have hφx : 0 < ‖φ x‖ := norm_pos_iff.mpr hne
  let c : ℝ := min 1 (‖φ x‖ / ‖x‖)
  have hc : 0 < c := lt_min (by norm_num) (div_pos hφx hx0)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcφ : c ≤ ‖φ x‖ / ‖x‖ := min_le_right _ _
  have hpow (n : ℕ) : (T ^ n) x = μ ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' T, mul_apply_eq_comp, ih, map_smul, hx, smul_smul, pow_succ]
  have hroot : ‖μ‖ * c ≤ 0 := by
    apply ge_of_tendsto hφ
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hcn : c ^ n ≤ c := pow_le_of_le_one hc.le hc1 hn.ne'
    have hnorm : (‖μ‖ * c) ^ n ≤ ‖φ.comp (T ^ n)‖ := by
      have h := (φ.comp (T ^ n)).le_opNorm x
      rw [ContinuousLinearMap.comp_apply, hpow, map_smul, norm_smul, norm_pow] at h
      calc
        (‖μ‖ * c) ^ n = ‖μ‖ ^ n * c ^ n := mul_pow _ _ _
        _ ≤ ‖μ‖ ^ n * (‖φ x‖ / ‖x‖) :=
          mul_le_mul_of_nonneg_left (hcn.trans hcφ) (by positivity)
        _ = (‖μ‖ ^ n * ‖φ x‖) / ‖x‖ := by rw [mul_div_assoc]
        _ ≤ ‖φ.comp (T ^ n)‖ := (div_le_iff₀ hx0).2 h
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (‖μ‖ * c) ^ n)
      hnorm (by positivity : 0 ≤ (n : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hn.ne', ← one_div] at h
  exact (not_le_of_gt (mul_pos (norm_pos_iff.mpr hμ) hc)) hroot

end OMA.P_mo_242103

open OMA.P_mo_242103

theorem OMA.solution : type_of% @OMA.S_mo_242103.main := by
  classical
  intro X _ _ _ T _ hEigen _ _ hInfinite _ _ _ _ hDense
  rintro ⟨φ, hφne, hφ⟩
  have hb : (frontier (spectrum ℂ T) \ {0}).Infinite :=
    (infinite_frontier (spectrum.isCompact T) hInfinite).sdiff (finite_singleton 0)
  let e := hb.natEmbedding _
  let μ (n : ℕ) : ℂ := e n
  have hμ : Function.Injective μ := Subtype.val_injective.comp e.injective
  choose u hu using fun n =>
    (hEigen (μ n) (e n).property.1).exists_hasEigenvector
  have hind := Module.End.eigenvectors_linearIndependent' T.toLinearMap μ hμ u hu
  have hspan := hDense u hind (fun n => ⟨μ n, hu n⟩)
  have hker : Submodule.span ℂ (range u) ≤ φ.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact apply_eq_zero_of_eigenvector hφ (fun h => (e n).property.2 (by simpa using h))
      (Module.End.mem_eigenspace_iff.mp (hu n).1)
  have hclosed := Submodule.topologicalClosure_minimal _ hker φ.isClosed_ker
  rw [hspan] at hclosed
  apply hφne
  ext x
  exact hclosed (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ X))
