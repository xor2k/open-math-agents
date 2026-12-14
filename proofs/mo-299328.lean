import OMAStatements.S_mo_299328

open OMA.S_mo_299328 Set
open scoped ENNReal

namespace TorusProof

private lemma bound (γ : ℝ → Plane) :
    ENNReal.ofReal ‖winding γ‖ ≤ curveLength γ := by
  rw [winding, ← dist_eq_norm, ← edist_dist]
  exact eVariationOn.edist_le γ (right_mem_Icc.mpr zero_le_one)
    (left_mem_Icc.mpr zero_le_one)

private lemma step : ‖horizontalStep‖ = 1 := by
  rw [horizontalStep, WithLp.norm_toLp_fst, norm_one]

private lemma length_le (γ : ℝ → Plane) (h : Isometry γ) : curveLength γ ≤ 1 := by
  apply iSup_le
  rintro ⟨n, u, hu, hs⟩
  change (∑ i ∈ Finset.range n, edist (γ (u (i+1))) (γ (u i))) ≤ 1
  have hd (i : ℕ) : edist (γ (u (i+1))) (γ (u i)) =
      ENNReal.ofReal (u (i+1) - u i) := by
    rw [h.edist_eq, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i)))]
  simp_rw [hd]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sub_nonneg.mpr (hu (Nat.le_succ i))),
    Finset.sum_range_sub]
  exact ENNReal.ofReal_le_one.mpr (sub_le_self _ (hs 0).1 |>.trans (hs n).2)

end TorusProof

open TorusProof

theorem OMA.solution : type_of% @OMA.S_mo_299328.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    let y : ℝ := AddCircle.equivIco 1 0 c
    have hy : (y : UnitCircle) = c := AddCircle.coe_equivIco (p := 1) (a := 0)
    let γ : ℝ → Plane := fun x => WithLp.toLp 2 (x, y)
    have hi : Isometry γ := by
      apply Isometry.of_dist_eq
      intro a b
      simp only [γ, dist_eq_norm, ← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self,
        WithLp.norm_toLp_fst]
    have hw : winding γ = horizontalStep := by
      simp [winding, γ, ← WithLp.toLp_sub, Prod.mk_sub_mk, horizontalStep]
    refine ⟨γ, ⟨hi.continuous.continuousOn, ?_⟩, hw,
      le_antisymm (length_le γ hi) ?_, ?_⟩
    · change (((1 : ℝ) : UnitCircle), (y : UnitCircle)) = (((0 : ℝ) : UnitCircle), (y : UnitCircle))
      rw [AddCircle.coe_period]
      rfl
    · simpa [hw, step] using bound γ
    · ext p
      constructor
      · rintro ⟨x, _, rfl⟩
        exact hy
      · intro hp
        let x := AddCircle.equivIco 1 0 p.1
        refine ⟨x.val, ⟨x.property.1, by simpa using x.property.2.le⟩, Prod.ext ?_ ?_⟩
        · exact AddCircle.coe_equivIco (p := 1) (a := 0)
        · exact hy.trans (Eq.symm (show p.2 = c from hp))
  · intro n γ w _ hw
    calc
      1 = ENNReal.ofReal ‖∑ i, (w i : ℝ) • winding (γ i)‖ := by rw [hw, step, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (∑ i, ‖(w i : ℝ) • winding (γ i)‖) :=
        ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
      _ ≤ _ := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul, Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg _)]
        exact mul_le_mul_right (bound (γ i)) _
  · intro h
    have he : (0 : UnitCircle) = ((1 / 2 : ℝ) : UnitCircle) := by
      show ((0, 0) : FlatTorus) ∈ horizontalSlice ((1 / 2 : ℝ) : UnitCircle)
      rw [← h]
      rfl
    have h0 : (0 : ℝ) ∈ Ico 0 (0 + 1) := by norm_num
    have hh : (1 / 2 : ℝ) ∈ Ico 0 (0 + 1) := by norm_num
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hh).mp he
    norm_num at this
