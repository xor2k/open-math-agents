import OMAStatements.S_mo_461691

open OMA.S_mo_461691
open Set UniformSpace

theorem OMA.solution : type_of% @OMA.S_mo_461691.main := by
  intro V _ _ h
  let i : V → Completion V := fun v => ↑v
  have hi : Isometry i := Completion.coe_isometry
  have hd : DenseRange i := Completion.denseRange_coe
  have hiAdd (v w : V) : i (v + w) = i v + i w := Completion.coe_add v w
  have hiSmul (a : ℝ) (v : V) : i (a • v) = a • i v := Completion.coe_smul a v
  have hiNorm (v : V) : ‖i v‖ = ‖v‖ := Completion.norm_coe v
  have hs : Function.Surjective i := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by simpa only [i, Completion.coe_zero] using hx.symm⟩
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector ℝ x (ne_of_gt hxpos)
    have hfx' : f x = ‖x‖ := by simpa using hfx
    let K : Set V := {v | ‖i v - x‖ ≤ 2 * (f (i v) - f x)}
    have hKclosed : IsClosed K := by
      apply isClosed_le
      · exact continuous_norm.comp (hi.continuous.sub continuous_const)
      · exact continuous_const.mul ((f.continuous.comp hi.continuous).sub continuous_const)
    have hKconv : Convex ℝ K := by
      intro v hv w hw a b ha hb hab
      change ‖i v - x‖ ≤ 2 * (f (i v) - f x) at hv
      change ‖i w - x‖ ≤ 2 * (f (i w) - f x) at hw
      change ‖i (a • v + b • w) - x‖ ≤ 2 * (f (i (a • v + b • w)) - f x)
      rw [hiAdd, hiSmul, hiSmul]
      have heq : a • i v + b • i w - x = a • (i v - x) + b • (i w - x) := by
        rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
      calc
        ‖a • i v + b • i w - x‖ ≤ a * ‖i v - x‖ + b * ‖i w - x‖ := by
          rw [heq]
          simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
            using norm_add_le (a • (i v - x)) (b • (i w - x))
        _ ≤ a * (2 * (f (i v) - f x)) + b * (2 * (f (i w) - f x)) :=
          add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
        _ = 2 * (f (a • i v + b • i w) - f x) := by
          simp only [map_add, map_smul, smul_eq_mul]
          linear_combination -(2 * f x) * hab
    have happ (ε : ℝ) (hε : 0 < ε) : ∃ v ∈ K, dist x (i v) < ε := by
      let t := (ε / 2) / ‖x‖
      have ht : 0 ≤ t := div_nonneg (by positivity) hxpos.le
      have htx : t * ‖x‖ = ε / 2 := div_mul_cancel₀ _ (ne_of_gt hxpos)
      let z := t • x + x
      have hz : z - x = t • x := add_sub_cancel_right _ _
      have hdist : dist z x = ε / 2 := by
        rw [dist_eq_norm, hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, htx]
      have hfz : f z - f x = ε / 2 := by
        rw [show z = t • x + x from rfl, map_add, add_sub_cancel_right,
          map_smul, smul_eq_mul, hfx', htx]
      obtain ⟨v, hv⟩ := hd.exists_dist_lt z (show 0 < ε / 8 by positivity)
      have hdv : dist (i v) z < ε / 8 := by simpa [dist_comm] using hv
      have hdvx : dist (i v) x < 5 * ε / 8 := by
        have := dist_triangle (i v) z x
        linarith
      have hfv : |f (i v) - f z| ≤ dist (i v) z := by
        simpa [map_sub, Real.norm_eq_abs, hf, dist_eq_norm] using f.le_opNorm (i v - z)
      have hfv' := (abs_lt.mp (hfv.trans_lt hdv)).1
      refine ⟨v, ?_, ?_⟩
      · change ‖i v - x‖ ≤ 2 * (f (i v) - f x)
        rw [← dist_eq_norm]
        linarith
      · rw [dist_comm]
        linarith
    obtain ⟨v₁, hv₁, _⟩ := happ 1 zero_lt_one
    obtain ⟨v, ⟨hv, hvmin⟩, _⟩ := h K ⟨v₁, hv₁⟩ hKconv hKclosed
    have hxcl : x ∈ closure (i '' K) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨w, hw, hdist⟩ := happ ε hε
      exact ⟨i w, ⟨w, hw, rfl⟩, hdist⟩
    have hmin : ‖v‖ ≤ ‖x‖ := by
      have hc : IsClosed {z : Completion V | ‖v‖ ≤ ‖z‖} :=
        isClosed_le continuous_const continuous_norm
      apply closure_minimal (s := i '' K) (t := {z : Completion V | ‖v‖ ≤ ‖z‖}) _ hc hxcl
      rintro _ ⟨w, hw, rfl⟩
      change ‖v‖ ≤ ‖i w‖
      rw [hiNorm]
      exact hvmin w hw
    have hfv : f (i v) ≤ ‖v‖ := calc
      f (i v) ≤ |f (i v)| := le_abs_self _
      _ ≤ ‖v‖ := by simpa [Real.norm_eq_abs, hf, hiNorm] using f.le_opNorm (i v)
    change ‖i v - x‖ ≤ 2 * (f (i v) - f x) at hv
    refine ⟨v, sub_eq_zero.mp (norm_eq_zero.mp ?_)⟩
    linarith [norm_nonneg (i v - x)]
  apply hi.isUniformInducing.completeSpace
  rw [Set.range_eq_univ.mpr hs]
  exact isComplete_univ
