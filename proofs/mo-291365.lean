import OMAStatements.S_mo_291365

open OMA.S_mo_291365 Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_291365.main := by
  intro X _ _ _ p _hp J hsub hsmooth
  have support (x h : X) (t : ℝ) :
      energy p x + t * J x h ≤ energy p (x + t • h) := by
    simpa only [add_sub_cancel_left, map_smul, smul_eq_mul] using hsub x (x + t • h)
  have line_deriv (x h : X) :
      HasDerivAt (fun t : ℝ => energy p (x + t • h)) (J x h) 0 := by
    have hline : HasDerivAt (fun t : ℝ => t * J x h) (J x h) 0 := by
      exact hasDerivAt_mul_const (J x h)
    have hmin : IsLocalMin (fun t : ℝ => energy p (x + t • h) - t * J x h) 0 :=
      Eventually.of_forall fun t => by
        simpa only [zero_smul, add_zero, zero_mul, sub_zero] using
          le_sub_iff_add_le.mpr (support x h t)
    have hd := (hsmooth x h).hasDerivAt
    have heq := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hd.sub hline))
    simpa only [heq] using hd
  have strict_descent (x h : X) (a : ℝ) :
      J x h < a ↔ ∃ t : ℝ, 0 < t ∧ energy p (x + t • h) < energy p x + t * a := by
    constructor
    · intro ha
      have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          (energy p (x + t • h) - energy p x) / t < a := by
        simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul] using
          (line_deriv x h).tendsto_slope_zero_right.eventually (gt_mem_nhds ha)
      have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
      obtain ⟨t, ht, hquot⟩ := (hpos.and hlt).exists
      have hdiff := (div_lt_iff₀ ht).mp hquot
      exact ⟨t, ht, by simpa only [mul_comm a t, add_comm (t * a)] using
        sub_lt_iff_lt_add.mp hdiff⟩
    · rintro ⟨t, ht, hlt⟩
      exact (mul_lt_mul_iff_right₀ ht).mp (lt_of_add_lt_add_left ((support x h t).trans_lt hlt))
  have ray_eq (h : X) (a : ℝ) :
      {w : WeakSpace ℝ X | ∃ t : ℝ, 0 < t ∧
        energy p ((toWeakSpace ℝ X).symm w + t • h) <
          energy p ((toWeakSpace ℝ X).symm w) + t * a} =
      (fun w : WeakSpace ℝ X => J ((toWeakSpace ℝ X).symm w) h) ⁻¹' Iio a :=
    Set.ext fun w => (strict_descent ((toWeakSpace ℝ X).symm w) h a).symm
  simp_rw [ray_eq]
  constructor
  · intro hc h a
    exact isOpen_Iio.preimage (hc h)
  · intro ho h
    apply OrderTopology.continuous_iff.mpr
    intro a
    refine ⟨?_, ho h a⟩
    simpa only [Set.preimage, Set.mem_Ioi, Set.mem_Iio, map_neg, neg_lt_neg_iff] using ho (-h) (-a)
